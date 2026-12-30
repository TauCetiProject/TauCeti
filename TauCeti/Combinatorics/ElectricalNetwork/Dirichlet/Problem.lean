/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Harmonic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Dirichlet problem on a finite electrical network

Whenever the boundary meets every connected component, prescribed boundary values and prescribed
net inward currents at the remaining vertices determine a unique potential: this is the Dirichlet
problem for Poisson's equation on the network. The maximum principle gives a trivial kernel for the
linear system with boundary values and interior net currents as its coordinates. Since the system
is square, it is also surjective, so arbitrary boundary data and interior currents have a solution.
With zero interior currents this is the Dirichlet problem for harmonic potentials.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., Proposition 9.1 and
  Remark 9.3.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, §2.1.
-/

public section

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V]

/-- Read the potential on the boundary and the net inward current in the interior. -/
private noncomputable def dirichletSystem (N : ElectricalNetwork V) (B : Set V) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) := by
  classical
  exact LinearMap.pi fun x => if x ∈ B then LinearMap.proj x else N.netInwardCurrent x

variable (N : ElectricalNetwork V)

private theorem dirichletSystem_eq_piecewise_iff (B : Set V) [DecidablePred (· ∈ B)]
    (f φ ρ : V → ℝ) :
    dirichletSystem N B f = B.piecewise φ ρ ↔
      Set.EqOn f φ B ∧ ∀ x ∉ B, N.netInwardCurrent x f = ρ x := by
  have row (x : V) : dirichletSystem N B f x = B.piecewise φ ρ x ↔
      (x ∈ B → f x = φ x) ∧ (x ∉ B → N.netInwardCurrent x f = ρ x) := by
    by_cases hx : x ∈ B <;> simp [dirichletSystem, hx]
  simp [funext_iff, row, forall_and, Set.EqOn]

/-- **The Dirichlet problem for Poisson's equation.** If every vertex can reach the boundary `B`,
then for any boundary values `φ` and any currents `ρ` there is exactly one potential equal to `φ`
on `B` whose net inward current at each vertex outside `B` is the prescribed `ρ`. -/
theorem existsUnique_eqOn_netInwardCurrent_eq {B : Set V}
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (φ ρ : V → ℝ) :
    ∃! f : V → ℝ, Set.EqOn f φ B ∧ ∀ x ∉ B, N.netInwardCurrent x f = ρ x := by
  classical
  have hinj : Function.Injective (dirichletSystem N B) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun f hf => ?_
    obtain ⟨hb, hi⟩ := (dirichletSystem_eq_piecewise_iff N B f 0 0).mp (by simpa using hf)
    exact N.eq_of_eqOn_of_harmonicAt hb
      (fun x hx => (N.harmonicAt_iff_netInwardCurrent_eq_zero).2 (hi x hx))
      (fun v _ => N.harmonicAt_const 0 v) hB
  have hbij : Function.Bijective (dirichletSystem N B) :=
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  exact (existsUnique_congr (dirichletSystem_eq_piecewise_iff N B · φ ρ)).mp
    (hbij.existsUnique (B.piecewise φ ρ))

/-- **The Dirichlet problem.** If every vertex can reach the boundary, any prescribed boundary
values extend uniquely to a potential harmonic off the boundary. In particular this applies to
every nonempty boundary in a connected network. -/
theorem existsUnique_harmonic_extension {B : Set V} (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (φ : V → ℝ) : ∃! f : V → ℝ, Set.EqOn f φ B ∧ ∀ x ∉ B, N.HarmonicAt f x := by
  simpa [harmonicAt_iff_netInwardCurrent_eq_zero] using
    N.existsUnique_eqOn_netInwardCurrent_eq hB φ 0

end TauCeti.ElectricalNetwork
