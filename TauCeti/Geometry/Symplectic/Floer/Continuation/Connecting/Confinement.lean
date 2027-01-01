/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Analysis.Calculus.FDeriv.AffineNormSq
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Confinement

/-!
# The a priori bound for continuation cylinders of Hamiltonians quadratic at infinity

Let `ω` be a symplectic form on a finite-dimensional real inner product space `V`. Consider a
homotopy of Hamiltonians `H_{(s, t)}` that is `a(s, t) ‖x‖² + b(s, t)` for `‖x‖ > R`, with almost
complex structures `J` that are of contact type there, `⟪x, J_z(x) v⟫ = -ω(x, v)`, and satisfy
`ω(v, J_z(x) v) ≥ 0` there. If the slope `a` does not decrease along `s`, every continuation
cylinder between two loops in the closed ball of radius `R` has its values in this ball
(`TauCeti.SymplecticForm.norm_le_of_mem_connectingCylinderSet`).

This is the maximum principle for the Floer equation, in the form of
`TauCeti.SymplecticForm.norm_le_of_isComplexLinearMap_perturbedFDeriv`. It supplies the a priori
bound under which the continuation map is a chain map: see
`TauCeti.SymplecticForm.floerMatrix_closedBall_mul_continuationMatrix_eq`. Homotopies with
nondecreasing slope are the ones along which symplectic homology is a direct limit.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, for continuation maps between Hamiltonians linear at infinity and the maximum
  principle.
-/

public section

open Function
open scoped RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {R : ℝ} {H : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {a b : ℝ × ℝ → ℝ} {B : Set V} {p q : ℝ → V} {u : ℝ × ℝ → V}

/-- **The a priori bound for continuation cylinders.** Let `H` be a differentiable homotopy with
`H_{(s, t)}(x) = a(s, t) ‖x‖² + b(s, t)` for `‖x‖ > R`, where the slope `a` is nondecreasing in `s`,
and let the smooth almost complex structures `J_z` satisfy `⟪x, J_z(x) v⟫ = -ω(x, v)` and
`ω(v, J_z(x) v) ≥ 0` for `‖x‖ > R`. Then a Floer cylinder of `(J, 0, H)` between two loops in the
closed ball of radius `R` takes values in this ball. -/
theorem norm_le_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B p q)
    (hH : Differentiable ℝ (uncurry H))
    (hHR : ∀ z x, R < ‖x‖ → H z x = a z * ‖x‖ ^ 2 + b z)
    (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hJ : ∀ z, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J z x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ z x, R < ‖x‖ → ∀ v, ⟪x, J z x v⟫ = -ω x v)
    (hJt : ∀ z x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J z x v))
    (hp : ∀ t, ‖p t‖ ≤ R) (hq : ∀ t, ‖q t‖ ≤ R) (z : ℝ × ℝ) : ‖u z‖ ≤ R := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim (u z) (p 0)]
    exact hp 0
  obtain ⟨⟨E, hE⟩, hup, huq⟩ := mem_connectingCylinderSet.1 hu
  exact norm_le_of_isComplexLinearMap_perturbedFDeriv hHR
    (differentiable_of_eq_mul_norm_sq_add
      (fun x _ ↦ hH.comp (differentiable_id.prodMk (differentiable_const x))) hHR)
    has hJ hJx hJt (contDiff_of_mem_floerCylinderSet (n := 2) hE)
    (periodic_of_mem_floerCylinderSet hE) (mem_floerCylinderSet.1 hE).2.2.2.1 hp hq hup huq z

end TauCeti.SymplecticForm
