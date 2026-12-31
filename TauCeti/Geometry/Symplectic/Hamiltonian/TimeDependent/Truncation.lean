/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Dynamics.Flow.Periodic.Basic

/-!
# Truncating time-dependent Hamiltonians

Let `H` be a one-periodic time-dependent Hamiltonian on a symplectic vector space `V`. For the study
of its orbits in a compact set `B`, the Hamiltonian may be changed away from `B`, for example
multiplied by a compactly supported function which is `1` near `B`. This file records what such a
change does to the Hamiltonian evolution.

* If `H` vanishes off a compact set of `V`, uniformly in time, its suspended Hamiltonian vector
  field is globally Lipschitz, so that its evolution is defined
  (`TauCeti.SymplecticForm.exists_lipschitzWith_timeDependentHamiltonianSuspension_of_isCompact`).
* If two Hamiltonians agree near the points `x(t)` of an orbit, the orbit is nondegenerate for one
  of them if and only if it is for the other: in the namespace `TauCeti.SymplecticForm`,
  `isNondegenerateFixedPt_timeDependentHamiltonianFlow_iff_of_eventuallyEq`.

## References

* D. McDuff and D. Salamon, *Introduction to symplectic topology*, 3rd ed., Oxford University Press
  (2017), Chapter 1, on time-dependent Hamiltonian flows.
-/

public section

open Function Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H H' : ℝ → V → ℝ}

/-- **Compactly supported periodic Hamiltonians have a global evolution.** Let `H` be a one-periodic
Hamiltonian, jointly `C²`, which vanishes off a compact set `D` of `V` at all times. Then its
suspended Hamiltonian vector field `(t, x) ↦ (1, X_{H_t}(x))` is globally Lipschitz. -/
theorem exists_lipschitzWith_timeDependentHamiltonianSuspension_of_isCompact
    (hHs : ContDiff ℝ 2 (uncurry H)) (hH : Periodic H 1) {D : Set V} (hD : IsCompact D)
    (hHD : ∀ t, ∀ x ∉ D, H t x = 0) :
    ∃ L, LipschitzWith L (ω.timeDependentHamiltonianSuspension H) := by
  set f : ℝ × V → V := fun p ↦ ω.hamiltonianVectorField (H p.1) p.2
  have hf : ContDiff ℝ 1 f := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHs
  have hfp : Periodic f (1, 0) := fun p ↦ by simp [f, hH p.1]
  have hsupp : tsupport f ⊆ univ ×ˢ D := by
    refine closure_minimal (support_subset_iff'.2 fun p hp ↦ ?_) (isClosed_univ.prod hD.isClosed)
    refine ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦ hp ⟨mem_univ _, ?_⟩
    exact closure_minimal (support_subset_iff'.2 (hHD p.1)) hD.isClosed h
  obtain ⟨C, hC⟩ := hfp.exists_lipschitzWith_of_isCompact hf
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hD) fun p hp ↦ ⟨-⌊p.1⌋, by
      simpa [← sub_eq_add_neg, Int.fract_nonneg, (Int.fract_lt_one p.1).le] using (hsupp hp).2⟩
  have hfs : ω.timeDependentHamiltonianSuspension H = fun p ↦ ((1 : ℝ), f p) :=
    funext fun p ↦ ω.timeDependentHamiltonianSuspension_apply H p.1 p.2
  exact ⟨_, hfs ▸ (LipschitzWith.const (1 : ℝ)).prodMk hC⟩

/-- **Nondegeneracy of an orbit only depends on the Hamiltonian near the orbit.** Let `H` and `H'`
be jointly `C²` Hamiltonians with globally Lipschitz suspended vector fields, and let `x` be an
orbit of `H`, `x' = X_{H_t}(x)`, such that `H'_t` agrees with `H_t` near `x(t)` for all `t`. Then
`x(0)` is a nondegenerate fixed point of the time-one map of `H'` if and only if it is one of the
time-one map of `H`. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_iff_of_eventuallyEq {L L' : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hL' : LipschitzWith L' (ω.timeDependentHamiltonianSuspension H'))
    (hH : ContDiff ℝ 2 (uncurry H)) (hH' : ContDiff ℝ 2 (uncurry H')) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (h : ∀ t, H' t =ᶠ[𝓝 (x t)] H t) :
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H' hL' 0 1) (x 0) ↔
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0) := by
  have hX (t : ℝ) : ω.hamiltonianVectorField (H' t) =ᶠ[𝓝 (x t)] ω.hamiltonianVectorField (H t) :=
    (h t).eventuallyEq_nhds.mono fun _ hy ↦ ω.hamiltonianVectorField_congr_of_eventuallyEq hy
  have hx' (t : ℝ) : HasDerivAt x (ω.hamiltonianVectorField (H' t) (x t)) t :=
    (hX t).eq_of_nhds ▸ hx t
  have hd := ω.differentiable_timeDependentHamiltonianFlow hL hH 0 1 (x 0)
  have hd' := ω.differentiable_timeDependentHamiltonianFlow hL' hH' 0 1 (x 0)
  -- On both sides, the time-one map sends `x 0` to `x 1`, and its derivative there is the Dyson
  -- series of the linearized vector field along `x`, the same for `H'` and `H` by `hX`.
  simp only [isNondegenerateFixedPt_iff, hd.mdifferentiableAt, hd'.mdifferentiableAt, IsFixedPt,
    ← ω.eq_timeDependentHamiltonianFlow H hL hx 0 1,
    ← ω.eq_timeDependentHamiltonianFlow H' hL' hx' 0 1, hd.hasFDerivAt.hasMFDerivAt.mfderiv,
    hd'.hasFDerivAt.hasMFDerivAt.mfderiv,
    ω.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hL hH hx,
    ω.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hL' hH' hx', (hX _).fderiv_eq]
  -- The two sides are now the same statement, except that the equation `L v = v` is stated in
  -- `TangentSpace 𝓘(ℝ, V) p` at the image of `x 0` under the flow of `H'` on the left and of `H` on
  -- the right; both are `V` by definition.
  rfl

end TauCeti.SymplecticForm
