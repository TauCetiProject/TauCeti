/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.Algebra.Module.Submodule.IntegralVectors
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring

/-!
# Colength of the integral vectors in a scaled image

Reciprocal bounds on the coordinates of a map and on a scaling factor let the same
colength witness pass to the scaled image. In particular, for `p ≥ 1` the bounds
`p ^ (-g)` and `p ^ ⌊g⌋` suffice, since `p ^ ⌊g⌋ ≤ p ^ g`.

This application follows `New.Data.normalizedPoincare_mem_integralVectors` in
`grh/src/New/Reduction/ShortAndEnough.lean` of lsernau/grh-lean (commit `72fead1`).
-/

public section

namespace Submodule.ColengthDvd

/-- If the coordinates of `f` on `S` have absolute value at most `b⁻¹` and `w c ≤ b`, then
scaling `f` by `c` sends `S` into the submodule of integral vectors. Thus `M ⊸_z S` gives
that the colength of this submodule in the scaled image of `M` divides `z`.
The same bound works for every coordinate, with no finiteness assumption. -/
theorem map_smul_integralVectors {K R V U : Type*} [Field K] [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommMonoid V] [Module K V] [AddCommMonoid U] [Module K U]
    {w : AbsoluteValue K R} {hw : IsNonarchimedean w}
    {M S : Submodule (w.valuationSubring hw) V} {z : w.valuationSubring hw}
    (h : M.ColengthDvd S z) {I : Sort*} (a : I → U →ₗ[K] K) (f : V →ₗ[K] U)
    {c : K} {b : R} (hc : w c ≤ b) (hS : ∀ v ∈ S, ∀ i, w (a i (f v)) ≤ b⁻¹) :
    (M.map ((c • f).restrictScalars (w.valuationSubring hw))).ColengthDvd
      (Submodule.integralVectors (w.valuationSubring hw)
        (fun i ↦ (a i).restrictScalars (w.valuationSubring hw))) z := by
  apply h.map _ le_sup_left
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  simp only [SubsemiringClass.mem_integralVectors_iff, AbsoluteValue.mem_valuationSubring_iff,
    LinearMap.restrictScalars_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul]
  intro i
  calc
    w c * w (a i (f v)) ≤ b * b⁻¹ :=
      mul_le_mul hc (hS v hv i) (w.nonneg _) ((w.nonneg c).trans hc)
    _ ≤ 1 := mul_inv_le_one

end Submodule.ColengthDvd
