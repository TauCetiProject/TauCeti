/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
public import TauCeti.Geometry.Toric.Algebraic.Regular

/-!
# The fan of two opposite rays

For a primitive lattice vector `v` in an integral lattice `i : N →+ V`, the zero cone `⊥`
together with the positive ray `ℝ≥0 v` and the negative ray `ℝ≥0 (-v)` form a finite regular fan
`TauCeti.Toric.Fan.oppositeRays`. Its toric variety is a `ℙ¹`-bundle over the torus
`(N / ℤv) ⊗ 𝔾_m`, covered by two affine charts corresponding to the two opposite rays and meeting
in the dense torus chart of the zero cone.

## Main declarations

* `TauCeti.Toric.Fan.oppositeRays`: the regular fan `{⊥, rayCone i v, rayCone i (-v)}`.
* `TauCeti.Toric.Fan.oppositeRays_neg`: replacing `v` by `-v` gives the same fan.
* `TauCeti.Toric.Fan.isRegular_oppositeRays`: every cone of `oppositeRays hi hv` is regular.
* `TauCeti.Toric.Fan.eq_bot_or_eq_rayCone_of_le` and
  `TauCeti.Toric.Fan.eq_rayCone_of_rayCone_le`: cones of `oppositeRays hi hv` contained in or
  containing `rayCone i v`.
* `TauCeti.Toric.Fan.mem_dualSemigroup_oppositeRays_of_eval_eq_zero`: any character orthogonal to
  `v` belongs to the dual semigroup of every cone in `oppositeRays hi hv`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.2.
* W. Fulton, *Introduction to Toric Varieties*, §§1.4 and 2.4.
-/

public section

namespace TauCeti.Toric

namespace Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The finite regular fan `{⊥, ℝ≥0 v, ℝ≥0 (-v)}` attached to a primitive lattice vector `v`. -/
def oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) : Fan i where
  lattice := hi
  cones := {⊥, rayCone i v, rayCone i (-v)}
  finite_cones := (Set.finite_singleton _).insert _ |>.insert _
  isToricCone σ hσ := by
    rcases hσ with rfl | rfl | rfl
    · exact isToricCone_bot i
    · exact (isRegularCone_rayCone hi hv).toIsToricCone
    · exact (isRegularCone_rayCone hi hv.neg).toIsToricCone
  mem_of_isFaceOf σ τ hσ hτσ := by
    rcases hσ with rfl | rfl | rfl
    · simp [PointedCone.IsFaceOf.le hτσ |>.antisymm bot_le]
    · rw [rayCone_def] at hτσ
      rcases hτσ.eq_bot_or_eq_of_hull_singleton (i v) with h | h <;> simp [rayCone_def, h]
    · rw [rayCone_def] at hτσ
      rcases hτσ.eq_bot_or_eq_of_hull_singleton (i (-v)) with h | h <;> simp [rayCone_def, h]
  inf_isFaceOf_left σ τ hσ hτ := by
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl
    · simp [PointedCone.IsFaceOf.refl]
    · simp [PointedCone.IsFaceOf.refl]
    · simp [PointedCone.IsFaceOf.refl]
    · simpa [bot_inf_eq] using (isRegularCone_rayCone hi hv).salient.bot_isFaceOf
    · simp [PointedCone.IsFaceOf.refl]
    · rw [rayCone_inf_rayCone_neg]
      exact (isRegularCone_rayCone hi hv).salient.bot_isFaceOf
    · simpa [bot_inf_eq] using (isRegularCone_rayCone hi hv.neg).salient.bot_isFaceOf
    · rw [inf_comm, rayCone_inf_rayCone_neg]
      exact (isRegularCone_rayCone hi hv.neg).salient.bot_isFaceOf
    · simp [PointedCone.IsFaceOf.refl]

/-- Membership in the cones of `oppositeRays hi hv`. -/
@[simp]
theorem mem_oppositeRays_cones_iff (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v)
    (σ : PointedCone ℝ V) :
    σ ∈ (oppositeRays hi hv).cones ↔ σ = ⊥ ∨ σ = rayCone i v ∨ σ = rayCone i (-v) :=
  Iff.rfl

/-- Replacing `v` by `-v` yields the same fan. -/
theorem oppositeRays_neg (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    oppositeRays hi hv.neg = oppositeRays hi hv := by
  ext σ
  simp only [mem_oppositeRays_cones_iff, neg_neg]
  tauto

/-- Every cone of `oppositeRays hi hv` is regular. -/
theorem isRegular_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    (oppositeRays hi hv).IsRegular := by
  rw [isRegular_iff]
  intro σ hσ
  rcases (mem_oppositeRays_cones_iff hi hv σ).mp hσ with rfl | rfl | rfl
  · exact isRegularCone_bot hi
  · exact isRegularCone_rayCone hi hv
  · exact isRegularCone_rayCone hi hv.neg

/-- The zero cone belongs to `oppositeRays`. -/
theorem bot_mem_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    (⊥ : PointedCone ℝ V) ∈ (oppositeRays hi hv).cones := by
  simp

/-- The positive ray belongs to `oppositeRays`. -/
theorem rayCone_mem_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    rayCone i v ∈ (oppositeRays hi hv).cones := by
  simp

/-- The negative ray belongs to `oppositeRays`. -/
theorem rayCone_neg_mem_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    rayCone i (-v) ∈ (oppositeRays hi hv).cones := by
  simp

/-- The only cones of the opposite-ray fan below `rayCone i v` are itself and the zero cone. -/
theorem eq_bot_or_eq_rayCone_of_le (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v)
    {σ : PointedCone ℝ V} (hσ : σ ∈ (oppositeRays hi hv).cones) (h : σ ≤ rayCone i v) :
    σ = ⊥ ∨ σ = rayCone i v := by
  have hface := (oppositeRays hi hv).isFaceOf_of_le (rayCone_mem_oppositeRays hi hv) hσ h
  rw [rayCone_def] at hface ⊢
  exact hface.eq_bot_or_eq_of_hull_singleton (i v)

/-- A cone of the opposite-ray fan containing `rayCone i v` equals that ray. -/
theorem eq_rayCone_of_rayCone_le (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v)
    {σ : PointedCone ℝ V} (hσ : σ ∈ (oppositeRays hi hv).cones) (h : rayCone i v ≤ σ) :
    σ = rayCone i v := by
  rcases (mem_oppositeRays_cones_iff hi hv σ).mp hσ with rfl | rfl | rfl
  · exact (rayCone_ne_bot (hv.map_ne_zero hi.injective) (le_antisymm h bot_le)).elim
  · rfl
  · exact (rayCone_ne_bot (hv.map_ne_zero hi.injective)
      (by rw [← rayCone_inf_rayCone_neg i v, inf_eq_left.mpr h])).elim

/-- Any character `m` with `m v = 0` belongs to the dual semigroup of every cone in
`oppositeRays hi hv`. -/
theorem mem_dualSemigroup_oppositeRays_of_eval_eq_zero (hi : IsIntegralLattice i)
    {v : N} (hv : IsPrimitive v) {σ : PointedCone ℝ V}
    (hσ : σ ∈ (oppositeRays hi hv).cones) {m : N →+ ℤ} (hmv : m v = 0) :
    m ∈ dualSemigroup hi σ := by
  rcases (mem_oppositeRays_cones_iff hi hv σ).mp hσ with rfl | rfl | rfl
  · simp
  · exact (mem_dualSemigroup_rayCone_iff hi v m).mpr (by omega)
  · exact (mem_dualSemigroup_rayCone_neg_iff hi v m).mpr (by omega)

end Fan

end TauCeti.Toric
