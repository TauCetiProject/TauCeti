/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Face.Finite
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.Regular

/-!
# The fan of two opposite rays

For a primitive lattice vector `v` in an integral lattice `i : N →+ V`, the zero cone `⊥`
together with the positive ray `ℝ≥0 v` and the negative ray `ℝ≥0 (-v)` form a finite regular fan
`TauCeti.Toric.Fan.oppositeRays`. Its toric variety is a `ℙ¹`-bundle over the torus
`(N / ℤv) ⊗ 𝔾_m`, covered by two affine charts corresponding to the two opposite rays and meeting
in the dense torus chart of the zero cone.

## Main declarations

* `TauCeti.Toric.posRayCone`: the pointed cone `ℝ≥0 v` spanned by `i v`.
* `TauCeti.Toric.Fan.oppositeRays`: the regular fan `{⊥, posRayCone i v, posRayCone i (-v)}`.
* `TauCeti.Toric.Fan.oppositeRays_neg`: replacing `v` by `-v` gives the same fan.
* `TauCeti.Toric.mem_dualSemigroup_posRayCone_iff` and
  `TauCeti.Toric.mem_dualSemigroup_negRayCone_iff`: membership in the dual semigroups of the
  two rays.
* `TauCeti.Toric.isLocalization_away_faceAffineChartRingMap_posRay`: inverting a character taking
  value `1` on `v` localizes the chart ring of the positive ray to the torus ring.
* `TauCeti.Toric.affineChartRingBotEquiv`: identification of the zero-cone chart ring with
  `AddMonoidAlgebra R (N →+ ℤ)`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.2.
* W. Fulton, *Introduction to Toric Varieties*, §§1.4 and 2.4.
-/

public section

open AlgebraicGeometry AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

section Cone

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The pointed cone `ℝ≥0 v` spanned by the image of a lattice vector `v`. -/
def posRayCone (i : N →+ V) (v : N) : PointedCone ℝ V :=
  PointedCone.hull ℝ {i v}

/-- A vector belongs to `posRayCone i v` iff it is a nonnegative real multiple of `i v`. -/
@[simp]
theorem mem_posRayCone_iff (i : N →+ V) (v : N) (x : V) :
    x ∈ posRayCone i v ↔ ∃ r : ℝ, 0 ≤ r ∧ r • i v = x :=
  PointedCone.mem_hull_singleton

/-- The lattice generator `i v` lies in `posRayCone i v`. -/
theorem mem_posRayCone_self (i : N →+ V) (v : N) : i v ∈ posRayCone i v :=
  (mem_posRayCone_iff i v (i v)).mpr ⟨1, zero_le_one, one_smul _ _⟩

/-- The cone `posRayCone i v` as a `ToricRay` of itself when `i v ≠ 0`. -/
def posRayConeRay {i : N →+ V} {v : N} (hiv : i v ≠ 0) : ToricRay (posRayCone i v) :=
  ToricRay.hullSingleton hiv

/-- The underlying cone of `posRayConeRay` is `posRayCone i v`. -/
theorem toPointedCone_posRayConeRay {i : N →+ V} {v : N} (hiv : i v ≠ 0) :
    (posRayConeRay hiv).toPointedCone = posRayCone i v :=
  ToricRay.toPointedCone_hullSingleton hiv

/-- The positive and negative ray cones of a nonzero lattice vector meet only at `0`. -/
theorem posRayCone_inf_neg (hi : IsIntegralLattice i) {v : N} (hv : v ≠ 0) :
    posRayCone i v ⊓ posRayCone i (-v) = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨a, ha, rfl⟩ := (mem_posRayCone_iff i v x).mp hx.1
  obtain ⟨b, hb, hbx⟩ := (mem_posRayCone_iff i (-v) (a • i v)).mp hx.2
  have hiv : i v ≠ 0 := fun h ↦ hv (hi.injective (h.trans (map_zero i).symm))
  have ha0 : a = 0 := by
    have hsum : (a + b) • i v = 0 := by
      simp only [add_smul, map_neg, smul_neg] at hbx ⊢
      rw [← hbx, neg_add_cancel]
    have : a + b = 0 := (smul_eq_zero.mp hsum).resolve_right hiv
    linarith
  simp [ha0]

/-- The cone spanned by a primitive lattice vector is regular. -/
theorem isRegularCone_posRayCone (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    IsRegularCone i (posRayCone i v) :=
  isRegularCone_hull_singleton hi hv

/-- An integral character lies in the dual semigroup of `posRayCone i v` iff `0 ≤ m v`. -/
theorem mem_dualSemigroup_posRayCone_iff (hi : IsIntegralLattice i) (v : N) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi (posRayCone i v) ↔ 0 ≤ m v := by
  rw [posRayCone, ← Set.image_singleton, mem_dualSemigroup_hull_image]
  simp

/-- An integral character lies in the dual semigroup of `posRayCone i (-v)` iff `m v ≤ 0`. -/
theorem mem_dualSemigroup_negRayCone_iff (hi : IsIntegralLattice i) (v : N) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi (posRayCone i (-v)) ↔ m v ≤ 0 := by
  rw [mem_dualSemigroup_posRayCone_iff, map_neg, neg_nonneg]

end Cone

namespace Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The finite regular fan `{⊥, ℝ≥0 v, ℝ≥0 (-v)}` attached to a primitive lattice vector `v`. -/
def oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) : Fan i where
  lattice := hi
  cones := {⊥, posRayCone i v, posRayCone i (-v)}
  finite_cones := (Set.finite_singleton _).insert _ |>.insert _
  isToricCone σ hσ := by
    rcases hσ with rfl | rfl | rfl
    · exact isToricCone_bot i
    · exact (isRegularCone_posRayCone hi hv).toIsToricCone
    · exact (isRegularCone_posRayCone hi hv.neg).toIsToricCone
  mem_of_isFaceOf σ τ hσ hτσ := by
    rcases hσ with rfl | rfl | rfl
    · simp [PointedCone.IsFaceOf.le hτσ |>.antisymm bot_le]
    · rcases hτσ.eq_bot_or_eq_of_hull_singleton (i v) with h | h <;> simp [posRayCone, h]
    · rcases hτσ.eq_bot_or_eq_of_hull_singleton (i (-v)) with h | h <;> simp [posRayCone, h]
  inf_isFaceOf_left σ τ hσ hτ := by
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl
    · simp [PointedCone.IsFaceOf.refl]
    · simp [PointedCone.IsFaceOf.refl]
    · simp [PointedCone.IsFaceOf.refl]
    · simpa [bot_inf_eq] using (isRegularCone_posRayCone hi hv).salient.bot_isFaceOf
    · simp [PointedCone.IsFaceOf.refl]
    · rw [posRayCone_inf_neg hi hv.ne_zero]
      exact (isRegularCone_posRayCone hi hv).salient.bot_isFaceOf
    · simpa [bot_inf_eq] using (isRegularCone_posRayCone hi hv.neg).salient.bot_isFaceOf
    · rw [inf_comm, posRayCone_inf_neg hi hv.ne_zero]
      exact (isRegularCone_posRayCone hi hv.neg).salient.bot_isFaceOf
    · simp [PointedCone.IsFaceOf.refl]

/-- Membership in the cones of `oppositeRays hi hv`. -/
@[simp]
theorem mem_oppositeRays_cones_iff (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v)
    (σ : PointedCone ℝ V) :
    σ ∈ (oppositeRays hi hv).cones ↔ σ = ⊥ ∨ σ = posRayCone i v ∨ σ = posRayCone i (-v) :=
  Iff.rfl

/-- Replacing `v` by `-v` yields the same fan. -/
theorem oppositeRays_neg (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    oppositeRays hi hv.neg = oppositeRays hi hv := by
  ext σ
  simp only [mem_oppositeRays_cones_iff, neg_neg]
  tauto

/-- Every cone of `oppositeRays hi hv` is regular. -/
theorem isRegular_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    ∀ ⦃σ⦄, σ ∈ (oppositeRays hi hv).cones → IsRegularCone i σ := by
  rintro σ (rfl | rfl | rfl)
  · exact isRegularCone_bot hi
  · exact isRegularCone_posRayCone hi hv
  · exact isRegularCone_posRayCone hi hv.neg

/-- The zero cone belongs to `oppositeRays`. -/
theorem bot_mem_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    (⊥ : PointedCone ℝ V) ∈ (oppositeRays hi hv).cones := by
  simp

/-- The positive ray belongs to `oppositeRays`. -/
theorem posRayCone_mem_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    posRayCone i v ∈ (oppositeRays hi hv).cones := by
  simp

/-- The negative ray belongs to `oppositeRays`. -/
theorem negRayCone_mem_oppositeRays (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    posRayCone i (-v) ∈ (oppositeRays hi hv).cones := by
  simp

end Fan

section Localization

variable (R : Type*) [CommSemiring R] {N V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)

/-- The coordinate ring of the zero-cone chart is isomorphic to `AddMonoidAlgebra R (N →+ ℤ)`. -/
noncomputable def affineChartRingBotEquiv :
    affineChartRing R hi (⊥ : PointedCone ℝ V) ≃ₐ[R] AddMonoidAlgebra R (N →+ ℤ) :=
  AddMonoidAlgebra.domCongr R R (denseTorusDualEquiv hi)

/-- `affineChartRingBotEquiv` sends a monomial to the monomial of its underlying character. -/
@[simp]
theorem affineChartRingBotEquiv_single (m : dualSemigroup hi (⊥ : PointedCone ℝ V)) (r : R) :
    affineChartRingBotEquiv R hi (single m r) = single (m : N →+ ℤ) r := by
  simp [affineChartRingBotEquiv]

/-- Inverting a character `e` with `e v = 1` localizes the chart ring of `posRayCone i v` to the
zero-cone chart ring. -/
theorem isLocalization_away_faceAffineChartRingMap_posRay {v : N} (hv : IsPrimitive v)
    {e : N →+ ℤ} (he : e v = 1) :
    let ePos : dualSemigroup hi (posRayCone i v) :=
      ⟨e, (mem_dualSemigroup_posRayCone_iff hi v e).mpr (by omega)⟩
    letI := (faceAffineChartRingMap R hi
      ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
    IsLocalization.Away (single ePos (1 : R)) (affineChartRing R hi (⊥ : PointedCone ℝ V)) := by
  intro ePos
  rw [faceAffineChartRingMap_toRingHom]
  refine TauCeti.AddMonoidAlgebra.isLocalization_away_mapDomainRingHom R _
    (AddSubmonoid.inclusion_injective _) ePos ?_ fun y ↦ ?_
  · refine ⟨⟨_, ⟨-e, by simp⟩, ?_, ?_⟩, rfl⟩ <;> ext1 <;> simp [ePos]
  · refine ⟨(-y.val v).toNat, ⟨y.val + (-y.val v).toNat • e, ?_⟩, Subtype.ext (by simp [ePos])⟩
    rw [mem_dualSemigroup_posRayCone_iff]
    simp [he]
    omega

end Localization

end TauCeti.Toric
