/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# Rescaling for Euclidean lattice transference

Positive scalar multiplication of the lattice multiplies its successive minima by the same
scalar, with the convex body held fixed. The dual scales by the reciprocal scalar. Thus if
a pair of oppositely indexed minima has product above a prescribed product of radii, one can
rescale so that both minima exceed the respective radii. The two short-vector spans then
have a common perpendicular, which is the geometric input to the Gaussian comparison in
Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*, Theorem 2.1.
-/

public section

open Module
open scoped Pointwise

namespace ZLattice

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilating the lattice by a nonnegative scalar multiplies the successive minima by that scalar,
without changing the convex body. At zero the admissible dilations form the empty set. -/
theorem successiveMin_smul_lattice (L : Submodule ℤ E) (K : ConvexBody E)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin (finrank ℝ E)) :
    successiveMin (c • L) K i = c * successiveMin L K i := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, Submodule.zero_eq_bot, zero_mul, successiveMin_def]
    suffices {t : ℝ | 0 ≤ t ∧ ∃ v : Fin (i + 1) → E,
        LinearIndependent ℝ v ∧ ∀ j, v j ∈ (⊥ : Submodule ℤ E) ∧ v j ∈ t • (K : Set E)} =
        ∅ by rw [this, Real.sInf_empty]
    exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hv, h⟩ ↦
      hv.ne_zero 0 (by simpa using (h 0).1)
  let f : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hf (x : E) : f x = c • x := by simp [f]
  have hinj : Function.Injective f := fun x y h ↦
    smul_right_injective E hc.ne' (by simpa only [hf] using h)
  have hL : L.map (f.toLinearMap.restrictScalars ℤ) = c • L := by
    apply SetLike.coe_injective
    simp only [Submodule.map_coe, LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe,
      Submodule.coe_pointwise_smul, hf, Set.image_smul]
  have hK : K.map f = c • K := by
    apply SetLike.coe_injective
    simp only [ConvexBody.coe_map, ConvexBody.coe_smul, hf, Set.image_smul]
  have h := successiveMin_map L K hinj (i := i) (j := i) rfl
  rw [hL, hK, successiveMin_smul _ _ hc.le, div_eq_iff hc.ne', mul_comm] at h
  exact h

end Normed

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The product of opposite Euclidean minima exceeds `r * s` exactly when some positive rescaling
makes the two minima strictly exceed `r` and `s`. The second minimum is taken on the dual of the
rescaled lattice. -/
theorem exists_pos_lt_successiveMin_smul_dual_iff (L : Submodule ℤ E)
    (i : Fin (finrank ℝ E)) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ c : ℝ, 0 < c ∧ r < successiveMin (c • L) (ConvexBody.closedUnitBall E) i ∧
      s < successiveMin (dual (c • L)) (ConvexBody.closedUnitBall E) i.rev) ↔
    r * s < successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev := by
  let K := ConvexBody.closedUnitBall E
  let a := successiveMin L K i
  let b := successiveMin (dual L) K i.rev
  have scaled {c : ℝ} (hc : 0 < c) :
      successiveMin (c • L) K i = c * a ∧ successiveMin (dual (c • L)) K i.rev = b / c := by
    refine ⟨successiveMin_smul_lattice L _ hc.le _, ?_⟩
    rw [dual_smul L hc.ne', successiveMin_smul_lattice _ _ (inv_nonneg.mpr hc.le), div_eq_inv_mul]
  constructor
  · rintro ⟨c, hc, hrc, hsc⟩
    have h₁ : r < c * a := (scaled hc).1 ▸ hrc
    have h₂ : s < b / c := (scaled hc).2 ▸ hsc
    calc r * s < (c * a) * (b / c) := mul_lt_mul_of_nonneg_of_pos h₁ h₂.le hr (hs.trans_lt h₂)
      _ = a * b := by field_simp
  · intro h
    have hab : 0 < a * b := (mul_nonneg hr hs).trans_lt h
    have ha : 0 < a := pos_of_mul_pos_left hab (successiveMin_nonneg (dual L) K i.rev)
    have hb : 0 < b := pos_of_mul_pos_right hab ha.le
    obtain ⟨c, hc₀, hrc, hsc⟩ : ∃ c : ℝ, 0 < c ∧ r < c * a ∧ s < b / c := by
      rcases hs.eq_or_lt with rfl | hs'
      · obtain ⟨c, hc, hrc⟩ := exists_pos_lt_mul ha r
        exact ⟨c, hc, hrc, div_pos hb hc⟩
      · have hbounds : r / a < b / s := (div_lt_div_iff₀ ha hs').mpr (by
          simpa only [mul_comm b a] using h)
        obtain ⟨c, hlow, hhigh⟩ := exists_between hbounds
        have hc : 0 < c := (div_nonneg hr ha.le).trans_lt hlow
        exact ⟨c, hc, (div_lt_iff₀ ha).mp hlow,
          (lt_div_iff₀ hc).mpr (by simpa only [mul_comm s c] using (lt_div_iff₀ hs').mp hhigh)⟩
    exact ⟨c, hc₀, (scaled hc₀).1.symm ▸ hrc, (scaled hc₀).2.symm ▸ hsc⟩

/-- If the product of opposite Euclidean minima exceeds the product of the two radii, there is a
positive rescaling for which the short-vector spans of the lattice and its dual have a common
perpendicular of any prescribed nonnegative norm. -/
theorem exists_rescale_orthogonal_of_lt_mul_successiveMin (L : Submodule ℤ E)
    (i : Fin (finrank ℝ E)) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : r * s < successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev) :
    ∃ c : ℝ, 0 < c ∧ ∃ u ∈ (shortVectorSpan (c • L) r)ᗮ ⊓
      (shortVectorSpan (dual (c • L)) s)ᗮ, ‖u‖ = t := by
  obtain ⟨c, hc, hrc, hsc⟩ := (exists_pos_lt_successiveMin_smul_dual_iff L i hr hs).mpr h
  exact ⟨c, hc, exists_mem_orthogonal_shortVectorSpan_dual (c • L) i hrc.le hsc.le ht⟩

end Euclidean

end ZLattice
