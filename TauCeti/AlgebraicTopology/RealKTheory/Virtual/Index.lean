/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Shift

/-!
# Index of a pair of finite-rank projections

Each arrow identifies its source with two subspaces in the target and supplies
an isometry of their complements. The difference of ranks is consequently
constant along arrows. Conversely, two pairs of the same index have a common
target by adding copies of their negative summands to both coordinates.
-/

@[expose] public section

noncomputable section

open Module CategoryTheory

namespace TauCeti.RealKTheory.Virtual

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Difference of the two dimensions. -/
def Pair.index (X : Pair E) : ℤ :=
  (finrank ℝ X.p.toLinearMap.range : ℤ) - finrank ℝ X.q.toLinearMap.range

private theorem image_rank {p u : E →L[ℝ] E} (hp : IsStarProjection p)
    (fp : FiniteDimensional ℝ p.toLinearMap.range) (hu : star u * u = p) :
    IsStarProjection (u * star u) ∧ FiniteDimensional ℝ (u * star u).toLinearMap.range ∧
    finrank ℝ (u * star u).toLinearMap.range = finrank ℝ p.toLinearMap.range := by
  have hi := (IsStarPartialIsometry.of_star_mul_self_eq hp hu).isStarProjection_mul_star_self
  have fi := finiteDimensional_conj u fp
  rw [← hu, (IsStarPartialIsometry.of_star_mul_self_eq hp hu).mul_star_mul_self_assoc] at fi
  exact ⟨hi, fi, ((exists_partial_isometry_iff hp hi fp fi).mp ⟨u, hu, rfl⟩).symm⟩

private theorem complement_rank {p q u : E →L[ℝ] E} (hp : IsStarProjection p)
    (hq : IsStarProjection q)
    (fq : FiniteDimensional ℝ q.toLinearMap.range) (hu : star u * u = p) (h : q * u = u) :
    IsStarProjection (q - u * star u) ∧
    FiniteDimensional ℝ (q - u * star u).toLinearMap.range ∧
    finrank ℝ q.toLinearMap.range =
      finrank ℝ p.toLinearMap.range + finrank ℝ (q - u * star u).toLinearMap.range := by
  have fp : FiniteDimensional ℝ p.toLinearMap.range := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := q.toLinearMap.range.map (star u).toLinearMap) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, ⟨u x, DFunLike.congr_fun h x⟩, DFunLike.congr_fun hu x⟩
  obtain ⟨hi, fi, hr⟩ := image_rank hp fp hu
  have hs : star q = q := hq.isSelfAdjoint
  have hs' : star (u * star u) = u * star u := hi.isSelfAdjoint
  have ha : q * (u * star u) = u * star u := by rw [← mul_assoc, h]
  have hb : u * star u * q = u * star u := by
    have hg := congrArg star ha
    rwa [star_mul q, hs, hs'] at hg
  have hz : u * star u * (q - u * star u) = 0 := by
    rw [mul_sub, hb, hi.isIdempotentElem.eq, sub_self]
  have hc := hi.sub_of_mul_eq_right hq ha
  have fc := finiteDimensional_sub fq fi
  refine ⟨hc, fc, ?_⟩
  have hg := finrank_add_of_mul_eq_zero hi hc fi fc hz
  rwa [add_sub_cancel, hr] at hg

/-- An arrow preserves the index because its two complementary spaces are isometric. -/
theorem Emb.index_eq {X Y : Pair E} (f : Emb X Y) : X.index = Y.index := by
  obtain ⟨hp, fp, ip⟩ := complement_rank X.hp Y.hp Y.fp f.uu f.pu
  obtain ⟨hq, fq, iq⟩ := complement_rank X.hq Y.hq Y.fq f.vv f.qv
  have hr := (exists_partial_isometry_iff hp hq fp fq).mp ⟨f.w, f.ww, f.ww'⟩
  unfold Pair.index
  omega

/-- Every integer is the index of a pair in the real universe. -/
theorem Pair.index_surjective : Function.Surjective (Pair.index (E := U)) := by
  intro z
  obtain ⟨p, hp, fp, rp⟩ := exists_projection z.toNat
  obtain ⟨q, hq, fq, rq⟩ := exists_projection (-z).toNat
  refine ⟨⟨p, q, hp, hq, fp, fq⟩, ?_⟩
  change (finrank ℝ p.toLinearMap.range : ℤ) - finrank ℝ q.toLinearMap.range = z
  omega

private theorem matching_ranks {X Y : Pair E}
    (hp : finrank ℝ X.p.toLinearMap.range = finrank ℝ Y.p.toLinearMap.range)
    (hq : finrank ℝ X.q.toLinearMap.range = finrank ℝ Y.q.toLinearMap.range) :
    Nonempty (Emb X Y) := by
  obtain ⟨u, hu, hu'⟩ := (exists_partial_isometry_iff X.hp Y.hp X.fp Y.fp).mpr hp
  obtain ⟨v, hv, hv'⟩ := (exists_partial_isometry_iff X.hq Y.hq X.fq Y.fq).mpr hq
  exact ⟨Emb.ofPartialIsometries hu hu' hv hv'⟩

private theorem embed_with_extra {u p w : E →L[ℝ] E} (hp : IsStarProjection p)
    (fp : FiniteDimensional ℝ p.toLinearMap.range) (hu : star u * u = p)
    (hw : IsStarProjection w) (fw : FiniteDimensional ℝ w.toLinearMap.range)
    (hz : w * u = 0) :
    IsStarProjection (u * star u + w) ∧
    FiniteDimensional ℝ (u * star u + w).toLinearMap.range ∧
    finrank ℝ (u * star u + w).toLinearMap.range =
      finrank ℝ p.toLinearMap.range + finrank ℝ w.toLinearMap.range ∧
    (u * star u + w) * u = u ∧ w * (u * star u + w) = w ∧
    (u * star u + w) * w = w ∧ star u * w = 0 := by
  obtain ⟨hi, fi, hr⟩ := image_rank hp fp hu
  have ha : star u * w = 0 := by
    simpa only [star_mul, hw.isSelfAdjoint.star_eq, star_zero] using congrArg star hz
  have hb : u * star u * w = 0 := by rw [mul_assoc, ha, mul_zero]
  refine ⟨hi.add hw hb, finiteDimensional_add fi fw, ?_, ?_, ?_, ?_, ha⟩
  · rw [finrank_add_of_mul_eq_zero hi hw fi fw hb, hr]
  · rw [add_mul, hz, add_zero, (IsStarPartialIsometry.of_star_mul_self_eq hp hu).mul_star_mul_self]
  · rw [mul_add, ← mul_assoc, hz, zero_mul, zero_add, hw.isIdempotentElem.eq]
  · rw [add_mul, hb, zero_add, hw.isIdempotentElem.eq]

private theorem shift_orthogonal (p r : Op) :
    shift 2 1 * r * star (shift 2 1 * r) * (shift 2 0 * p) = 0 := by
  rw [star_mul, mul_assoc, mul_assoc (star r), ← mul_assoc (star (shift 2 1)),
    shift_star_mul_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_mul, mul_zero, mul_zero]

/-- Add a common orthogonal summand of any prescribed rank to both entries. -/
theorem Pair.stabilize (X : Pair U) (n : ℕ) :
    ∃ Y : Pair U, Nonempty (Emb X Y) ∧
      finrank ℝ Y.p.toLinearMap.range = finrank ℝ X.p.toLinearMap.range + n ∧
      finrank ℝ Y.q.toLinearMap.range = finrank ℝ X.q.toLinearMap.range + n := by
  obtain ⟨r, hr, fr, rr⟩ := exists_projection n
  let u := shift 2 0 * X.p
  let v := shift 2 0 * X.q
  let w := shift 2 1 * r * star (shift 2 1 * r)
  have hu : star u * u = X.p := shift_mul_initial 0 X.hp
  have hv : star v * v = X.q := shift_mul_initial 0 X.hq
  obtain ⟨hw, fw, rw'⟩ := image_rank hr fr (shift_mul_initial (1 : Fin 2) hr)
  have rw : finrank ℝ w.toLinearMap.range = n := rw'.trans rr
  have wu : w * u = 0 := shift_orthogonal X.p r
  have wv : w * v = 0 := shift_orthogonal X.q r
  obtain ⟨hp, fp, ip, pu, wp, _, _⟩ := embed_with_extra X.hp X.fp hu hw fw wu
  obtain ⟨hq, fq, iq, qv, _, qw, vw⟩ := embed_with_extra X.hq X.fq hv hw fw wv
  let Y : Pair U := ⟨u * star u + w, v * star v + w, hp, hq, fp, fq⟩
  refine ⟨Y, ⟨⟨u, v, w, hu, hv, ?_, ?_, ?_, pu,
    ?_, qv, wp, qw, wu, vw⟩⟩, ?_, ?_⟩
  · change star w * w = u * star u + w - u * star u
    rw [add_sub_cancel_left, isStarProjection_iff_star_mul_self_eq_self.mp hw]
  · change w * star w = v * star v + w - v * star v
    rw [add_sub_cancel_left, isStarProjection_iff_mul_star_self_eq_self.mp hw]
  · rw [← hu, (IsStarPartialIsometry.of_star_mul_self_eq X.hp hu).mul_star_mul_self_assoc]
  · rw [← hv, (IsStarPartialIsometry.of_star_mul_self_eq X.hq hv).mul_star_mul_self_assoc]
  · exact ip.trans (congrArg _ rw)
  · exact iq.trans (congrArg _ rw)

/-- Pairs with the same index have a common stabilization. -/
theorem Pair.connected {X Y : Pair U} (h : X.index = Y.index) :
    ∃ Z : Pair U, Nonempty (X ⟶ Z) ∧ Nonempty (Y ⟶ Z) := by
  obtain ⟨A, ⟨f⟩, ap, aq⟩ := X.stabilize (finrank ℝ Y.q.toLinearMap.range)
  obtain ⟨B, ⟨g⟩, bp, bq⟩ := Y.stabilize (finrank ℝ X.q.toLinearMap.range)
  unfold Pair.index at h
  obtain ⟨k⟩ := matching_ranks (X := A) (Y := B) (by omega) (by omega)
  exact ⟨B, ⟨f.comp k⟩, ⟨g⟩⟩

end TauCeti.RealKTheory.Virtual

end

end
