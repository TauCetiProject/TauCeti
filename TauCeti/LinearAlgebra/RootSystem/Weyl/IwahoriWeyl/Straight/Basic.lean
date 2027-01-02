/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange

/-!
# Straight elements of the Iwahori–Weyl group

Let `P` be a reduced root datum with cocharacter lattice `N` and base `b`, let `δ` be an
automorphism of `P` which preserves `b`, and let `σ` be conjugation by `δ` on the Iwahori–Weyl group
`N ⋊ W`, for instance the action of Frobenius for an unramified group. An element `w` is
`σ`-straight if `ℓ (w · σ w ⋯ σ^(n-1) w) = n ℓ(w)` for all `n` (`MonoidHom.IsStraight`).

Let `ν` be the Newton point of `w`, which exists if `w` is periodic under `σ`, and `ν⁺` the dominant
element of its Weyl orbit. This file proves that three conditions on `w` are equivalent.

* `w` is `σ`-straight.
* `ℓ(w) = ⟨2ρ, ν⁺⟩`, for the sum `2ρ` of the positive roots. In general `⟨2ρ, ν⁺⟩ ≤ ℓ(w)`.
* `w` is **fundamental for its Newton point**: `w` shifts the fundamental alcove along a root `αⱼ`
  by `0` if `αⱼ(ν) = 0`, by a nonnegative integer if `αⱼ(ν) > 0`, and by a nonpositive integer if
  `αⱼ(ν) < 0`. The shift is `RootPairing.Base.alcoveShift`.

The third condition is about the decomposition of the Iwahori subgroup `I` of the fundamental alcove
for the parabolic subgroup `M_ν N_ν` of `ν`. The roots of `M_ν` satisfy `αⱼ(ν) = 0`, those of its
unipotent radical `N_ν` satisfy `αⱼ(ν) > 0`, and those of the opposite unipotent radical `N_ν⁻`
satisfy `αⱼ(ν) < 0`. Let `φ` be `σ` followed by conjugation by a lift of `w`. It maps the root group
of `(w δ)⁻¹ αⱼ` in `I` onto the root group of `αⱼ` in `I`, shifted by `alcoveShift w j` steps of its
filtration, and `(w δ)⁻¹ αⱼ` takes the same value as `αⱼ` on `ν`
(`RootPairing.root'_indexEquiv_symm_newtonPoint`). So the condition says on root groups that `φ`
maps `I ∩ M_ν` onto itself and `I ∩ N_ν` into itself, and that `φ⁻¹` maps `I ∩ N_ν⁻` into itself.
For a straight `w`, the sum of the shifts over the roots of `N_ν`, which is the codimension of
`φ (I ∩ N_ν)` in `I ∩ N_ν`, is `ℓ(w)`. The map `φ` contracts `I ∩ N_ν`: the shift of the `m`-th
twisted norm of `w` along a root of `N_ν` tends to infinity with `m`.

This file is about the Iwahori–Weyl group only. The statements on `I` and `φ` are explanations.

## Main results

* `RootPairing.Base.isStraight_iff_forall_alcoveShift_nonneg` and
  `RootPairing.Base.isStraight_iff_alcoveShift`: **an element is straight exactly when it is
  fundamental for its Newton point.**
* `RootPairing.Base.toLinearMap_twoWeylVector_dominantNewtonPoint_nonneg`: `0 ≤ ⟨2ρ, ν⁺⟩`.
* `RootPairing.Base.toLinearMap_twoWeylVector_dominantNewtonPoint_le` and
  `RootPairing.Base.isStraight_iff_iwahoriWeylLength_eq`: **the length is at least `⟨2ρ, ν⁺⟩`, with
  equality exactly for the straight elements.**
* `RootPairing.Base.iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_hodgeDiamond`: the
  length of a translation through the rational Hodge invariant.
* `RootPairing.Base.isStraight_of_iwahoriWeylLength_twistedNorm_eq`: straightness can be tested on
  one twisted norm which is a translation.
* `RootPairing.Base.isStraight_cocharacterTranslation_of_apply_eq_self`: the translations which are
  fixed by `σ` are straight.
* `RootPairing.Base.iwahoriWeylLength_eq_sum_alcoveShift_of_isStraight`: the length of a straight
  element as a sum of shifts over the roots that are positive on its Newton point.
* `RootPairing.Base.tendsto_alcoveShift_twistedNorm_atTop` and
  `RootPairing.Base.tendsto_alcoveShift_twistedNorm_atBot`: the shifts of the twisted norms along a
  root which is positive, respectively negative, on the Newton point tend to `∞`, respectively `-∞`.
* `RootPairing.Base.isStraight_iff_iwahoriWeylLength_eq_zero`: if all roots vanish on the Newton
  point, only the elements of length zero are straight.
* `RootPairing.Base.isStraight_weylGroupToExtendedAffine_iff`: the only straight element of the
  finite Weyl group is `1`, if `σ` maps the finite Weyl group into itself.
* `RootPairing.Base.isStraight_cocharacterTranslation`: the translations by dominant cocharacters
  are straight.
* `RootPairing.Base.isStraight_cocharacterTranslation_iff`: the translation by `x` is straight
  exactly when every root which is positive on `x` is positive on its Newton point.
* `RootPairing.Base.root'_eq_zero_of_isStraight_of_root'_newtonPoint_eq_zero`: **if the
  translation by `x` is straight, the roots which vanish on its Newton point vanish on `x`.**

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, §13 (fundamental elements).
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §3 (straight elements and the length formula).
* S. Nie, *Fundamental elements of an affine Weyl group*, Math. Ann. 362 (2015), 485–499,
  Theorem 1.3 (straight elements are fundamental).
-/

public section

open Filter Function Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base}
  {δ : P.Aut} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {w : P.extendedAffineWeylGroup} {n : ℕ} {x : N} {j : ι}

/-! ### Twisted norms which are translations -/

/-- If the `n`-th twisted norm of `w` is the translation by `x`, the twisted norm of length
`n q + r` shifts the fundamental alcove along `αⱼ` by `q αⱼ(x)` more than the one of length `r`. -/
theorem alcoveShift_twistedNorm_mul_add (b : P.Base)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) (q r : ℕ) (j : ι) :
    b.alcoveShift (σ.twistedNorm (n * q + r) w) j =
      q * P.root' j x + b.alcoveShift (σ.twistedNorm r w) j := by
  have hx : σ.twistedNorm (n * q) w = P.cocharacterTranslation (.ofAdd (q • x)) := by
    obtain rfl | hq := eq_or_ne q 0
    · simp
    · exact twistedNorm_eq_cocharacterTranslation (h.mul_right hq)
  rw [MonoidHom.twistedNorm_add, MonoidHom.iterate_twistedNorm, (h.isPeriodicPt.mul_const q).eq,
    alcoveShift_mul, hx, alcoveShift_cocharacterTranslation]
  simp

/-- If the `n`-th twisted norm of `w` is the translation by `x`, it shifts the fundamental alcove
along `αⱼ` by `αⱼ(x)`. -/
theorem alcoveShift_twistedNorm_of_isNormTranslation (b : P.Base)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) (j : ι) :
    b.alcoveShift (σ.twistedNorm n w) j = P.root' j x := by
  simpa using b.alcoveShift_twistedNorm_mul_add h 1 0 j

/-! ### Roots on the Newton point -/

variable [Module.Free ℤ N] [Module.Finite ℤ N]

local notation "ν" => P.extendedAffineWeylGroup.subtype.newtonPoint σ w

/-- **Contraction.** The twisted norms of `w` shift the fundamental alcove arbitrarily far along
every root which is positive on the Newton point of `w`. -/
theorem tendsto_alcoveShift_twistedNorm_atTop (b : P.Base)
    (hj : 0 < (P.baseChange ℚ).root' j ν) :
    Tendsto (fun m ↦ b.alcoveShift (σ.twistedNorm m w) j) atTop atTop := by
  -- Without a twisted norm which is a translation, the Newton point would be `0`.
  obtain ⟨n, x, h⟩ : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x := by
    by_contra hw
    simp [MonoidHom.newtonPoint_of_not_exists hw] at hj
  have hn : 0 < n := Nat.pos_of_ne_zero h.ne_zero
  rw [root'_newtonPoint h, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn), Int.cast_pos] at hj
  obtain ⟨c, hc⟩ := ((Finset.range n).image fun r ↦ b.alcoveShift (σ.twistedNorm r w) j).bddBelow
  -- The shift of the norm of length `m` is at least `m / n + c`, for a constant `c`.
  have hle (m : ℕ) : ((m / n : ℕ) : ℤ) + c ≤ b.alcoveShift (σ.twistedNorm m w) j := by
    rw [← Nat.div_add_mod m n, b.alcoveShift_twistedNorm_mul_add h, Nat.div_add_mod]
    refine add_le_add (le_mul_of_one_le_right (Int.natCast_nonneg _) hj) (hc ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt m hn)))
  exact tendsto_atTop_mono hle (tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hn.ne')))

/-- The twisted norms of `w` shift the fundamental alcove arbitrarily far down along every root
which is negative on the Newton point of `w`. -/
theorem tendsto_alcoveShift_twistedNorm_atBot (b : P.Base)
    (hj : (P.baseChange ℚ).root' j ν < 0) :
    Tendsto (fun m ↦ b.alcoveShift (σ.twistedNorm m w) j) atTop atBot := by
  have h := b.tendsto_alcoveShift_twistedNorm_atTop (σ := σ) (w := w) (j := P.reflectionPerm j j)
    (by simpa using hj)
  simpa using h

/-! ### Straight elements are the fundamental ones -/

variable [Finite ι] [P.IsReduced] [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- For a permutation `φ` of the roots, `n ℓ(w)` is the sum over all roots `αⱼ` of the positive
shifts of `w` along the `n` roots `αⱼ, α_{φ j}, …`. -/
private theorem mul_iwahoriWeylLength_eq_sum [Fintype ι] (b : P.Base) (φ : Equiv.Perm ι)
    (w : P.extendedAffineWeylGroup) (n : ℕ) :
    n * b.iwahoriWeylLength w =
      ∑ j, ∑ i ∈ Finset.range n, (b.alcoveShift w (φ^[i] j)).toNat := by
  have h (i : ℕ) : ∑ j, (b.alcoveShift w (φ^[i] j)).toNat = b.iwahoriWeylLength w := by
    rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift, Equiv.Perm.iterate_eq_pow]
    exact Equiv.sum_comp (φ ^ i) fun j ↦ (b.alcoveShift w j).toNat
  rw [Finset.sum_comm]
  simp [h]

/-- If the `n`-th twisted norm of `w` is the translation by `x` and has length `n ℓ(w)`, then `w`
does not shift the alcove down along a root which is nonnegative on `x`. This needs only that the
shifts of the twisted norms are the sums of the shifts of `w` along the orbits of a permutation `φ`
of the roots. -/
private theorem alcoveShift_nonneg_of_iwahoriWeylLength_twistedNorm_eq {φ : Equiv.Perm ι}
    (hshift : ∀ m j, b.alcoveShift (σ.twistedNorm m w) j =
      ∑ i ∈ Finset.range m, b.alcoveShift w (φ^[i] j))
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
    (hl : b.iwahoriWeylLength (σ.twistedNorm n w) = n * b.iwahoriWeylLength w)
    (hj : 0 ≤ P.root' j x) : 0 ≤ b.alcoveShift w j := by
  have := Fintype.ofFinite ι
  -- The positive part of a sum is at most the sum of the positive parts, so the hypothesis on the
  -- length gives equality for each root.
  have hle (j : ι) : (b.alcoveShift (σ.twistedNorm n w) j).toNat ≤
      ∑ i ∈ Finset.range n, (b.alcoveShift w (φ^[i] j)).toNat := by
    rw [hshift, Int.toNat_le, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ Int.self_le_toNat _
  rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift, b.mul_iwahoriWeylLength_eq_sum φ] at hl
  have heq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hl j (Finset.mem_univ j)
  -- For `αⱼ` the sum is `αⱼ(x) ≥ 0`, so every term is equal to its positive part.
  have hsum : ∑ i ∈ Finset.range n, b.alcoveShift w (φ^[i] j) =
      ∑ i ∈ Finset.range n, ((b.alcoveShift w (φ^[i] j)).toNat : ℤ) := by
    rw [← Nat.cast_sum, ← heq, Int.toNat_of_nonneg
      (b.alcoveShift_twistedNorm_of_isNormTranslation h j ▸ hj), hshift]
  have h0 := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Int.self_le_toNat _).mp hsum 0
    (Finset.mem_range.mpr (Nat.pos_of_ne_zero h.ne_zero))
  rw [iterate_zero_apply] at h0
  exact h0 ▸ Int.natCast_nonneg _

/-- If a twisted norm of `w` is the translation by `x`, and `w` does not shift the alcove down along
any root which is nonnegative on `x`, then `w` is straight. The shifts of the twisted norms are as
in the previous lemma. -/
private theorem isStraight_of_forall_alcoveShift_nonneg {φ : Equiv.Perm ι}
    (hshift : ∀ m j, b.alcoveShift (σ.twistedNorm m w) j =
      ∑ i ∈ Finset.range m, b.alcoveShift w (φ^[i] j))
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
    (hw : ∀ j, 0 ≤ P.root' j x → 0 ≤ b.alcoveShift w j) :
    σ.IsStraight b.iwahoriWeylLength w := by
  have := Fintype.ofFinite ι
  refine MonoidHom.isStraight_iff.mpr fun m ↦ ?_
  -- Compare the shifts of the twisted norm of length `n + 1` with those of `w`.
  have hx (i : ℕ) (j : ι) : P.root' (φ^[i] j) x = P.root' j x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := b.alcoveShift_twistedNorm_mul_add h 1 1 (φ^[i] j)
      have h2 := b.alcoveShift_twistedNorm_of_isNormTranslation h (φ (φ^[i] j))
      rw [hshift] at h1 h2
      simp only [mul_one, Finset.sum_range_succ', iterate_succ_apply, h2] at h1
      simpa [ih, ← iterate_succ_apply' φ] using h1
  rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift, b.mul_iwahoriWeylLength_eq_sum φ]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [hshift]
  -- The shifts along the roots `α_{φⁱ j}` all have the sign of `αⱼ(x)`.
  obtain hj | hj := le_total 0 (P.root' j x)
  · exact Int.toNat_sum_of_nonneg fun i _ ↦ hw _ ((hx i j).symm ▸ hj)
  · have hnonpos (i : ℕ) : b.alcoveShift w (φ^[i] j) ≤ 0 := by
      simpa using hw (P.reflectionPerm (φ^[i] j) (φ^[i] j)) (by simpa [hx] using hj)
    rw [Int.toNat_of_nonpos (Finset.sum_nonpos fun i _ ↦ hnonpos i)]
    exact (Finset.sum_eq_zero fun i _ ↦ Int.toNat_of_nonpos (hnonpos i)).symm

/-- **Straightness can be tested on one twisted norm** which is a translation. -/
theorem isStraight_of_iwahoriWeylLength_twistedNorm_eq (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
    (hl : b.iwahoriWeylLength (σ.twistedNorm n w) = n * b.iwahoriWeylLength w) :
    σ.IsStraight b.iwahoriWeylLength w :=
  have hshift := b.alcoveShift_twistedNorm hδ hσ w
  isStraight_of_forall_alcoveShift_nonneg hshift h fun _ ↦
    alcoveShift_nonneg_of_iwahoriWeylLength_twistedNorm_eq hshift h hl

/-- The criterion for straight elements below, if the shifts of the twisted norms of `w` are the
sums of the shifts of `w` along the orbits of a permutation `φ` of the roots. -/
private theorem isStraight_iff_forall_alcoveShift_nonneg_of_forall_eq_sum {φ : Equiv.Perm ι}
    (hshift : ∀ m j, b.alcoveShift (σ.twistedNorm m w) j =
      ∑ i ∈ Finset.range m, b.alcoveShift w (φ^[i] j))
    (hw : w ∈ periodicPts σ) :
    σ.IsStraight b.iwahoriWeylLength w ↔
      ∀ j, 0 ≤ (P.baseChange ℚ).root' j ν → 0 ≤ b.alcoveShift w j := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨n, x, h⟩ := exists_isNormTranslation hw
  simp only [root'_newtonPoint_nonneg_iff h]
  exact ⟨fun hs j ↦ alcoveShift_nonneg_of_iwahoriWeylLength_twistedNorm_eq hshift h
    (MonoidHom.isStraight_iff.mp hs n), isStraight_of_forall_alcoveShift_nonneg hshift h⟩

/-- **An element is straight exactly when it is fundamental for its Newton point `ν`**: it does not
shift the fundamental alcove down along any root `αⱼ` with `αⱼ(ν) ≥ 0`. These are the roots of the
parabolic subgroup of `ν`. -/
theorem isStraight_iff_forall_alcoveShift_nonneg (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (hw : w ∈ periodicPts σ) :
    σ.IsStraight b.iwahoriWeylLength w ↔
      ∀ j, 0 ≤ (P.baseChange ℚ).root' j ν → 0 ≤ b.alcoveShift w j :=
  isStraight_iff_forall_alcoveShift_nonneg_of_forall_eq_sum (b.alcoveShift_twistedNorm hδ hσ w) hw

/-- **An element is straight exactly when it is fundamental for its Newton point `ν`**, in terms of
the Levi decomposition of `ν`. It does not shift the fundamental alcove along the roots of the
centralizer of `ν`, it does not shift it down along the roots which are positive on `ν`, and it does
not shift it up along those which are negative on `ν`. -/
theorem isStraight_iff_alcoveShift (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (hw : w ∈ periodicPts σ) :
    σ.IsStraight b.iwahoriWeylLength w ↔
      (∀ j, (P.baseChange ℚ).root' j ν = 0 → b.alcoveShift w j = 0) ∧
      (∀ j, 0 < (P.baseChange ℚ).root' j ν → 0 ≤ b.alcoveShift w j) ∧
      ∀ j, (P.baseChange ℚ).root' j ν < 0 → b.alcoveShift w j ≤ 0 := by
  rw [isStraight_iff_forall_alcoveShift_nonneg hδ hσ hw]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, _⟩ j hj ↦ hj.eq_or_lt.elim (fun h ↦ (h0 j h.symm).ge) (h1 j)⟩
  have h' (j : ι) (hj : (P.baseChange ℚ).root' j ν ≤ 0) : b.alcoveShift w j ≤ 0 := by
    simpa using h (P.reflectionPerm j j) (by simpa using hj)
  exact ⟨fun j hj ↦ (h' j hj.le).antisymm (h j hj.ge), fun j hj ↦ h j hj.le, fun j hj ↦ h' j hj.le⟩

/-- **The length of a straight element** is the sum of its shifts of the fundamental alcove along
the roots which are positive on its Newton point. -/
theorem iwahoriWeylLength_eq_sum_alcoveShift_of_isStraight [Fintype ι] (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (hw : w ∈ periodicPts σ)
    (hs : σ.IsStraight b.iwahoriWeylLength w) :
    (b.iwahoriWeylLength w : ℤ) =
      ∑ j with 0 < (P.baseChange ℚ).root' j ν, b.alcoveShift w j := by
  obtain ⟨h0, h1, h2⟩ := (isStraight_iff_alcoveShift hδ hσ hw).mp hs
  rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift, Nat.cast_sum, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  split_ifs with hj
  · exact Int.toNat_of_nonneg (h1 j hj)
  · obtain hj | hj := (not_lt.mp hj).eq_or_lt
    · simp [h0 j hj]
    · simp [h2 j hj]

/-- **If all roots vanish on the Newton point of `w`, then `w` is straight exactly when it has
length zero.** For a reductive group, the lifts of such an element are basic. -/
theorem isStraight_iff_iwahoriWeylLength_eq_zero (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (hw : w ∈ periodicPts σ)
    (hν : ∀ j, (P.baseChange ℚ).root' j ν = 0) :
    σ.IsStraight b.iwahoriWeylLength w ↔ b.iwahoriWeylLength w = 0 := by
  rw [isStraight_iff_alcoveShift hδ hσ hw, iwahoriWeylLength_eq_zero_iff_alcoveShift]
  simp [hν]

/-- **The only straight element of the finite Weyl group is `1`**, for every `σ` which maps the
finite Weyl group into itself. In particular a simple reflection of the finite Weyl group is not
straight. -/
theorem isStraight_weylGroupToExtendedAffine_iff
    (hσ : ∀ u, σ (P.weylGroupToExtendedAffine u) ∈ P.weylGroupToExtendedAffine.range)
    {v : P.weylGroup} :
    σ.IsStraight b.iwahoriWeylLength (P.weylGroupToExtendedAffine v) ↔ v = 1 := by
  refine ⟨fun hs ↦ ?_, fun hv ↦ ?_⟩
  · -- The lengths of the twisted norms are bounded by the number of roots.
    obtain ⟨u, hu⟩ := σ.twistedNorm_mem (H := P.weylGroupToExtendedAffine.range)
      (by rintro _ ⟨u, rfl⟩; exact hσ u) (MonoidHom.mem_range.mpr ⟨v, rfl⟩) (Nat.card ι + 1)
    have hl := MonoidHom.isStraight_iff.mp hs (Nat.card ι + 1)
    rw [← hu, iwahoriWeylLength_weylGroupToExtendedAffine,
      iwahoriWeylLength_weylGroupToExtendedAffine] at hl
    have hle := Set.ncard_le_card (inversions P b u)
    rw [← inversions_eq_empty_iff_eq_one (P := P) (b := b), ← ncard_eq_zero]
    by_contra h0
    have := Nat.le_mul_of_pos_right (Nat.card ι + 1) (Nat.pos_of_ne_zero h0)
    omega
  · rw [hv, map_one]
    exact MonoidHom.isStraight_one b.iwahoriWeylLength_one

/-- **The translations which are fixed by `σ` are straight.** For `σ = id` these are all
translations. -/
theorem isStraight_cocharacterTranslation_of_apply_eq_self {x : N}
    (hx : σ (P.cocharacterTranslation (.ofAdd x)) = P.cocharacterTranslation (.ofAdd x)) :
    σ.IsStraight b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) :=
  MonoidHom.isStraight_iff.2 fun n ↦ by
    rw [MonoidHom.twistedNorm_eq_pow_of_apply_eq_self _ hx, ← map_pow, ← ofAdd_nsmul,
      b.iwahoriWeylLength_cocharacterTranslation_nsmul]

/-- **The translations by dominant cocharacters are straight.** -/
theorem isStraight_cocharacterTranslation (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) {x : N}
    (hx : x ∈ dominantChamber P.flip b.flip) :
    σ.IsStraight b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) := by
  -- The twisted norms are translations by dominant cocharacters, on which the length is additive.
  suffices h : ∀ n, ∃ y ∈ dominantChamber P.flip b.flip,
      σ.twistedNorm n (P.cocharacterTranslation (.ofAdd x)) = P.cocharacterTranslation (.ofAdd y) ∧
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd y)) =
          n * b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) by
    refine MonoidHom.isStraight_iff.mpr fun n ↦ ?_
    obtain ⟨y, -, hy, hl⟩ := h n
    rw [hy, hl]
  intro n
  induction n with
  | zero => exact ⟨0, zero_mem_dominantChamber _ _, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hn, hl⟩ := ih
    have hy' : δ.coweightEquiv.symm y ∈ dominantChamber P.flip b.flip := by
      rwa [← coweightEquiv_apply_mem_dominantChamber_flip_iff hδ, LinearEquiv.apply_symm_apply]
    have hyσ : σ (P.cocharacterTranslation (.ofAdd y)) =
        P.cocharacterTranslation (.ofAdd (δ.coweightEquiv.symm y)) :=
      (hσ _).trans (P.conjExtendedAffineWeylGroup_cocharacterTranslation δ _)
    have hadd := P.flip.add_mem_dominantChamber b.flip hx hy'
    refine ⟨x + δ.coweightEquiv.symm y, hadd, ?_, ?_⟩
    · rw [MonoidHom.twistedNorm_succ, hn, hyσ, ofAdd_add, map_mul]
    · have hly : b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd (δ.coweightEquiv.symm y))) =
          b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd y)) := by
        rw [← hyσ, hσ, b.iwahoriWeylLength_conjExtendedAffineWeylGroup hδ]
      have h : (b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd
          (x + δ.coweightEquiv.symm y))) : ℤ) = b.iwahoriWeylLength (P.cocharacterTranslation
            (.ofAdd x)) + b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd y)) := by
        rw [← hly, b.iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber hadd,
          b.iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber hx,
          b.iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber hy', map_add]
      rw [hl] at h
      zify
      rw [h]
      push_cast
      ring

/-- **The translation by `x` is straight exactly when every root which is positive on `x` is
positive on its Newton point.** Here `σ` acts on the translations as an automorphism `δ` of `P`,
which need not preserve the base, and the translation by `x` is periodic under `σ`, so that its
Newton point exists. The latter is automatic if `δ` has finite order. -/
theorem isStraight_cocharacterTranslation_iff
    (hσ : ∀ y, σ (P.cocharacterTranslation (.ofAdd y)) =
      P.cocharacterTranslation (.ofAdd (δ.coweightEquiv.symm y)))
    (hx : P.cocharacterTranslation (.ofAdd x) ∈ periodicPts σ) :
    σ.IsStraight b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) ↔
      ∀ j, 0 < P.root' j x → 0 < (P.baseChange ℚ).root' j
        (P.extendedAffineWeylGroup.subtype.newtonPoint σ
          (P.cocharacterTranslation (.ofAdd x))) := by
  have hroot (i : ℕ) (j : ι) : P.root' j ((δ.coweightEquiv.symm.toLinearMap ^ i) x) =
      P.root' (δ.indexEquiv.symm^[i] j) x := by
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearEquiv.coe_toLinearMap,
        Equiv.root'_coweightEquiv_symm_apply, ih, iterate_succ_apply]
  -- The twisted norms are translations, and the shift of a translation along a root is its value.
  have hshift (m : ℕ) (j : ι) :
      b.alcoveShift (σ.twistedNorm m (P.cocharacterTranslation (.ofAdd x))) j =
        ∑ i ∈ Finset.range m,
          b.alcoveShift (P.cocharacterTranslation (.ofAdd x)) (δ.indexEquiv.symm^[i] j) := by
    rw [twistedNorm_cocharacterTranslation (T := δ.coweightEquiv.symm.toLinearMap) hσ]
    simp only [alcoveShift_cocharacterTranslation, toAdd_ofAdd, map_sum, hroot]
  rw [isStraight_iff_forall_alcoveShift_nonneg_of_forall_eq_sum hshift hx]
  -- Apply each condition to `-αⱼ`.
  refine ⟨fun h j hj ↦ not_le.mp fun h0 ↦ hj.not_ge ?_,
    fun h j hj ↦ not_lt.mp fun h0 ↦ hj.not_gt ?_⟩ <;>
  simpa using h (P.reflectionPerm j j) (by simpa using h0)

/-- **Centrality in the Newton Levi.** If the translation by `x` is straight, every root which
vanishes on its Newton point vanishes on `x`. Here `σ` acts on the translations as an automorphism
`δ` of `P`, which need not preserve the base, and the translation by `x` is periodic under `σ`, so
that its Newton point exists. The latter is automatic if `δ` has finite order. -/
theorem root'_eq_zero_of_isStraight_of_root'_newtonPoint_eq_zero
    (hσ : ∀ y, σ (P.cocharacterTranslation (.ofAdd y)) =
      P.cocharacterTranslation (.ofAdd (δ.coweightEquiv.symm y)))
    (hx : P.cocharacterTranslation (.ofAdd x) ∈ periodicPts σ)
    (hs : σ.IsStraight b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)))
    (hj : (P.baseChange ℚ).root' j (P.extendedAffineWeylGroup.subtype.newtonPoint σ
      (P.cocharacterTranslation (.ofAdd x))) = 0) :
    P.root' j x = 0 := by
  have h := (isStraight_cocharacterTranslation_iff hσ hx).mp hs
  refine le_antisymm (not_lt.mp fun h0 ↦ (h j h0).ne' hj) (not_lt.mp fun h0 ↦ ?_)
  exact (h (P.reflectionPerm j j) (by simpa using h0)).ne' (by simpa using hj)

/-! ### The length and the Newton point -/

variable [P.flip.IsReduced]

/-- **The length of a translation through the rational Hodge invariant**: `ℓ(tₓ) = ⟨2ρ, x^◇⟩`, for
the sum `2ρ` of the positive roots and an action preserving the base. -/
theorem iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_hodgeDiamond
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
    {μ : Γ →* P.Aut} [Representation.IsSmooth (P.dualGaloisRepresentation μ)]
    (hμ : ∀ γ, μ γ ∈ b.basedAut) (x : N) :
    (b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) : ℚ) =
      (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
        (b.hodgeDiamond μ x) := by
  rw [b.toLinearMap_twoWeylVector_hodgeDiamond hμ,
    ← b.iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_dominantRepresentative,
    Int.cast_natCast]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- If the `n`-th twisted norm of `w` is a translation, its length is `n ⟨2ρ, ν⁺⟩`, for the dominant
Newton point `ν⁺` of `w` and the sum `2ρ` of the positive roots. -/
theorem iwahoriWeylLength_twistedNorm_of_isNormTranslation (b : P.Base)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    (b.iwahoriWeylLength (σ.twistedNorm n w) : ℚ) =
      n * (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
        (b.dominantNewtonPoint σ w) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have hl := b.iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_dominantRepresentative x
  rw [twistedNorm_eq_cocharacterTranslation h, ← Int.cast_natCast, hl,
    b.dominantNewtonPoint_eq_tmul h]
  simp [twoWeylVector_baseChange, hn]

omit [P.IsReduced] [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] in
/-- The number `⟨2ρ, ν⁺⟩` is nonnegative, for the dominant Newton point `ν⁺` of `w` and the sum `2ρ`
of the positive roots. -/
theorem toLinearMap_twoWeylVector_dominantNewtonPoint_nonneg (b : P.Base) :
    0 ≤ (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
      (b.dominantNewtonPoint σ w) := by
  refine toLinearMap_twoWeylVector_nonneg _ _ ((mem_dominantChamber_flip_iff _ _ _).2 fun i hi ↦ ?_)
  rw [← flip_baseChange_coroot']
  exact (mem_dominantChamber _ _ _).1 (b.dominantNewtonPoint_mem_dominantChamber σ w) i
    (by simpa using hi)

/-- **The length of `w` is at least `⟨2ρ, ν⁺⟩`**, for the dominant Newton point `ν⁺` of `w` and the
sum `2ρ` of the positive roots. -/
theorem toLinearMap_twoWeylVector_dominantNewtonPoint_le (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) :
    (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
      (b.dominantNewtonPoint σ w) ≤ b.iwahoriWeylLength w := by
  by_cases hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x; swap
  · simp [b.dominantNewtonPoint_of_not_exists hw]
  obtain ⟨n, x, h⟩ := hw
  have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.ne_zero)
  have hle := MonoidHom.length_twistedNorm_le b.iwahoriWeylLength_one b.iwahoriWeylLength_mul_le
    (fun f ↦ (hσ f ▸ b.iwahoriWeylLength_conjExtendedAffineWeylGroup hδ f).le) w n
  rw [← mul_le_mul_iff_right₀ hn, ← b.iwahoriWeylLength_twistedNorm_of_isNormTranslation h]
  exact_mod_cast hle

/-- **The length criterion**: an element `w` is straight exactly when its length is `⟨2ρ, ν⁺⟩`, for
the dominant Newton point `ν⁺` of `w` and the sum `2ρ` of the positive roots. -/
theorem isStraight_iff_iwahoriWeylLength_eq (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (hw : w ∈ periodicPts σ) :
    σ.IsStraight b.iwahoriWeylLength w ↔ (b.iwahoriWeylLength w : ℚ) =
      (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
        (b.dominantNewtonPoint σ w) := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨n, x, h⟩ := exists_isNormTranslation hw
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have hl := b.iwahoriWeylLength_twistedNorm_of_isNormTranslation h
  refine ⟨fun hs ↦ mul_left_cancel₀ hn ?_, fun heq ↦ ?_⟩
  · rw [← hl, MonoidHom.isStraight_iff.mp hs n, Nat.cast_mul]
  · refine isStraight_of_iwahoriWeylLength_twistedNorm_eq hδ hσ h ?_
    rw [← heq] at hl
    exact_mod_cast hl

end RootPairing.Base
