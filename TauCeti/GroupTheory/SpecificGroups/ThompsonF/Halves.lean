/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generators
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The copies of Thompson's group `F` on the two halves of `[0, 1]`

The shift `TauCeti.ThompsonF.shift` rescales an element of Thompson's group `F` to `[1/2, 1]`.
We determine its range, define the mirror image `TauCeti.ThompsonF.leftShift`, which rescales an
element to `[0, 1/2]`, and put the two together into an embedding `TauCeti.ThompsonF.join` of
`F × F` into `F`, whose range is the stabilizer of `1/2`.

The passage between the two halves is the automorphism `TauCeti.ThompsonF.reflect` of `F`,
conjugation by the reflection `t ↦ 1 - t`.

As an application, the centre of `F` is trivial: a central element fixes `1/2`, and its two halves
are again central, so it moves no point by more than `2⁻ⁿ`, for every `n`.

## Main definitions

* `TauCeti.ThompsonF.reflect`: the automorphism `f ↦ (t ↦ 1 - f (1 - t))` of `F`.
* `TauCeti.ThompsonF.leftShift`: the endomorphism of `F` rescaling an element to `[0, 1/2]`.
* `TauCeti.ThompsonF.join`: the homomorphism `F × F →* F` rescaling the first factor to `[0, 1/2]`
  and the second one to `[1/2, 1]`.

## Main results

* `TauCeti.ThompsonF.mem_range_shift_iff`, `TauCeti.ThompsonF.not_surjective_shift`: the range of
  the shift consists of the elements that are the identity on `[0, 1/2]`; it is not all of `F`.
* `TauCeti.ThompsonF.mem_range_leftShift_iff`: the range of `leftShift` consists of the elements
  that are the identity on `[1/2, 1]`.
* `TauCeti.ThompsonF.join_injective`, `TauCeti.ThompsonF.mem_range_join_iff`: `join` embeds
  `F × F` in `F`, with range the elements fixing `1/2`.
* `TauCeti.ThompsonF.center_eq_bot`: the centre of `F` is trivial.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), Exercise 36.
-/

public section

noncomputable section

open Set

namespace TauCeti

namespace ThompsonF

/-! ### The reflection -/

/-- The map `t ↦ 1 - f (1 - t)` is dyadic piecewise linear: its subdivision points are the
reflections of those of `f`, in the reverse order, with the same slopes. -/
private theorem isDyadicPL_reflect (f : ThompsonF) :
    IsDyadicPL fun t ↦ 1 - (f : ℝ ≃o ℝ) (1 - t) := by
  obtain ⟨n, p, k, hp⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  refine isDyadicPL_iff.2 ⟨n, fun i ↦ 1 - p i.rev, fun i ↦ k i.rev, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hij ↦ sub_lt_sub_left (hp.strictMono (Fin.rev_lt_rev.2 hij)) 1
  · simp [hp.last_eq]
  · simp [hp.head_eq]
  · exact fun i ↦ Real.isDyadic_one.sub (hp.isDyadic _)
  · intro i t ht
    simp only [Fin.rev_castSucc, Fin.rev_succ, mem_Icc] at ht ⊢
    rw [hp.apply_eq i.rev (1 - t) ⟨by linarith, by linarith⟩, sub_sub_cancel,
      hp.apply_eq i.rev _ (right_mem_Icc.2 (hp.strictMono Fin.castSucc_lt_succ).le)]
    ring

/-- The element of `F` underlying `reflect f`. -/
private def reflectFun (f : ThompsonF) : ThompsonF :=
  ofIsDyadicPL _ (isDyadicPL_reflect f) (by simp) (by simp)

private theorem reflectFun_apply (f : ThompsonF) (t : ℝ) :
    (reflectFun f : ℝ ≃o ℝ) t = 1 - (f : ℝ ≃o ℝ) (1 - t) := by
  rw [reflectFun]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact ofIsDyadicPL_apply_of_mem _ _ _ ht
  · rw [ofIsDyadicPL_apply_of_notMem _ _ _ ht, apply_of_notMem f, sub_sub_cancel]
    exact fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The automorphism of Thompson's group `F` given by conjugation by the reflection `t ↦ 1 - t`:
it sends `f` to `t ↦ 1 - f (1 - t)`. -/
def reflect : ThompsonF ≃* ThompsonF where
  toFun := reflectFun
  invFun := reflectFun
  left_inv f := by ext t; simp [reflectFun_apply]
  right_inv f := by ext t; simp [reflectFun_apply]
  map_mul' f g := by ext t; simp [reflectFun_apply]

/-- The value of `reflect f` at `t` is `1 - f (1 - t)`. -/
@[simp]
theorem reflect_apply (f : ThompsonF) (t : ℝ) :
    (reflect f : ℝ ≃o ℝ) t = 1 - (f : ℝ ≃o ℝ) (1 - t) :=
  reflectFun_apply f t

/-- The reflection is an involution. -/
@[simp]
theorem reflect_reflect (f : ThompsonF) : reflect (reflect f) = f := by
  ext t
  simp

/-- The reflection is its own inverse. -/
@[simp]
theorem reflect_symm : reflect.symm = reflect := by
  ext1 f
  rw [MulEquiv.symm_apply_eq, reflect_reflect]

/-! ### The range of the shift -/

/-- The map `t ↦ 2 f ((t + 1) / 2) - 1`, the restriction of `f` to `[1/2, 1]` rescaled to
`[0, 1]`, is dyadic piecewise linear. -/
private theorem isDyadicPL_unshift (f : ThompsonF) :
    IsDyadicPL fun t ↦ 2 * (f : ℝ ≃o ℝ) ((t + 1) / 2) - 1 := by
  obtain ⟨n, p, k, hp⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  -- The points `0` and `2 p i - 1`; those of `[0, 1]` are the subdivision points.
  have hmem {a : ℝ} (ha : a ∈ insert 0 (Finset.univ.image fun i ↦ 2 * p i - 1)) :
      a = 0 ∨ ∃ i, 2 * p i - 1 = a := by simpa using ha
  have hI {a : ℝ} (ha : a ∈ insert 0 (Finset.univ.image fun i ↦ 2 * p i - 1)) :
      0 ≤ (a + 1) / 2 ∧ (a + 1) / 2 ≤ 1 := by
    obtain rfl | ⟨i, rfl⟩ := hmem ha
    · norm_num
    · constructor <;> linarith [(hp.mem_Icc i).1, (hp.mem_Icc i).2]
  refine .of_finset (insert 0 (Finset.univ.image fun i ↦ 2 * p i - 1)) (fun a ha _ ↦ ?_)
    (Finset.mem_insert_self _ _) ?_ fun a ha b hb hab gap ↦ ?_
  · obtain rfl | ⟨i, rfl⟩ := hmem ha
    · exact Real.isDyadic_zero
    · exact ((Real.isDyadic_ofNat 2).mul (hp.isDyadic i)).sub Real.isDyadic_one
  · exact Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨Fin.last n, Finset.mem_univ _, by rw [hp.last_eq]; norm_num⟩)
  · obtain ⟨m, hm⟩ := hp.exists_zpow_affine (hI ha).1 (by linarith : (a + 1) / 2 < (b + 1) / 2)
      (hI hb).2 fun i hi ↦ gap (2 * p i - 1)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        ⟨by linarith [hi.1], by linarith [hi.2]⟩
    refine ⟨m, fun t ht ↦ ?_⟩
    rw [hm _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring

/-- An element of `F` fixing `1/2` agrees on `[1/2, ∞)` with the shift of an element of `F`. -/
private theorem exists_shift_apply_eq {f : ThompsonF} (hf : (f : ℝ ≃o ℝ) (1 / 2) = 1 / 2) :
    ∃ r : ThompsonF, ∀ t, 1 / 2 ≤ t → (shift r : ℝ ≃o ℝ) t = (f : ℝ ≃o ℝ) t := by
  refine ⟨ofIsDyadicPL _ (isDyadicPL_unshift f) (by rw [zero_add, hf]; norm_num) (by norm_num),
    fun t ht ↦ ?_⟩
  rcases le_total t 1 with h1 | h1
  · rw [shift_apply, ofIsDyadicPL_apply_of_mem _ _ _ ⟨by linarith, by linarith⟩]
    ring_nf
  · rw [apply_of_one_le _ h1, apply_of_one_le _ h1]

/-- The range of the shift consists of the elements of `F` that are the identity on `[0, 1/2]`. -/
theorem mem_range_shift_iff {f : ThompsonF} :
    f ∈ shift.range ↔ ∀ t ∈ Icc (0 : ℝ) (1 / 2), (f : ℝ ≃o ℝ) t = t := by
  constructor
  · rintro ⟨g, rfl⟩ t ht
    exact shift_apply_of_le_half g ht.2
  · intro h
    obtain ⟨r, hr⟩ := exists_shift_apply_eq (h (1 / 2) (by norm_num))
    refine ⟨r, ?_⟩
    ext t ht
    rcases le_total t (1 / 2) with h2 | h2
    · rw [shift_apply_of_le_half r h2, h t ⟨ht.1, h2⟩]
    · exact hr t h2

/-- The generator `x 0` is not in the range of the shift. -/
theorem x_zero_notMem_range_shift : x 0 ∉ shift.range := fun h ↦
  (x_apply_lt 0 (t := 1 / 4) (by norm_num)).ne (mem_range_shift_iff.1 h _ (by norm_num))

/-- The shift is not surjective. -/
theorem not_surjective_shift : ¬ Function.Surjective shift := fun h ↦
  x_zero_notMem_range_shift (h (x 0))

/-! ### The left shift -/

/-- The mirror image of the shift: `leftShift f` is the identity on `[1/2, 1]` and the copy of `f`
rescaled to `[0, 1/2]`, that is `t ↦ f (2 t) / 2`. -/
def leftShift : ThompsonF →* ThompsonF :=
  (reflect.toMonoidHom.comp shift).comp reflect.toMonoidHom

/-- Reflecting the left shift of `f` gives the shift of the reflection of `f`. -/
theorem reflect_leftShift (f : ThompsonF) : reflect (leftShift f) = shift (reflect f) := by
  simp [leftShift]

/-- Reflecting the shift of `f` gives the left shift of the reflection of `f`. -/
theorem reflect_shift (f : ThompsonF) : reflect (shift f) = leftShift (reflect f) := by
  simp [leftShift]

/-- The value of `leftShift f` at `t` is `f (2 t) / 2`. -/
@[simp]
theorem leftShift_apply (f : ThompsonF) (t : ℝ) :
    (leftShift f : ℝ ≃o ℝ) t = (f : ℝ ≃o ℝ) (2 * t) / 2 := by
  simp only [leftShift, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    reflect_apply, shift_apply]
  rw [show 1 - (2 * (1 - t) - 1) = 2 * t by ring]
  ring

/-- `leftShift f` is the identity on `[1/2, ∞)`. -/
theorem leftShift_apply_of_half_le (f : ThompsonF) {t : ℝ} (ht : 1 / 2 ≤ t) :
    (leftShift f : ℝ ≃o ℝ) t = t := by
  rw [leftShift_apply, apply_of_one_le f (by linarith)]
  ring

/-- The left shift is injective. -/
theorem leftShift_injective : Function.Injective leftShift :=
  (reflect.injective.comp shift_injective).comp reflect.injective

/-- The range of the left shift consists of the elements of `F` that are the identity on
`[1/2, 1]`. -/
theorem mem_range_leftShift_iff {f : ThompsonF} :
    f ∈ leftShift.range ↔ ∀ t ∈ Icc (1 / 2 : ℝ) 1, (f : ℝ ≃o ℝ) t = t := by
  constructor
  · rintro ⟨g, rfl⟩ t ht
    exact leftShift_apply_of_half_le g ht.1
  · intro h
    obtain ⟨g, hg⟩ := mem_range_shift_iff.2 fun t ht ↦ by
      rw [reflect_apply f, h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
    exact ⟨reflect g, reflect.injective (by rw [reflect_leftShift, reflect_reflect, hg])⟩

/-! ### The embedding of `F × F` -/

/-- The left shift of `f` commutes with the shift of `g`, as their supports are disjoint. -/
theorem commute_leftShift_shift (f g : ThompsonF) : Commute (leftShift f) (shift g) :=
  commute_of_forall_apply_eq_or fun t ↦ (le_total (1 / 2) t).imp
    (leftShift_apply_of_half_le f) (shift_apply_of_le_half g)

/-- The homomorphism `F × F →* F` that rescales the first factor to `[0, 1/2]` and the second one
to `[1/2, 1]`. -/
def join : ThompsonF × ThompsonF →* ThompsonF :=
  leftShift.noncommCoprod shift commute_leftShift_shift

/-- `join p` is the product of the left shift of `p.1` and the shift of `p.2`. -/
theorem join_apply (p : ThompsonF × ThompsonF) : join p = leftShift p.1 * shift p.2 :=
  (rfl)

/-- On `(-∞, 1/2]`, `join p` is the copy of `p.1`. -/
theorem join_apply_of_le_half (p : ThompsonF × ThompsonF) {t : ℝ} (ht : t ≤ 1 / 2) :
    (join p : ℝ ≃o ℝ) t = (p.1 : ℝ ≃o ℝ) (2 * t) / 2 := by
  rw [join_apply, Subgroup.coe_mul, RelIso.mul_apply, shift_apply_of_le_half _ ht,
    leftShift_apply]

/-- On `[1/2, ∞)`, `join p` is the copy of `p.2`. -/
theorem join_apply_of_half_le (p : ThompsonF × ThompsonF) {t : ℝ} (ht : 1 / 2 ≤ t) :
    (join p : ℝ ≃o ℝ) t = ((p.2 : ℝ ≃o ℝ) (2 * t - 1) + 1) / 2 := by
  rw [join_apply, (commute_leftShift_shift _ _).eq, Subgroup.coe_mul, RelIso.mul_apply,
    leftShift_apply_of_half_le _ ht, shift_apply]

/-- `join` embeds `F × F` in `F`. -/
theorem join_injective : Function.Injective join := by
  refine (MonoidHom.noncommCoprod_injective _ _ _).2
    ⟨leftShift_injective, shift_injective, Subgroup.disjoint_def.2 fun {f} hl hr ↦ ?_⟩
  ext t ht
  rcases le_total t (1 / 2) with h | h
  · simpa using mem_range_shift_iff.1 hr t ⟨ht.1, h⟩
  · simpa using mem_range_leftShift_iff.1 hl t ⟨h, ht.2⟩

/-- The range of `join` consists of the elements of `F` that fix `1/2`. -/
theorem mem_range_join_iff {f : ThompsonF} :
    f ∈ join.range ↔ (f : ℝ ≃o ℝ) (1 / 2) = 1 / 2 := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [join_apply_of_le_half p le_rfl]
    norm_num
  · intro hf
    obtain ⟨r, hr⟩ := exists_shift_apply_eq hf
    -- `f * (shift r)⁻¹` is the identity on `[1/2, 1]`.
    obtain ⟨l, hl⟩ : f * (shift r)⁻¹ ∈ leftShift.range := mem_range_leftShift_iff.2 fun t ht ↦ by
      have h2 : (shift r : ℝ ≃o ℝ) (1 / 2) = 1 / 2 := shift_apply_of_le_half r le_rfl
      obtain ⟨s, rfl⟩ := (shift r : ℝ ≃o ℝ).surjective t
      have hs : 1 / 2 ≤ s := (shift r : ℝ ≃o ℝ).le_iff_le.1 (h2.trans_le ht.1)
      rw [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, RelIso.inv_apply_self, hr s hs]
    exact ⟨(l, r), by rw [join_apply, hl, inv_mul_cancel_right]⟩

/-! ### The centre -/

/-- A central element of `F` fixes `1/2`, as it preserves the fixed points of `x 1`. -/
private theorem apply_half_of_mem_center {f : ThompsonF} (hf : f ∈ Subgroup.center ThompsonF) :
    (f : ℝ ≃o ℝ) (1 / 2) = 1 / 2 := by
  have key (g : ThompsonF) (hg : g ∈ Subgroup.center ThompsonF) :
      (g : ℝ ≃o ℝ) (1 / 2) ≤ 1 / 2 := by
    by_contra! h
    have h1 : (g : ℝ ≃o ℝ) (1 / 2) < 1 := by
      simpa using (g : ℝ ≃o ℝ).strictMono (by norm_num : (1 / 2 : ℝ) < 1)
    refine (x_apply_lt 1 ⟨by norm_num; linarith, h1⟩).ne ?_
    have hc := congr(($(Subgroup.mem_center_iff.1 hg (x 1)) : ℝ ≃o ℝ) (1 / 2))
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, RelIso.mul_apply, RelIso.mul_apply,
      x_apply_of_le 1 (t := 1 / 2) (by norm_num)] at hc
  refine le_antisymm (key f hf) ?_
  simpa using (f : ℝ ≃o ℝ).monotone (key f⁻¹ (inv_mem hf))

/-- A central element of `F` moves every point by at most `2⁻ⁿ`, for every `n`. -/
private theorem abs_apply_sub_le_of_mem_center (n : ℕ) {f : ThompsonF}
    (hf : f ∈ Subgroup.center ThompsonF) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(f : ℝ ≃o ℝ) t - t| ≤ (1 / 2) ^ n := by
  induction n generalizing f t with
  | zero =>
    have := (apply_mem_Icc_iff f).2 ht
    rw [pow_zero, abs_le]
    constructor <;> linarith [ht.1, ht.2, this.1, this.2]
  | succ n ih =>
    obtain ⟨p, rfl⟩ := mem_range_join_iff.2 (apply_half_of_mem_center hf)
    have hp : p ∈ Subgroup.center (ThompsonF × ThompsonF) := Subgroup.mem_center_iff.2 fun q ↦
      join_injective (by simpa using Subgroup.mem_center_iff.1 hf (join q))
    rw [Subgroup.center_prod, Subgroup.mem_prod] at hp
    rcases le_total t (1 / 2) with h | h
    · have := ih hp.1 (t := 2 * t) ⟨by linarith [ht.1], by linarith⟩
      rw [join_apply_of_le_half p h, pow_succ]
      rw [abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · have := ih hp.2 (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      rw [join_apply_of_half_le p h, pow_succ]
      rw [abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2]

/-- The centre of Thompson's group `F` is trivial. -/
theorem center_eq_bot : Subgroup.center ThompsonF = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun f hf ↦ ?_
  ext t ht
  by_contra h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (abs_pos.2 (sub_ne_zero.2 h))
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact hn.not_ge (abs_apply_sub_le_of_mem_center n hf ht)

end ThompsonF

end TauCeti
