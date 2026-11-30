/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Open intervals as smooth reparametrizations of `(-1, 1)`

Every nonempty open interval of `ℝ`, with endpoints `a < b` in `EReal`, is the image of the
bounded interval `Ioo (-1) 1` under an increasing partial diffeomorphism of `ℝ` of every
smoothness class (`TauCeti.OpenInterval.exists_partialDiffeomorph_Ioo`). Curves on an open
parameter interval with infinite endpoints can therefore be reparametrized to curves on a bounded
interval.

The partial diffeomorphisms are built from four pieces, each obtained from Mathlib's
`Real.tanPartialHomeomorph` or `Real.expPartialHomeomorph` and affine homeomorphisms of `ℝ` through
`TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph`:

* `TauCeti.OpenInterval.tan`: `x ↦ tan (π / 2 * x)` from `Ioo (-1) 1` onto `ℝ`;
* `TauCeti.OpenInterval.addExp`: `y ↦ a + exp y` from `ℝ` onto `Ioi a`;
* `TauCeti.OpenInterval.subExpNeg`: `y ↦ b - exp (-y)` from `ℝ` onto `Iio b`;
* `TauCeti.OpenInterval.affine`: the increasing affine map from `Ioo (-1) 1` onto `Ioo a b`.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti.OpenInterval

variable {n : WithTop ℕ∞}

/-! ### `Ioo (-1) 1` onto `ℝ` -/

private theorem image_mul_Ioo_neg_one_one :
    (Real.pi / 2 * ·) '' Ioo (-1) 1 = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [image_mul_left_Ioo (by positivity)]
  simp

/-- `x ↦ tan (π / 2 * x)` as a partial diffeomorphism from `Ioo (-1) 1` onto `ℝ`. -/
def tan (n : WithTop ℕ∞) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    -- `by exact` restates the image lemma for the coercion of the homeomorphism, so that the
    -- proof term stored in the definition has the expected type.
    (((Homeomorph.mulLeft₀ (Real.pi / 2) (by positivity)).toOpenPartialHomeomorphOfImageEq
      (Ioo (-1) 1) isOpen_Ioo _ (by exact image_mul_Ioo_neg_one_one)).trans'
        Real.tanPartialHomeomorph rfl)
    (fun x hx ↦ by
      have h : Real.pi / 2 * x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        image_mul_Ioo_neg_one_one ▸ mem_image_of_mem _ hx
      exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo h).ne').comp x
        (contDiffAt_const.mul contDiffAt_id) |>.contDiffWithinAt)
    (contDiff_const.mul Real.contDiff_arctan).contDiffOn

/-- The source of `tan` is `Ioo (-1) 1`. -/
@[simp] theorem tan_source : (tan n).source = Ioo (-1) 1 :=
  congrArg PartialEquiv.source (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The target of `tan` is `ℝ`. -/
@[simp] theorem tan_target : (tan n).target = univ :=
  congrArg PartialEquiv.target (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- `tan n x = tan (π / 2 * x)`. -/
@[simp] theorem tan_apply (x : ℝ) : tan n x = Real.tan (Real.pi / 2 * x) :=
  congrArg (fun e : PartialEquiv ℝ ℝ ↦ e x)
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The inverse of `tan` is `y ↦ 2 / π * arctan y`. -/
@[simp] theorem tan_toPartialEquiv_symm_apply (y : ℝ) :
    (tan n).toPartialEquiv.symm y = 2 / Real.pi * Real.arctan y := by
  -- The inverse of the composite is `arctan` followed by the inverse scaling by `(π / 2)⁻¹`.
  have h : (tan n).toPartialEquiv.symm y = (Real.pi / 2)⁻¹ * Real.arctan y :=
    congrArg (fun e : PartialEquiv ℝ ℝ ↦ e.symm y)
      (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)
  rw [h, inv_div]

/-- `tan` is increasing on its source. -/
theorem strictMonoOn_tan : StrictMonoOn (tan n) (Ioo (-1) 1) := by
  intro x hx y hy hxy
  simp only [tan_apply]
  exact Real.strictMonoOn_tan (image_mul_Ioo_neg_one_one ▸ mem_image_of_mem _ hx)
    (image_mul_Ioo_neg_one_one ▸ mem_image_of_mem _ hy) (mul_lt_mul_of_pos_left hxy (by positivity))

/-! ### `ℝ` onto half-lines -/

/-- `y ↦ a + exp y` as a partial diffeomorphism from `ℝ` onto `Ioi a`. -/
def addExp (n : WithTop ℕ∞) (a : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (Real.expPartialHomeomorph.trans' ((Homeomorph.addLeft a).toOpenPartialHomeomorphOfImageEq
      (Ioi 0) isOpen_Ioi (Ioi a) (by simp)) rfl)
    (contDiff_const.add Real.contDiff_exp).contDiffOn
    (Real.contDiffOn_log.comp (contDiff_const.add contDiff_id).contDiffOn fun x hx ↦ by
      simpa [Homeomorph.addLeft_symm, neg_add_eq_sub] using (sub_pos.2 hx).ne')

/-- The source of `addExp` is `ℝ`. -/
@[simp] theorem addExp_source (a : ℝ) : (addExp n a).source = univ :=
  congrArg PartialEquiv.source (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The target of `addExp n a` is `Ioi a`. -/
@[simp] theorem addExp_target (a : ℝ) : (addExp n a).target = Ioi a :=
  congrArg PartialEquiv.target (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- `addExp n a y = a + exp y`. -/
@[simp] theorem addExp_apply (a y : ℝ) : addExp n a y = a + Real.exp y :=
  congrArg (fun e : PartialEquiv ℝ ℝ ↦ e y)
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The inverse of `addExp n a` is `x ↦ log (x - a)`. -/
@[simp] theorem addExp_toPartialEquiv_symm_apply (a x : ℝ) :
    (addExp n a).toPartialEquiv.symm x = Real.log (x - a) := by
  -- The inverse of the composite is the translation by `-a` followed by `log`.
  have h : (addExp n a).toPartialEquiv.symm x = Real.log (-a + x) :=
    congrArg (fun e : PartialEquiv ℝ ℝ ↦ e.symm x)
      (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)
  rw [h, neg_add_eq_sub]

/-- `addExp` is increasing. -/
theorem strictMono_addExp (a : ℝ) : StrictMono (addExp n a) := by
  intro x y h
  simpa only [addExp_apply] using add_lt_add_right (Real.exp_lt_exp.2 h) a

/-- `y ↦ b - exp (-y)` as a partial diffeomorphism from `ℝ` onto `Iio b`. -/
def subExpNeg (n : WithTop ℕ∞) (b : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (((Homeomorph.neg ℝ).toOpenPartialHomeomorph.trans' Real.expPartialHomeomorph rfl).trans'
      ((IsometryEquiv.subLeft b).toHomeomorph.toOpenPartialHomeomorphOfImageEq
        (Ioi 0) isOpen_Ioi (Iio b) (by simp)) rfl)
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
    (Real.contDiffOn_log.comp (contDiff_neg.add contDiff_const).contDiffOn (s := Iio b)
      fun x hx ↦ by simpa [neg_add_eq_sub] using (sub_pos.2 hx).ne').neg

/-- The source of `subExpNeg` is `ℝ`. -/
@[simp] theorem subExpNeg_source (b : ℝ) : (subExpNeg n b).source = univ :=
  congrArg PartialEquiv.source (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The target of `subExpNeg n b` is `Iio b`. -/
@[simp] theorem subExpNeg_target (b : ℝ) : (subExpNeg n b).target = Iio b :=
  congrArg PartialEquiv.target (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- `subExpNeg n b y = b - exp (-y)`. -/
@[simp] theorem subExpNeg_apply (b y : ℝ) : subExpNeg n b y = b - Real.exp (-y) :=
  congrArg (fun e : PartialEquiv ℝ ℝ ↦ e y)
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The inverse of `subExpNeg n b` is `x ↦ -log (b - x)`. -/
@[simp] theorem subExpNeg_toPartialEquiv_symm_apply (b x : ℝ) :
    (subExpNeg n b).toPartialEquiv.symm x = -Real.log (b - x) := by
  -- The inverse of the composite is `x ↦ -x + b`, then `log`, then negation.
  have h : (subExpNeg n b).toPartialEquiv.symm x = -Real.log (-x + b) :=
    congrArg (fun e : PartialEquiv ℝ ℝ ↦ e.symm x)
      (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)
  rw [h, neg_add_eq_sub]

/-- `subExpNeg` is increasing. -/
theorem strictMono_subExpNeg (b : ℝ) : StrictMono (subExpNeg n b) := by
  intro x y h
  simpa only [subExpNeg_apply] using sub_lt_sub_left (Real.exp_lt_exp.2 (neg_lt_neg h)) b

/-! ### Bounded intervals -/

private theorem image_affine_Ioo_neg_one_one {a b : ℝ} (hab : a < b) :
    ((b - a) / 2 * · + (a + b) / 2) '' Ioo (-1) 1 = Ioo a b := by
  rw [image_affine_Ioo (half_pos (sub_pos.2 hab))]
  congr 1 <;> ring

/-- The increasing affine map from `Ioo (-1) 1` onto `Ioo a b`, as a partial diffeomorphism. -/
def affine (n : WithTop ℕ∞) {a b : ℝ} (hab : a < b) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    -- As for `tan`, `by exact` restates the image lemma for the homeomorphism's coercion.
    (((Homeomorph.mulLeft₀ ((b - a) / 2) (half_pos (sub_pos.2 hab)).ne').trans
      (Homeomorph.addRight ((a + b) / 2))).toOpenPartialHomeomorphOfImageEq
        (Ioo (-1) 1) isOpen_Ioo (Ioo a b) (by exact image_affine_Ioo_neg_one_one hab))
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    ((contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn)

/-- The source of `affine` is `Ioo (-1) 1`. -/
@[simp] theorem affine_source {a b : ℝ} (hab : a < b) : (affine n hab).source = Ioo (-1) 1 :=
  congrArg PartialEquiv.source (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The target of `affine n hab` is `Ioo a b`. -/
@[simp] theorem affine_target {a b : ℝ} (hab : a < b) : (affine n hab).target = Ioo a b :=
  congrArg PartialEquiv.target (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- `affine n hab x = (b - a) / 2 * x + (a + b) / 2`. -/
@[simp] theorem affine_apply {a b : ℝ} (hab : a < b) (x : ℝ) :
    affine n hab x = (b - a) / 2 * x + (a + b) / 2 :=
  congrArg (fun e : PartialEquiv ℝ ℝ ↦ e x)
    (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)

/-- The inverse of `affine n hab` is `y ↦ (2 * y - a - b) / (b - a)`. -/
@[simp] theorem affine_toPartialEquiv_symm_apply {a b : ℝ} (hab : a < b) (y : ℝ) :
    (affine n hab).toPartialEquiv.symm y = (2 * y - a - b) / (b - a) := by
  -- The inverse of the composite undoes the translation, then the scaling.
  have h : (affine n hab).toPartialEquiv.symm y = ((b - a) / 2)⁻¹ * (y + -((a + b) / 2)) :=
    congrArg (fun e : PartialEquiv ℝ ℝ ↦ e.symm y)
      (PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv _ _ _)
  rw [h]
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  field_simp
  ring

/-- `affine` is increasing. -/
theorem strictMono_affine {a b : ℝ} (hab : a < b) : StrictMono (affine n hab) := by
  intro x y h
  simpa only [affine_apply] using
    add_lt_add_left (mul_lt_mul_of_pos_left h (half_pos (sub_pos.2 hab))) ((a + b) / 2)

/-! ### Every nonempty open interval -/

/-- **Open intervals are reparametrizations of `(-1, 1)`.** For `a < b` in `EReal`, there is an
increasing `C^n` partial diffeomorphism of `ℝ` from `Ioo (-1) 1` onto the open interval
`{x | a < x < b}`, for every `n`. -/
theorem exists_partialDiffeomorph_Ioo (n : WithTop ℕ∞) {a b : EReal} (hab : a < b) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n, Φ.source = Ioo (-1) 1 ∧
      Φ.target = {x : ℝ | a < x ∧ (x : EReal) < b} ∧ StrictMonoOn Φ (Ioo (-1) 1) := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe b =>
      refine ⟨(tan n).trans (subExpNeg n b), ?_, ?_, ?_⟩
      · simp
      · ext x
        simp
      · rw [PartialDiffeomorph.coe_trans]
        exact (strictMono_subExpNeg b).comp_strictMonoOn strictMonoOn_tan
    | top =>
      refine ⟨tan n, tan_source, ?_, strictMonoOn_tan⟩
      ext x
      simp
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_bot)
    | coe b =>
      have hab' : a < b := EReal.coe_lt_coe_iff.1 hab
      refine ⟨affine n hab', affine_source hab', ?_, (strictMono_affine hab').strictMonoOn _⟩
      ext x
      simp [EReal.coe_lt_coe_iff]
    | top =>
      refine ⟨(tan n).trans (addExp n a), ?_, ?_, ?_⟩
      · simp
      · ext x
        simp [EReal.coe_lt_coe_iff]
      · rw [PartialDiffeomorph.coe_trans]
        exact (strictMono_addExp a).comp_strictMonoOn strictMonoOn_tan
  | top => exact absurd hab (not_top_lt)

end TauCeti.OpenInterval
