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

* `TauCeti.OpenInterval.tanPartialDiffeomorph`: `x ↦ tan (π / 2 * x)` from `Ioo (-1) 1` onto `ℝ`;
* `TauCeti.OpenInterval.addExpPartialDiffeomorph`: `y ↦ a + exp y` from `ℝ` onto `Ioi a`;
* `TauCeti.OpenInterval.subExpNegPartialDiffeomorph`: `y ↦ b - exp (-y)` from `ℝ` onto `Iio b`;
* `TauCeti.OpenInterval.affinePartialDiffeomorph`: the increasing affine map from `Ioo (-1) 1`
  onto `Ioo a b`.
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

private theorem mul_mem_Ioo_pi_div_two {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    Real.pi / 2 * x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  image_mul_Ioo_neg_one_one ▸ mem_image_of_mem _ hx

/-- Mathlib's `Real.tanPartialHomeomorph` has no projection lemma for its source. -/
private theorem tanPartialHomeomorph_source :
    Real.tanPartialHomeomorph.source = Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  rfl

/-- Mathlib's `Real.tanPartialHomeomorph` has no projection lemma for its target. -/
private theorem tanPartialHomeomorph_target : Real.tanPartialHomeomorph.target = univ :=
  rfl

/-- `x ↦ tan (π / 2 * x)` as a partial diffeomorphism from `Ioo (-1) 1` onto `ℝ`. -/
def tanPartialDiffeomorph (n : WithTop ℕ∞) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (((Homeomorph.mulLeft₀ (Real.pi / 2) (by positivity)).toOpenPartialHomeomorphOfImageEq
      (Ioo (-1) 1) isOpen_Ioo (Ioo (-(Real.pi / 2)) (Real.pi / 2))
        (by rw [Homeomorph.coe_mulLeft₀]; exact image_mul_Ioo_neg_one_one)).trans'
        Real.tanPartialHomeomorph
          (by rw [Homeomorph.toOpenPartialHomeomorphOfImageEq_target, tanPartialHomeomorph_source]))
    (by
      refine ContDiffOn.congr (f := fun x ↦ Real.tan (Real.pi / 2 * x)) (fun x hx ↦ ?_)
        fun x _ ↦ by simp
      simp only [OpenPartialHomeomorph.trans'_source,
        Homeomorph.toOpenPartialHomeomorphOfImageEq_source] at hx
      exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (mul_mem_Ioo_pi_div_two hx)).ne').comp
        x (contDiffAt_const.mul contDiffAt_id) |>.contDiffWithinAt)
    (((contDiff_const (c := 2 / Real.pi)).mul Real.contDiff_arctan).contDiffOn.congr
      fun y _ ↦ by simp)

/-- The source of `tanPartialDiffeomorph` is `Ioo (-1) 1`. -/
@[simp] theorem tanPartialDiffeomorph_source :
    (tanPartialDiffeomorph n).source = Ioo (-1) 1 := by
  simp [tanPartialDiffeomorph]

/-- The target of `tanPartialDiffeomorph` is `ℝ`. -/
@[simp] theorem tanPartialDiffeomorph_target : (tanPartialDiffeomorph n).target = univ := by
  simp [tanPartialDiffeomorph, tanPartialHomeomorph_target]

/-- `tanPartialDiffeomorph n x = tan (π / 2 * x)`. -/
@[simp] theorem tanPartialDiffeomorph_apply (x : ℝ) :
    tanPartialDiffeomorph n x = Real.tan (Real.pi / 2 * x) := by
  simp [tanPartialDiffeomorph]

/-- The inverse of `tanPartialDiffeomorph` is `y ↦ 2 / π * arctan y`. -/
@[simp] theorem tanPartialDiffeomorph_toPartialEquiv_symm_apply (y : ℝ) :
    (tanPartialDiffeomorph n).toPartialEquiv.symm y = 2 / Real.pi * Real.arctan y := by
  simp [tanPartialDiffeomorph]

/-- The inverse of `tanPartialDiffeomorph` is `y ↦ 2 / π * arctan y`. Not `@[simp]`: `simp` already
rewrites `Φ.symm` to `Φ.toPartialEquiv.symm` by `PartialDiffeomorph.symm_toPartialEquiv`, then
applies `tanPartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem tanPartialDiffeomorph_symm_apply (y : ℝ) :
    (tanPartialDiffeomorph n).symm y = 2 / Real.pi * Real.arctan y := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm, tanPartialDiffeomorph_toPartialEquiv_symm_apply]

/-- `tanPartialDiffeomorph` is increasing on its source. -/
theorem strictMonoOn_tanPartialDiffeomorph :
    StrictMonoOn (tanPartialDiffeomorph n) (Ioo (-1) 1) := by
  intro x hx y hy hxy
  simp only [tanPartialDiffeomorph_apply]
  exact Real.strictMonoOn_tan (mul_mem_Ioo_pi_div_two hx) (mul_mem_Ioo_pi_div_two hy)
    (mul_lt_mul_of_pos_left hxy (by positivity))

/-! ### `ℝ` onto half-lines -/

/-- `y ↦ a + exp y` as a partial diffeomorphism from `ℝ` onto `Ioi a`. -/
def addExpPartialDiffeomorph (n : WithTop ℕ∞) (a : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (Real.expPartialHomeomorph.trans' ((Homeomorph.addLeft a).toOpenPartialHomeomorphOfImageEq
      (Ioi 0) isOpen_Ioi (Ioi a) (by simp)) (by simp))
    (((contDiff_const (c := a)).add Real.contDiff_exp).contDiffOn.congr fun y _ ↦ by simp)
    (by
      refine ContDiffOn.congr (f := fun x ↦ Real.log (x - a)) ?_ fun x _ ↦ by
        simp [Homeomorph.addLeft_symm, neg_add_eq_sub]
      simp only [OpenPartialHomeomorph.trans'_target,
        Homeomorph.toOpenPartialHomeomorphOfImageEq_target]
      exact Real.contDiffOn_log.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun x hx ↦ (sub_pos.2 hx).ne')

/-- The source of `addExpPartialDiffeomorph` is `ℝ`. -/
@[simp] theorem addExpPartialDiffeomorph_source (a : ℝ) :
    (addExpPartialDiffeomorph n a).source = univ := by
  simp [addExpPartialDiffeomorph]

/-- The target of `addExpPartialDiffeomorph n a` is `Ioi a`. -/
@[simp] theorem addExpPartialDiffeomorph_target (a : ℝ) :
    (addExpPartialDiffeomorph n a).target = Ioi a := by
  simp [addExpPartialDiffeomorph]

/-- `addExpPartialDiffeomorph n a y = a + exp y`. -/
@[simp] theorem addExpPartialDiffeomorph_apply (a y : ℝ) :
    addExpPartialDiffeomorph n a y = a + Real.exp y := by
  simp [addExpPartialDiffeomorph]

/-- The inverse of `addExpPartialDiffeomorph n a` is `x ↦ log (x - a)`. -/
@[simp] theorem addExpPartialDiffeomorph_toPartialEquiv_symm_apply (a x : ℝ) :
    (addExpPartialDiffeomorph n a).toPartialEquiv.symm x = Real.log (x - a) := by
  simp [addExpPartialDiffeomorph, Homeomorph.addLeft_symm, neg_add_eq_sub]

/-- The inverse of `addExpPartialDiffeomorph n a` is `x ↦ log (x - a)`. Not `@[simp]`: `simp`
already rewrites `Φ.symm` to `Φ.toPartialEquiv.symm` by `PartialDiffeomorph.symm_toPartialEquiv`,
then applies `addExpPartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem addExpPartialDiffeomorph_symm_apply (a x : ℝ) :
    (addExpPartialDiffeomorph n a).symm x = Real.log (x - a) := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
    addExpPartialDiffeomorph_toPartialEquiv_symm_apply]

/-- `addExpPartialDiffeomorph` is increasing. -/
theorem strictMono_addExpPartialDiffeomorph (a : ℝ) :
    StrictMono (addExpPartialDiffeomorph n a) := by
  intro x y h
  simpa only [addExpPartialDiffeomorph_apply] using add_lt_add_right (Real.exp_lt_exp.2 h) a

/-- `y ↦ b - exp (-y)` as a partial diffeomorphism from `ℝ` onto `Iio b`. -/
def subExpNegPartialDiffeomorph (n : WithTop ℕ∞) (b : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (((Homeomorph.neg ℝ).toOpenPartialHomeomorph.trans' Real.expPartialHomeomorph (by simp)).trans'
      ((IsometryEquiv.subLeft b).toHomeomorph.toOpenPartialHomeomorphOfImageEq
        (Ioi 0) isOpen_Ioi (Iio b) (by simp)) (by simp))
    (((contDiff_const (c := b)).sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn.congr
      fun y _ ↦ by simp)
    (by
      refine ContDiffOn.congr (f := fun x ↦ -Real.log (b - x)) ?_ fun x _ ↦ by
        simp [neg_add_eq_sub]
      simp only [OpenPartialHomeomorph.trans'_target,
        Homeomorph.toOpenPartialHomeomorphOfImageEq_target]
      exact (Real.contDiffOn_log.comp (contDiff_const.sub contDiff_id).contDiffOn
        fun x hx ↦ (sub_pos.2 hx).ne').neg)

/-- The source of `subExpNegPartialDiffeomorph` is `ℝ`. -/
@[simp] theorem subExpNegPartialDiffeomorph_source (b : ℝ) :
    (subExpNegPartialDiffeomorph n b).source = univ := by
  simp [subExpNegPartialDiffeomorph]

/-- The target of `subExpNegPartialDiffeomorph n b` is `Iio b`. -/
@[simp] theorem subExpNegPartialDiffeomorph_target (b : ℝ) :
    (subExpNegPartialDiffeomorph n b).target = Iio b := by
  simp [subExpNegPartialDiffeomorph]

/-- `subExpNegPartialDiffeomorph n b y = b - exp (-y)`. -/
@[simp] theorem subExpNegPartialDiffeomorph_apply (b y : ℝ) :
    subExpNegPartialDiffeomorph n b y = b - Real.exp (-y) := by
  simp [subExpNegPartialDiffeomorph]

/-- The inverse of `subExpNegPartialDiffeomorph n b` is `x ↦ -log (b - x)`. -/
@[simp] theorem subExpNegPartialDiffeomorph_toPartialEquiv_symm_apply (b x : ℝ) :
    (subExpNegPartialDiffeomorph n b).toPartialEquiv.symm x = -Real.log (b - x) := by
  simp [subExpNegPartialDiffeomorph, neg_add_eq_sub]

/-- The inverse of `subExpNegPartialDiffeomorph n b` is `x ↦ -log (b - x)`. Not `@[simp]`: `simp`
already rewrites `Φ.symm` to `Φ.toPartialEquiv.symm` by `PartialDiffeomorph.symm_toPartialEquiv`,
then applies `subExpNegPartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem subExpNegPartialDiffeomorph_symm_apply (b x : ℝ) :
    (subExpNegPartialDiffeomorph n b).symm x = -Real.log (b - x) := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
    subExpNegPartialDiffeomorph_toPartialEquiv_symm_apply]

/-- `subExpNegPartialDiffeomorph` is increasing. -/
theorem strictMono_subExpNegPartialDiffeomorph (b : ℝ) :
    StrictMono (subExpNegPartialDiffeomorph n b) := by
  intro x y h
  simpa only [subExpNegPartialDiffeomorph_apply] using
    sub_lt_sub_left (Real.exp_lt_exp.2 (neg_lt_neg h)) b

/-! ### Bounded intervals -/

private theorem image_affine_Ioo_neg_one_one {a b : ℝ} (hab : a < b) :
    ((b - a) / 2 * · + (a + b) / 2) '' Ioo (-1) 1 = Ioo a b := by
  rw [image_affine_Ioo (half_pos (sub_pos.2 hab))]
  congr 1 <;> ring

/-- The increasing affine map from `Ioo (-1) 1` onto `Ioo a b`, as a partial diffeomorphism. -/
def affinePartialDiffeomorph (n : WithTop ℕ∞) {a b : ℝ} (hab : a < b) :
    PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (((Homeomorph.mulLeft₀ ((b - a) / 2) (half_pos (sub_pos.2 hab)).ne').trans
      (Homeomorph.addRight ((a + b) / 2))).toOpenPartialHomeomorphOfImageEq
        (Ioo (-1) 1) isOpen_Ioo (Ioo a b) (by
          convert image_affine_Ioo_neg_one_one hab using 2
          simp))
    ((((contDiff_const (c := (b - a) / 2)).mul contDiff_id).add
      (contDiff_const (c := (a + b) / 2))).contDiffOn.congr fun x _ ↦ by simp)
    (((contDiff_const (c := ((b - a) / 2)⁻¹)).mul
      (contDiff_id.add (contDiff_const (c := -((a + b) / 2))))).contDiffOn.congr
        fun y _ ↦ by simp [Homeomorph.addRight_symm])

/-- The source of `affinePartialDiffeomorph` is `Ioo (-1) 1`. -/
@[simp] theorem affinePartialDiffeomorph_source {a b : ℝ} (hab : a < b) :
    (affinePartialDiffeomorph n hab).source = Ioo (-1) 1 := by
  simp [affinePartialDiffeomorph]

/-- The target of `affinePartialDiffeomorph n hab` is `Ioo a b`. -/
@[simp] theorem affinePartialDiffeomorph_target {a b : ℝ} (hab : a < b) :
    (affinePartialDiffeomorph n hab).target = Ioo a b := by
  simp [affinePartialDiffeomorph]

/-- `affinePartialDiffeomorph n hab x = (b - a) / 2 * x + (a + b) / 2`. -/
@[simp] theorem affinePartialDiffeomorph_apply {a b : ℝ} (hab : a < b) (x : ℝ) :
    affinePartialDiffeomorph n hab x = (b - a) / 2 * x + (a + b) / 2 := by
  simp [affinePartialDiffeomorph]

/-- The inverse of `affinePartialDiffeomorph n hab` is `y ↦ (2 * y - a - b) / (b - a)`. -/
@[simp] theorem affinePartialDiffeomorph_toPartialEquiv_symm_apply {a b : ℝ} (hab : a < b)
    (y : ℝ) :
    (affinePartialDiffeomorph n hab).toPartialEquiv.symm y = (2 * y - a - b) / (b - a) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  simp only [affinePartialDiffeomorph, PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv,
    Homeomorph.toOpenPartialHomeomorphOfImageEq_toPartialHomeomorph,
    Homeomorph.toPartialHomeomorphOfImageEq_toPartialEquiv,
    Equiv.toPartialEquivOfImageEq_symm_apply, Homeomorph.coe_symm_toEquiv,
    Homeomorph.symm_trans_apply, Homeomorph.addRight_symm, Homeomorph.coe_addRight,
    Homeomorph.mulLeft₀_symm_apply, inv_div]
  field_simp
  ring

/-- The inverse of `affinePartialDiffeomorph n hab` is `y ↦ (2 * y - a - b) / (b - a)`. Not
`@[simp]`: `simp` already rewrites `Φ.symm` to `Φ.toPartialEquiv.symm` by
`PartialDiffeomorph.symm_toPartialEquiv`, then applies
`affinePartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem affinePartialDiffeomorph_symm_apply {a b : ℝ} (hab : a < b) (y : ℝ) :
    (affinePartialDiffeomorph n hab).symm y = (2 * y - a - b) / (b - a) := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
    affinePartialDiffeomorph_toPartialEquiv_symm_apply]

/-- `affinePartialDiffeomorph` is increasing. -/
theorem strictMono_affinePartialDiffeomorph {a b : ℝ} (hab : a < b) :
    StrictMono (affinePartialDiffeomorph n hab) := by
  intro x y h
  simpa only [affinePartialDiffeomorph_apply] using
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
      refine ⟨(tanPartialDiffeomorph n).trans (subExpNegPartialDiffeomorph n b), ?_, ?_, ?_⟩
      · simp
      · ext x
        simp
      · rw [PartialDiffeomorph.coe_trans]
        exact (strictMono_subExpNegPartialDiffeomorph b).comp_strictMonoOn
          strictMonoOn_tanPartialDiffeomorph
    | top =>
      refine ⟨tanPartialDiffeomorph n, tanPartialDiffeomorph_source, ?_,
        strictMonoOn_tanPartialDiffeomorph⟩
      ext x
      simp
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_bot)
    | coe b =>
      have hab' : a < b := EReal.coe_lt_coe_iff.1 hab
      refine ⟨affinePartialDiffeomorph n hab', affinePartialDiffeomorph_source hab', ?_,
        (strictMono_affinePartialDiffeomorph hab').strictMonoOn _⟩
      ext x
      simp [EReal.coe_lt_coe_iff]
    | top =>
      refine ⟨(tanPartialDiffeomorph n).trans (addExpPartialDiffeomorph n a), ?_, ?_, ?_⟩
      · simp
      · ext x
        simp [EReal.coe_lt_coe_iff]
      · rw [PartialDiffeomorph.coe_trans]
        exact (strictMono_addExpPartialDiffeomorph a).comp_strictMonoOn
          strictMonoOn_tanPartialDiffeomorph
  | top => exact absurd hab (not_top_lt)

end TauCeti.OpenInterval
