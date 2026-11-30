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

/-!
# Open intervals as smooth reparametrizations of `(-1, 1)`

Every nonempty open interval of `ℝ`, with endpoints `a < b` in `EReal`, is the image of the
bounded interval `Ioo (-1) 1` under an increasing partial diffeomorphism of `ℝ` of every
smoothness class (`TauCeti.OpenInterval.exists_partialDiffeomorph_Ioo`). Curves on an open
parameter interval with infinite endpoints can therefore be reparametrized to curves on a bounded
interval. This is the reparametrization statement of TauCetiRoadmap
`SemiRiemannianFoundations` §3.1.

The partial diffeomorphisms are built from four pieces:

* `TauCeti.OpenInterval.tan`: `x ↦ tan (π / 2 * x)` from `Ioo (-1) 1` onto `ℝ`;
* `TauCeti.OpenInterval.expAdd`: `y ↦ a + exp y` from `ℝ` onto `Ioi a`;
* `TauCeti.OpenInterval.subExpNeg`: `y ↦ b - exp (-y)` from `ℝ` onto `Iio b`;
* `TauCeti.OpenInterval.affine`: the increasing affine map from `Ioo (-1) 1` onto `Ioo a b`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti.OpenInterval

variable {n : WithTop ℕ∞}

/-- A partial equivalence of `ℝ` between open sets, smooth with smooth inverse in the sense of
`ContDiffOn`, as a partial diffeomorphism for the model `𝓘(ℝ)`. -/
def ofContDiffOn (e : PartialEquiv ℝ ℝ) (hs : IsOpen e.source) (ht : IsOpen e.target)
    (hf : ContDiffOn ℝ n e e.source) (hg : ContDiffOn ℝ n e.symm e.target) :
    PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n where
  toPartialEquiv := e
  open_source := hs
  open_target := ht
  contMDiffOn_toFun := hf.contMDiffOn
  contMDiffOn_invFun := hg.contMDiffOn

/-- The partial equivalence underlying `ofContDiffOn`. -/
@[simp] theorem ofContDiffOn_toPartialEquiv (e : PartialEquiv ℝ ℝ) (hs : IsOpen e.source)
    (ht : IsOpen e.target) (hf : ContDiffOn ℝ n e e.source)
    (hg : ContDiffOn ℝ n e.symm e.target) :
    (ofContDiffOn e hs ht hf hg).toPartialEquiv = e :=
  rfl

/-! ### `Ioo (-1) 1` onto `ℝ` -/

private theorem mem_Ioo_of_mem_Ioo_neg_one_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.pi / 2 * x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hπ : 0 < Real.pi / 2 := by positivity
  constructor <;> nlinarith [hx.1, hx.2]

/-- `x ↦ tan (π / 2 * x)` as a partial equivalence from `Ioo (-1) 1` onto `ℝ`. -/
def tanEquiv : PartialEquiv ℝ ℝ where
  toFun x := Real.tan (Real.pi / 2 * x)
  invFun y := 2 / Real.pi * Real.arctan y
  source := Ioo (-1) 1
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    have hπ : 0 < Real.pi := Real.pi_pos
    have h₁ := Real.neg_pi_div_two_lt_arctan y
    have h₂ := Real.arctan_lt_pi_div_two y
    constructor
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hπ]; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hπ]; linarith
  left_inv' x hx := by
    have h := mem_Ioo_of_mem_Ioo_neg_one_one hx
    change 2 / Real.pi * Real.arctan (Real.tan (Real.pi / 2 * x)) = x
    rw [Real.arctan_tan h.1 h.2]
    field_simp
  right_inv' y _ := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm Real.pi 2,
      div_self (by positivity), one_mul, Real.tan_arctan]

/-- `x ↦ tan (π / 2 * x)` as a partial diffeomorphism from `Ioo (-1) 1` onto `ℝ`. -/
def tan (n : WithTop ℕ∞) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  ofContDiffOn tanEquiv isOpen_Ioo isOpen_univ
    (fun x hx ↦ by
      have h := mem_Ioo_of_mem_Ioo_neg_one_one hx
      refine (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo h).ne').comp x
        (contDiffAt_const.mul contDiffAt_id) |>.contDiffWithinAt)
    (contDiff_const.mul Real.contDiff_arctan).contDiffOn

/-- The source of `tan` is `Ioo (-1) 1`. -/
theorem tan_source : (tan n).source = Ioo (-1) 1 := rfl

/-- The target of `tan` is `ℝ`. -/
theorem tan_target : (tan n).target = univ := rfl

/-- `tan n x = tan (π / 2 * x)`. -/
theorem tan_apply (x : ℝ) : tan n x = Real.tan (Real.pi / 2 * x) := rfl

/-- `tan` is increasing on its source. -/
theorem strictMonoOn_tan : StrictMonoOn (tan n) (Ioo (-1) 1) := fun x hx y hy hxy ↦
  Real.strictMonoOn_tan (mem_Ioo_of_mem_Ioo_neg_one_one hx) (mem_Ioo_of_mem_Ioo_neg_one_one hy)
    (mul_lt_mul_of_pos_left hxy (by positivity))

/-! ### `ℝ` onto half-lines -/

/-- `y ↦ a + exp y` as a partial equivalence from `ℝ` onto `Ioi a`. -/
def expAddEquiv (a : ℝ) : PartialEquiv ℝ ℝ where
  toFun y := a + Real.exp y
  invFun x := Real.log (x - a)
  source := univ
  target := Ioi a
  map_source' y _ := by simpa using Real.exp_pos y
  map_target' _ _ := mem_univ _
  left_inv' y _ := by simp
  right_inv' x hx := by
    rw [Real.exp_log (sub_pos.2 hx)]
    ring

/-- `y ↦ a + exp y` as a partial diffeomorphism from `ℝ` onto `Ioi a`. -/
def expAdd (n : WithTop ℕ∞) (a : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  ofContDiffOn (expAddEquiv a) isOpen_univ isOpen_Ioi
    (contDiff_const.add Real.contDiff_exp).contDiffOn
    (Real.contDiffOn_log.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hx ↦
      (sub_pos.2 hx).ne')

/-- The source of `expAdd` is `ℝ`. -/
theorem expAdd_source (a : ℝ) : (expAdd n a).source = univ := rfl

/-- The target of `expAdd n a` is `Ioi a`. -/
theorem expAdd_target (a : ℝ) : (expAdd n a).target = Ioi a := rfl

/-- `expAdd` is increasing. -/
theorem strictMono_expAdd (a : ℝ) : StrictMono (expAdd n a) := fun x y h ↦
  show a + Real.exp x < a + Real.exp y by linarith [Real.exp_lt_exp.2 h]

/-- `y ↦ b - exp (-y)` as a partial equivalence from `ℝ` onto `Iio b`. -/
def subExpNegEquiv (b : ℝ) : PartialEquiv ℝ ℝ where
  toFun y := b - Real.exp (-y)
  invFun x := -Real.log (b - x)
  source := univ
  target := Iio b
  map_source' y _ := by simpa using Real.exp_pos (-y)
  map_target' _ _ := mem_univ _
  left_inv' y _ := by simp
  right_inv' x hx := by
    rw [neg_neg, Real.exp_log (sub_pos.2 hx)]
    ring

/-- `y ↦ b - exp (-y)` as a partial diffeomorphism from `ℝ` onto `Iio b`. -/
def subExpNeg (n : WithTop ℕ∞) (b : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  ofContDiffOn (subExpNegEquiv b) isOpen_univ isOpen_Iio
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
    (Real.contDiffOn_log.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ hx ↦
      (sub_pos.2 hx).ne').neg

/-- The source of `subExpNeg` is `ℝ`. -/
theorem subExpNeg_source (b : ℝ) : (subExpNeg n b).source = univ := rfl

/-- The target of `subExpNeg n b` is `Iio b`. -/
theorem subExpNeg_target (b : ℝ) : (subExpNeg n b).target = Iio b := rfl

/-- `subExpNeg` is increasing. -/
theorem strictMono_subExpNeg (b : ℝ) : StrictMono (subExpNeg n b) := fun _ _ h ↦
  sub_lt_sub_left (Real.exp_lt_exp.2 (neg_lt_neg h)) b

/-! ### Bounded intervals -/

/-- The increasing affine map from `Ioo (-1) 1` onto `Ioo a b`, as a partial equivalence. -/
def affineEquiv {a b : ℝ} (hab : a < b) : PartialEquiv ℝ ℝ where
  toFun x := (a + b) / 2 + (b - a) / 2 * x
  invFun y := (2 * y - a - b) / (b - a)
  source := Ioo (-1) 1
  target := Ioo a b
  map_source' x hx := by
    constructor <;> nlinarith [hx.1, hx.2]
  map_target' y hy := by
    have hba : 0 < b - a := sub_pos.2 hab
    constructor
    · rw [lt_div_iff₀ hba]; linarith [hy.1]
    · rw [div_lt_iff₀ hba]; linarith [hy.2]
  left_inv' x _ := by
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
    ring
  right_inv' y _ := by
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
    ring

/-- The increasing affine map from `Ioo (-1) 1` onto `Ioo a b`, as a partial diffeomorphism. -/
def affine (n : WithTop ℕ∞) {a b : ℝ} (hab : a < b) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  ofContDiffOn (affineEquiv hab) isOpen_Ioo isOpen_Ioo
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    (((contDiff_const.mul contDiff_id).sub contDiff_const).sub contDiff_const |>.div_const _
      |>.contDiffOn)

/-- The source of `affine` is `Ioo (-1) 1`. -/
theorem affine_source {a b : ℝ} (hab : a < b) : (affine n hab).source = Ioo (-1) 1 := rfl

/-- The target of `affine n hab` is `Ioo a b`. -/
theorem affine_target {a b : ℝ} (hab : a < b) : (affine n hab).target = Ioo a b := rfl

/-- `affine` is increasing. -/
theorem strictMono_affine {a b : ℝ} (hab : a < b) : StrictMono (affine n hab) := fun x y h ↦
  show (a + b) / 2 + (b - a) / 2 * x < (a + b) / 2 + (b - a) / 2 * y by
    linarith [mul_lt_mul_of_pos_left h (half_pos (sub_pos.2 hab))]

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
      · simp [PartialDiffeomorph.trans_toPartialEquiv, tan_source, subExpNeg_source]
      · ext x
        simp [PartialDiffeomorph.trans_toPartialEquiv, tan_target, subExpNeg_target]
      · exact (strictMono_subExpNeg (n := n) b).comp_strictMonoOn (strictMonoOn_tan (n := n))
    | top =>
      refine ⟨tan n, tan_source, ?_, strictMonoOn_tan⟩
      ext x
      simp [tan_target]
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_bot)
    | coe b =>
      have hab' : a < b := EReal.coe_lt_coe_iff.1 hab
      refine ⟨affine n hab', affine_source hab', ?_, (strictMono_affine hab').strictMonoOn _⟩
      ext x
      simp [affine_target, EReal.coe_lt_coe_iff]
    | top =>
      refine ⟨(tan n).trans (expAdd n a), ?_, ?_, ?_⟩
      · simp [PartialDiffeomorph.trans_toPartialEquiv, tan_source, expAdd_source]
      · ext x
        simp [PartialDiffeomorph.trans_toPartialEquiv, tan_target, expAdd_target,
          EReal.coe_lt_coe_iff]
      · exact (strictMono_expAdd (n := n) a).comp_strictMonoOn (strictMonoOn_tan (n := n))
  | top => exact absurd hab (not_top_lt)

end TauCeti.OpenInterval
