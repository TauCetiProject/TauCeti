/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Stieltjes functions with values in the extended reals

An extended-real Stieltjes function is a function `F : ℝ → EReal` which is monotone and
right-continuous. The motivating example is the right derivative of a divergence function, that is,
of a convex continuous function `φ : [0, ∞) → [0, ∞]` with `φ 1 = 0`. The right derivative is
extended by `⊥` to the left of the effective domain `{φ ≠ ∞}` and by `⊤` to its right. Convexity
without continuity is not enough: if `φ` jumps at the left end point of its domain, then its right
derivative is `⊥` there and need not be right-continuous. For instance, if `φ 0 = 1` and `φ = 0` on
`(0, ∞)`, it is `⊥` at `0` and `0` on `(0, ∞)`. For a divergence function `φ`, consider the measure
attached to the right derivative in `TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Basic`. On the
interior of the effective domain, it is the second derivative of `φ` in the sense of distributions.
The infinite values can add an atom of infinite mass at each end point of the effective domain.

The sum `F + G` is defined as `-(-F - G)`. It is the pointwise sum in `EReal`, except that it is `⊤`
wherever one of the two functions is `⊤`, even if the other one is `⊥` there. The pointwise sum,
for which `⊤ + ⊥ = ⊥`, is not right-continuous in general: if `F x = log x` for `0 < x` and
`F x = ⊥` for `x ≤ 0`, then `F + ⊤` would be `⊥` at `0` and `⊤` on `(0, ∞)`.

## Main definitions

* `TauCeti.ERealStieltjes`: the type of monotone right-continuous functions `ℝ → EReal`, with its
  structure of module over `ℝ≥0`.
* `StieltjesFunction.toERealStieltjes`: a real Stieltjes function, seen as an extended-real one.
* `Monotone.erealStieltjes`: the right limit of a monotone function `ℝ → EReal`.

## Main results

* `TauCeti.ERealStieltjes.add_apply`, `TauCeti.ERealStieltjes.add_apply_eq_add`: the values of a
  sum, with `TauCeti.ERealStieltjes.add_apply_eq_top_iff` and
  `TauCeti.ERealStieltjes.add_apply_eq_bot_iff` for its infinite values.
* `StieltjesFunction.toERealStieltjes_injective`, `StieltjesFunction.toERealStieltjes_zero`,
  `StieltjesFunction.toERealStieltjes_add`, `StieltjesFunction.toERealStieltjes_smul`: the embedding
  of real Stieltjes functions is injective and `ℝ≥0`-linear.
* `TauCeti.ERealStieltjes.exists_toERealStieltjes_eq`: an extended-real Stieltjes function without
  infinite values is a real one.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/ForMathlib/MeasureTheory/Measure/ERealStieltjes.lean` by Rémy Degenne, declarations
`ERealStieltjes`, `ERealStieltjes.add`, the module structure and `Monotone.erealStieltjes`; that
file is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) of Rémy Degenne and
Lorenzo Luccioli, and follows Mathlib's `StieltjesFunction` by Johannes Hölzl, Yury Kudryashov and
Sébastien Gouëzel. The embedding of real Stieltjes functions is not in that file.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ENNReal NNReal

namespace TauCeti

/-- A monotone right-continuous function `ℝ → EReal`. The values `⊥` and `⊤` are allowed. -/
structure ERealStieltjes where
  /-- The underlying function `ℝ → EReal`.

  Do NOT use directly. Use the coercion instead. -/
  toFun : ℝ → EReal
  mono' : Monotone toFun
  right_continuous' : ∀ x, ContinuousWithinAt toFun (Ici x) x

namespace ERealStieltjes

instance : FunLike ERealStieltjes ℝ EReal where
  coe := toFun
  coe_injective F G h := by cases F; cases G; congr

initialize_simps_projections ERealStieltjes (toFun → apply)

variable (F G : ERealStieltjes)

@[ext]
theorem ext {F G : ERealStieltjes} (h : ∀ x, F x = G x) : F = G :=
  DFunLike.ext F G h

@[simp]
theorem coe_mk (f : ℝ → EReal) (h : Monotone f) (h' : ∀ x, ContinuousWithinAt f (Ici x) x) :
    ⇑(mk f h h') = f :=
  (rfl)

@[gcongr]
theorem mono : Monotone F :=
  F.mono'

theorem right_continuous (x : ℝ) : ContinuousWithinAt F (Ici x) x :=
  F.right_continuous' x

/-- Two extended-real Stieltjes functions which agree except at finitely many points are equal. -/
theorem ext_of_eventuallyEq_cofinite {F G : ERealStieltjes} (h : F =ᶠ[cofinite] G) : F = G :=
  ext fun x ↦ tendsto_nhds_unique_of_eventuallyEq
    ((F.right_continuous x).mono Ioi_subset_Ici_self)
    ((G.right_continuous x).mono Ioi_subset_Ici_self)
    (h.filter_mono ((nhdsGT_le_nhdsNE x).trans (nhdsNE_le_cofinite x)))

/-- The right limit of a monotone function `ℝ → EReal`, as an extended-real Stieltjes function.
This is the analogue of Mathlib's `Monotone.stieltjesFunction`. -/
def _root_.Monotone.erealStieltjes {g : ℝ → EReal} (hg : Monotone g) : ERealStieltjes where
  toFun := rightLim g
  mono' := hg.rightLim
  right_continuous' x := continuousWithinAt_rightLim_Ici (hg.tendsto_rightLim x)

@[simp]
theorem _root_.Monotone.erealStieltjes_apply {g : ℝ → EReal} (hg : Monotone g) (x : ℝ) :
    hg.erealStieltjes x = rightLim g x :=
  (rfl)

/-! ### The module structure -/

instance : Zero ERealStieltjes where
  zero := ⟨fun _ ↦ 0, monotone_const, fun _ ↦ continuousWithinAt_const⟩

instance : Inhabited ERealStieltjes := ⟨0⟩

instance : IsZeroApply ERealStieltjes where
  zero_apply _ := (rfl)

/-- The sum of two extended-real Stieltjes functions is `-(-F - G)`: the pointwise sum, except that
it is `⊤` wherever `F` or `G` is `⊤`. -/
instance : Add ERealStieltjes where
  add F G :=
    { toFun := fun x ↦ -(-F x - G x)
      mono' := fun x y hxy ↦ EReal.neg_le_neg_iff.2 <|
        EReal.sub_le_sub (EReal.neg_le_neg_iff.2 (F.mono hxy)) (G.mono hxy)
      right_continuous' := fun x ↦ by
        by_cases h : F x = ⊤ ∨ G x = ⊤
        · -- the sum is constant, equal to `⊤`, on `[x, ∞)`
          refine (continuousWithinAt_const (b := (⊤ : EReal))).congr (fun y hy ↦ ?_) ?_
          · rcases h with h | h
            · simp [top_le_iff.1 (h ▸ F.mono hy)]
            · simp [top_le_iff.1 (h ▸ G.mono hy)]
          · rcases h with h | h <;> simp [h]
        · push Not at h
          simp only [sub_eq_add_neg]
          exact (EReal.Tendsto.add (F.right_continuous x).neg (G.right_continuous x).neg
            (.inr (by simp [h.2])) (.inl (by simp [h.1]))).neg }

/-- The sum is defined as `-(-F - G)`. This is `⊤` where one function is `⊤` and the other is `⊥`,
while the pointwise sum `F x + G x` is `⊥` there. -/
protected theorem add_apply (x : ℝ) : (F + G) x = -(-F x - G x) :=
  (rfl)

variable {F G} in
/-- The sum is the pointwise sum, except where the values of `F` and `G` are opposite
infinities. -/
theorem add_apply_eq_add {x : ℝ} (h1 : F x ≠ ⊤ ∨ G x ≠ ⊥) (h2 : F x ≠ ⊥ ∨ G x ≠ ⊤) :
    (F + G) x = F x + G x := by
  rw [ERealStieltjes.add_apply, EReal.neg_sub (by simpa using h1) (by simpa using h2), neg_neg]

variable {F G} in
/-- The sum is `⊤` exactly where one of the two functions is `⊤`, whatever the other value is. -/
@[simp]
theorem add_apply_eq_top_iff {x : ℝ} : (F + G) x = ⊤ ↔ F x = ⊤ ∨ G x = ⊤ := by
  simp [ERealStieltjes.add_apply, sub_eq_add_neg, EReal.add_eq_bot_iff]

variable {F G} in
/-- The sum is `⊥` exactly where one of the two functions is `⊥` and the other is not `⊤`. -/
theorem add_apply_eq_bot_iff {x : ℝ} :
    (F + G) x = ⊥ ↔ (F x = ⊥ ∧ G x ≠ ⊤) ∨ (F x ≠ ⊤ ∧ G x = ⊥) := by
  simp [ERealStieltjes.add_apply, sub_eq_add_neg, EReal.add_eq_top_iff]

instance : AddCommMonoid ERealStieltjes where
  add_assoc F G H := ext fun x ↦ by simp [ERealStieltjes.add_apply, sub_eq_add_neg, add_assoc]
  zero_add F := ext fun x ↦ by simp [ERealStieltjes.add_apply]
  add_zero F := ext fun x ↦ by simp [ERealStieltjes.add_apply]
  add_comm F G := ext fun x ↦ by simp [ERealStieltjes.add_apply, sub_eq_add_neg, add_comm]
  nsmul := nsmulRec

instance : SMul ℝ≥0 ERealStieltjes where
  smul c F :=
    { toFun := fun x ↦ ((c : ℝ≥0∞) : EReal) * F x
      mono' := fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (F.mono hxy) (EReal.coe_ennreal_nonneg _)
      right_continuous' := fun x ↦ by
        simp only [EReal.coe_nnreal_eq_coe_real]
        exact (EReal.continuous_coe_mul (c : ℝ)).continuousAt.comp_continuousWithinAt
          (F.right_continuous x) }

@[simp]
protected theorem smul_apply (c : ℝ≥0) (x : ℝ) : (c • F) x = ((c : ℝ≥0∞) : EReal) * F x :=
  (rfl)

instance : Module ℝ≥0 ERealStieltjes where
  one_smul F := ext fun x ↦ by simp
  mul_smul c d F := ext fun x ↦ by simp [EReal.coe_ennreal_mul, mul_assoc]
  smul_zero c := ext fun x ↦ by simp
  zero_smul F := ext fun x ↦ by simp
  smul_add c F G := ext fun x ↦ by
    simp only [ERealStieltjes.smul_apply, ERealStieltjes.add_apply, mul_neg]
    rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg _) (by simp), mul_neg]
  add_smul c d F := ext fun x ↦ by
    simp only [ERealStieltjes.smul_apply, ERealStieltjes.add_apply, ENNReal.coe_add,
      EReal.coe_ennreal_add, sub_eq_add_neg, ← mul_neg]
    rw [← EReal.right_distrib_of_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _),
      mul_neg, neg_neg]

/-! ### Real Stieltjes functions -/

/-- A real Stieltjes function, seen as an extended-real Stieltjes function. -/
def _root_.StieltjesFunction.toERealStieltjes (g : StieltjesFunction ℝ) : ERealStieltjes where
  toFun x := (g x : EReal)
  mono' _ _ hxy := EReal.coe_le_coe (g.mono hxy)
  right_continuous' x :=
    continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt (g.right_continuous x)

@[simp]
theorem _root_.StieltjesFunction.toERealStieltjes_apply (g : StieltjesFunction ℝ) (x : ℝ) :
    g.toERealStieltjes x = (g x : EReal) :=
  (rfl)

theorem _root_.StieltjesFunction.toERealStieltjes_injective :
    Injective StieltjesFunction.toERealStieltjes := fun f g h ↦
  DFunLike.ext f g fun x ↦ EReal.coe_injective (by simpa using DFunLike.congr_fun h x)

@[simp]
theorem _root_.StieltjesFunction.toERealStieltjes_inj {f g : StieltjesFunction ℝ} :
    f.toERealStieltjes = g.toERealStieltjes ↔ f = g :=
  StieltjesFunction.toERealStieltjes_injective.eq_iff

@[simp]
theorem _root_.StieltjesFunction.toERealStieltjes_zero :
    (0 : StieltjesFunction ℝ).toERealStieltjes = 0 :=
  ext fun x ↦ by simp

/-- The embedding is additive: at finite values, the sum of extended-real Stieltjes functions is the
pointwise sum. -/
@[simp]
theorem _root_.StieltjesFunction.toERealStieltjes_add (f g : StieltjesFunction ℝ) :
    (f + g).toERealStieltjes = f.toERealStieltjes + g.toERealStieltjes :=
  ext fun x ↦ by rw [add_apply_eq_add (by simp) (by simp)]; simp

@[simp]
theorem _root_.StieltjesFunction.toERealStieltjes_smul (c : ℝ≥0) (g : StieltjesFunction ℝ) :
    (c • g).toERealStieltjes = c • g.toERealStieltjes :=
  ext fun x ↦ by simp [NNReal.smul_def, EReal.coe_nnreal_eq_coe_real]

variable {F} in
/-- An extended-real Stieltjes function without infinite values is a real Stieltjes function. -/
theorem exists_toERealStieltjes_eq (h_bot : ∀ x, F x ≠ ⊥) (h_top : ∀ x, F x ≠ ⊤) :
    ∃ g : StieltjesFunction ℝ, g.toERealStieltjes = F := by
  refine ⟨⟨fun x ↦ (F x).toReal, fun x y hxy ↦ ?_, fun x ↦ ?_⟩, ext fun x ↦ ?_⟩
  · exact EReal.toReal_le_toReal (F.mono hxy) (h_bot x) (h_top y)
  · exact (EReal.tendsto_toReal (h_top x) (h_bot x)).comp (F.right_continuous x)
  · exact EReal.coe_toReal (h_top x) (h_bot x)

end ERealStieltjes

end TauCeti
