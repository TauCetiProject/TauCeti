/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum

/-!
# The resolvent in the continuous functional calculus

For an element `a` satisfying the predicate of a continuous functional calculus and a point `z` of
its resolvent set, the function `w ↦ (z - w)⁻¹` is continuous on the spectrum of `a`, and its
functional calculus is the resolvent `(z - a)⁻¹`. Likewise, for a self-adjoint `a` and a real `k`
with `1 + k a` invertible, `a (1 + k a)⁻¹` is the image of `a` under the fractional linear function
`x ↦ x / (1 + k x)`.

For an element `b` of a nonunital C⋆-algebra `A` and a real scale `δ`, the resolvent cutoff
`TauCeti.CStarAlgebra.resolventCutoff δ b` is `cfcₙ (fun t : ℝ ↦ t / (δ + t)) b`, with sequential
specialization `TauCeti.CStarAlgebra.resolventApprox b n = resolventCutoff ((n : ℝ) + 1)⁻¹ b`.
When `0 ≤ b` and `0 < δ`, it embeds into the unitization `A⁺¹` as
`(b : A⁺¹) * Ring.inverse (algebraMap ℝ A⁺¹ δ + b)`
(`TauCeti.CStarAlgebra.resolventCutoff_eq_mul_inverse`), satisfies
`resolventCutoff δ b = δ⁻¹ • (b - resolventCutoff δ b * b)`
(`TauCeti.CStarAlgebra.resolventCutoff_eq_inv_smul`), and agrees with
`cfcₙ (fun x : ℝ≥0 => 1 - (1 + x)⁻¹) (δ⁻¹ • b)`
(`TauCeti.CStarAlgebra.resolventCutoff_eq_cfcₙ_one_sub`).

## Main results

* `TauCeti.continuousOn_inv_sub_of_mem_resolventSet`: `w ↦ (z - w)⁻¹` is continuous on the
  spectrum of `a` for `z` in the resolvent set of `a`.
* `TauCeti.continuousOn_inv_add_quasispectrum`: `t ↦ (t + c)⁻¹` is continuous on the
  quasispectrum of a nonnegative element `h` for `0 < c`.
* `TauCeti.cfc_inv_sub_eq_resolvent`: `cfc (fun w ↦ (z - w)⁻¹) a = resolvent a z` for `z` in the
  resolvent set of `a`.
* `IsSelfAdjoint.cfc_div_one_add_mul`: `cfc (fun x ↦ x / (1 + k x)) a = a (1 + k a)⁻¹` when
  `1 + k a` is invertible.
* `TauCeti.CStarAlgebra.resolventCutoff` and `TauCeti.CStarAlgebra.resolventApprox`: resolvent
  cutoffs at scale `δ : ℝ` and `((n : ℝ) + 1)⁻¹` (`resolventCutoff_def`, `resolventApprox_def`,
  `resolventApprox_eq_cfcₙ`), together with self-adjointness (`isSelfAdjoint_resolventCutoff`),
  homomorphism transport (`map_resolventCutoff`), positivity (`resolventCutoff_nonneg`),
  contractive and strict-contractive norm bounds (`norm_resolventCutoff_le_one`,
  `norm_resolventCutoff_lt_one`), antitone dependence on `δ` (`antitoneOn_resolventCutoff`) and
  monotonicity in `n` (`monotone_resolventApprox`), algebraic identities
  (`resolventCutoff_eq_inv_smul`, `resolventCutoff_mul_self_add_smul`,
  `resolventCutoff_mul_algebraMap_add`), unitization embedding (`resolventCutoff_eq_mul_inverse`,
  `inr_resolventApprox`, `one_sub_inr_resolventApprox_nonneg_and_norm_le_one`), and norm bound
  `‖resolventCutoff δ b * b - b‖ ≤ δ` (`norm_resolventCutoff_mul_self_sub_le`,
  `norm_resolventApprox_mul_self_sub_le`).

## References

* B. Blackadar, *Operator Algebras*, II.4.2.4, II.5.3.3.
* G. K. Pedersen, *C⋆-Algebras and Their Automorphism Groups*, §3.10.
-/

public section

namespace TauCeti

/-- For `z` in the resolvent set of `a`, the function `w ↦ (z - w)⁻¹` is continuous on the
spectrum of `a`, since `z - w` does not vanish there. -/
theorem continuousOn_inv_sub_of_mem_resolventSet {R A : Type*} [Field R] [TopologicalSpace R]
    [IsTopologicalRing R] [ContinuousInv₀ R] [Ring A] [Algebra R A] {a : A} {z : R}
    (hz : z ∈ resolventSet R a) : ContinuousOn (fun w ↦ (z - w)⁻¹) (spectrum R a) :=
  (continuousOn_const.sub continuousOn_id).inv₀ fun w hw h0 =>
    hw ((sub_eq_zero.mp h0 : z = w) ▸ hz)

/-- For `0 ≤ h` and `0 < c`, the shifted inverse `t ↦ (t + c)⁻¹` is continuous on
`quasispectrum R h`. -/
theorem continuousOn_inv_add_quasispectrum {R A : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousInv₀ R]
    [NonUnitalRing A] [PartialOrder A] [Module R A] [NonnegSpectrumClass R A]
    {h : A} (hh : 0 ≤ h) {c : R} (hc : 0 < c) :
    ContinuousOn (fun t : R => (t + c)⁻¹) (quasispectrum R h) :=
  (continuousOn_id.add continuousOn_const).inv₀ fun t ht =>
    (add_pos_of_nonneg_of_pos (quasispectrum_nonneg_of_nonneg h hh t ht) hc).ne'

variable {R A : Type*} {p : A → Prop} [Field R] [StarRing R] [MetricSpace R]
  [IsTopologicalRing R] [ContinuousStar R] [ContinuousInv₀ R] [TopologicalSpace A] [Ring A]
  [StarRing A] [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- **The resolvent through the functional calculus.** For `z` in the resolvent set of
`a`, the functional calculus of `w ↦ (z - w)⁻¹` at `a` is the resolvent `(z - a)⁻¹`. -/
theorem cfc_inv_sub_eq_resolvent {a : A} {z : R} (hz : z ∈ resolventSet R a)
    (ha : p a := by cfc_tac) : cfc (fun w ↦ (z - w)⁻¹) a = resolvent a z := by
  have hne : ∀ w ∈ spectrum R a, z - w ≠ 0 := fun w hw h0 =>
    hw ((sub_eq_zero.mp h0 : z = w) ▸ hz)
  rw [cfc_inv (fun w ↦ z - w) a hne, cfc_sub (fun _ ↦ z) (fun w ↦ w) a, cfc_const z a,
    cfc_id' R a, resolvent]

end TauCeti

namespace IsSelfAdjoint

variable {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A] [Algebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a : A}

/-- For a self-adjoint `a` with `1 + k a` invertible, `a (1 + k a)⁻¹` is the image of `a` under the
fractional linear function `x ↦ x / (1 + k x)`. -/
theorem cfc_div_one_add_mul (ha : IsSelfAdjoint a) {k : ℝ} (hk : IsUnit (1 + k • a)) :
    cfc (fun x : ℝ ↦ x / (1 + k * x)) a = a * Ring.inverse (1 + k • a) := by
  have hne := spectrum.isUnit_one_add_smul_iff.1 hk
  simp_rw [div_eq_mul_inv]
  rw [cfc_mul (fun x : ℝ ↦ x) (fun x ↦ (1 + k * x)⁻¹) a,
    cfc_inv (fun x : ℝ ↦ 1 + k * x) a hne]
  simp [cfc_id' ℝ a, cfc_const_add 1 (fun x : ℝ ↦ k * x) a, cfc_const_mul_id k a]

end IsSelfAdjoint

section Resolvent

open Unitization
open scoped ComplexOrder NNReal CStarAlgebra

namespace TauCeti.CStarAlgebra

/-- The element `b (δ + b)⁻¹` of a nonunital C⋆-algebra at real scale `δ`, defined for general
`b` via the real nonunital continuous functional calculus as `cfcₙ (fun t : ℝ ↦ t / (δ + t)) b`.
For `δ > 0` and positive `b` it is a positive contraction lying in every complex left ideal that
contains `b`, and it embeds in the unitization `A⁺¹` as
`(b : A⁺¹) * Ring.inverse (algebraMap ℝ A⁺¹ δ + b)` (`resolventCutoff_eq_mul_inverse`). -/
noncomputable def resolventCutoff {A : Type*} [NonUnitalCStarAlgebra A] (δ : ℝ) (b : A) : A :=
  cfcₙ (fun t : ℝ ↦ t / (δ + t)) b

/-- Unfolding formula for `resolventCutoff`. -/
theorem resolventCutoff_def {A : Type*} [NonUnitalCStarAlgebra A] (δ : ℝ) (b : A) :
    resolventCutoff δ b = cfcₙ (fun t : ℝ ↦ t / (δ + t)) b :=
  (rfl)

@[simp, grind =]
theorem resolventCutoff_zero_right {A : Type*} [NonUnitalCStarAlgebra A] (δ : ℝ) :
    resolventCutoff δ (0 : A) = 0 :=
  cfcₙ_apply_zero

@[simp, grind .]
theorem isSelfAdjoint_resolventCutoff {A : Type*} [NonUnitalCStarAlgebra A] (δ : ℝ) (b : A) :
    IsSelfAdjoint (resolventCutoff δ b) :=
  IsSelfAdjoint.cfcₙ

@[simp]
instance instIsStarNormalResolventCutoff {A : Type*} [NonUnitalCStarAlgebra A] (δ : ℝ) (b : A) :
    IsStarNormal (resolventCutoff δ b) :=
  (isSelfAdjoint_resolventCutoff δ b).isStarNormal

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem add_ne_zero_of_mem_quasispectrum {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ quasispectrum ℝ b) : δ + t ≠ 0 :=
  (add_pos_of_pos_of_nonneg hδ (quasispectrum_nonneg_of_nonneg b hb t ht)).ne'

private theorem continuousOn_div_add {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ContinuousOn (fun t : ℝ ↦ t / (δ + t)) (quasispectrum ℝ b) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun _ ht =>
    add_ne_zero_of_mem_quasispectrum hδ hb ht

/-- Nonunital star-algebra homomorphisms commute with `resolventCutoff` on nonnegative
elements for positive scales. -/
@[simp]
theorem map_resolventCutoff {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    f (resolventCutoff δ b) = resolventCutoff δ (f b) :=
  NonUnitalStarAlgHomClass.map_cfcₙ f (fun t : ℝ ↦ t / (δ + t)) b
    (continuousOn_div_add hδ hb) (by simp) (map_continuous f)
    hb.isSelfAdjoint (hb.isSelfAdjoint.map f)

/-- For `0 < δ` and `0 ≤ b`, `resolventCutoff δ b` agrees with
`cfcₙ (fun x : ℝ≥0 => 1 - (1 + x)⁻¹)` at `δ⁻¹ • b`, connecting the resolvent formula to Mathlib's
operator-monotone contraction. -/
theorem resolventCutoff_eq_cfcₙ_one_sub {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    resolventCutoff δ b = cfcₙ (fun x : ℝ≥0 => 1 - (1 + x)⁻¹) (δ⁻¹ • b) := by
  have hδ_inv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hsb : 0 ≤ δ⁻¹ • b := smul_nonneg hδ_inv.le hb
  rw [cfcₙ_nnreal_eq_real _ _ hsb]
  have hcongr1 : cfcₙ (fun x : ℝ => ((1 - (1 + x.toNNReal)⁻¹ : ℝ≥0) : ℝ)) (δ⁻¹ • b) =
      cfcₙ (fun x : ℝ => 1 - (1 + x)⁻¹) (δ⁻¹ • b) := by
    refine cfcₙ_congr fun x hx => ?_
    have hx₀ : 0 ≤ x := quasispectrum_nonneg_of_nonneg _ hsb x hx
    have hle : (1 + x.toNNReal)⁻¹ ≤ (1 : ℝ≥0) := inv_le_one_of_one_le₀ (by simp)
    simp [NNReal.coe_sub hle, Real.coe_toNNReal x hx₀]
  rw [hcongr1, ← cfcₙ_comp_smul δ⁻¹ (fun x : ℝ => 1 - (1 + x)⁻¹) b ?_ (by simp) hb.isSelfAdjoint]
  · refine cfcₙ_congr fun t ht => ?_
    have ht₀ : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb t ht
    have : δ + t ≠ 0 := by positivity
    have : 1 + δ⁻¹ * t ≠ 0 := by positivity
    dsimp only [smul_eq_mul]
    field_simp
    ring
  · refine continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) ?_)
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb t ht
    have hmul : 0 ≤ δ⁻¹ * t := mul_nonneg hδ_inv.le ht₀
    dsimp only [smul_eq_mul]
    linarith

/-- `b (δ + b)⁻¹` is positive for `δ ≥ 0` and positive `b`. -/
theorem resolventCutoff_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {b : A} (hb : 0 ≤ b) :
    0 ≤ resolventCutoff δ b :=
  cfcₙ_nonneg fun t ht ↦ by
    have := quasispectrum_nonneg_of_nonneg b hb t ht
    positivity

/-- `b (δ + b)⁻¹` is a contraction for `δ ≥ 0` and positive `b`. -/
theorem norm_resolventCutoff_le_one {δ : ℝ} (hδ : 0 ≤ δ) {b : A} (hb : 0 ≤ b) :
    ‖resolventCutoff δ b‖ ≤ 1 :=
  norm_cfcₙ_le fun t ht ↦ by
    have := quasispectrum_nonneg_of_nonneg b hb t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- `b (δ + b)⁻¹` is a strict contraction for `δ > 0` and positive `b`. -/
theorem norm_resolventCutoff_lt_one {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ‖resolventCutoff δ b‖ < 1 := by
  rw [resolventCutoff_eq_cfcₙ_one_sub hδ hb]
  exact norm_cfcₙ_one_sub_one_add_inv_lt_one _

/-- For `0 ≤ b`, `fun δ => resolventCutoff δ b` is antitone on `(0, ∞)`. -/
theorem antitoneOn_resolventCutoff {b : A} (hb : 0 ≤ b) :
    AntitoneOn (fun δ => resolventCutoff δ b) (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  dsimp only
  rw [resolventCutoff_eq_cfcₙ_one_sub hδ₂ hb, resolventCutoff_eq_cfcₙ_one_sub hδ₁ hb]
  have h1 : 0 ≤ δ₁⁻¹ • b := smul_nonneg (inv_pos.mpr hδ₁).le hb
  have h2 : 0 ≤ δ₂⁻¹ • b := smul_nonneg (inv_pos.mpr hδ₂).le hb
  have hsmul : δ₂⁻¹ • b ≤ δ₁⁻¹ • b := by
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr (inv_anti₀ hδ₁ hle)) hb
  exact CFC.monotoneOn_one_sub_one_add_inv h2 h1 hsmul

theorem resolventCutoff_le_inv_smul {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    resolventCutoff δ b ≤ δ⁻¹ • b := by
  have hcont := continuousOn_div_add hδ hb
  rw [resolventCutoff, ← cfcₙ_const_mul_id δ⁻¹ b hb.isSelfAdjoint]
  refine cfcₙ_mono (fun t ht => ?_) hcont (by fun_prop) (by simp) (by simp)
  have ht₀ : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb t ht
  have hpos : 0 < δ + t := by positivity
  have hmul : δ⁻¹ * t * (δ + t) = t + δ⁻¹ * t ^ 2 := by field_simp
  rw [div_le_iff₀ hpos, hmul]
  linarith [mul_nonneg (inv_pos.mpr hδ).le (sq_nonneg t)]

/-- The identity `e = δ⁻¹ • (b - e * b)` for `e = b (δ + b)⁻¹`, which writes `e` without the
inverse of `δ + b`. -/
theorem resolventCutoff_eq_inv_smul {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    resolventCutoff δ b = δ⁻¹ • (b - resolventCutoff δ b * b) := by
  have hf := continuousOn_div_add hδ hb
  rw [resolventCutoff_def]
  calc cfcₙ (fun t : ℝ ↦ t / (δ + t)) b
      = cfcₙ (fun t : ℝ ↦ δ⁻¹ * (t - t / (δ + t) * t)) b :=
        cfcₙ_congr fun t ht ↦ by
          have := add_ne_zero_of_mem_quasispectrum hδ hb ht
          field_simp
          ring
    _ = δ⁻¹ • (b - cfcₙ (fun t : ℝ ↦ t / (δ + t)) b * b) := by
        have hfm : ContinuousOn (fun t : ℝ ↦ t / (δ + t) * t) (quasispectrum ℝ b) :=
          hf.mul continuousOn_id
        rw [cfcₙ_const_mul δ⁻¹ (fun t : ℝ ↦ t - t / (δ + t) * t) b
            (continuousOn_id.sub hfm),
          cfcₙ_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ t / (δ + t) * t) b (hg := hfm),
          cfcₙ_mul (fun t : ℝ ↦ t / (δ + t)) (fun t : ℝ ↦ t) b (hf := hf), cfcₙ_id' ℝ b]

/-- Algebraic resolvent identity in `A`: `(b (δ + b)⁻¹) b + δ • (b (δ + b)⁻¹) = b` for
`0 < δ` and `0 ≤ b`. -/
theorem resolventCutoff_mul_self_add_smul {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    resolventCutoff δ b * b + δ • resolventCutoff δ b = b := by
  rw [add_comm]
  exact eq_sub_iff_add_eq.mp <| (eq_inv_smul_iff₀ hδ.ne').mp (resolventCutoff_eq_inv_smul hδ hb)

/-- Resolvent approximation bound: `‖resolventCutoff δ b * b - b‖ ≤ δ`. -/
theorem norm_resolventCutoff_mul_self_sub_le {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ‖resolventCutoff δ b * b - b‖ ≤ δ := by
  have heq : resolventCutoff δ b * b - b = -(δ • resolventCutoff δ b) := by
    rw [eq_sub_iff_add_eq.mpr (resolventCutoff_mul_self_add_smul hδ hb)]
    abel
  rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]
  exact mul_le_of_le_one_right hδ.le (norm_resolventCutoff_lt_one hδ hb).le

/-- `e = b (δ + b)⁻¹` satisfies `e (δ + b) = b` in the unitization `Unitization ℂ A`. -/
theorem resolventCutoff_mul_algebraMap_add {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ((resolventCutoff δ b : A) : A⁺¹) * (algebraMap ℝ A⁺¹ δ + b) = b := by
  have h : δ • resolventCutoff δ b + resolventCutoff δ b * b = b :=
    eq_sub_iff_add_eq.mp <| (eq_inv_smul_iff₀ hδ.ne').mp (resolventCutoff_eq_inv_smul hδ hb)
  rw [mul_add, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_one_mul]
  exact_mod_cast congrArg ((↑) : A → A⁺¹) h

/-- `resolventCutoff δ b` is `b (δ + b)⁻¹`, with the inverse taken in the unitization
`Unitization ℂ A`, for `δ > 0` and positive `b`. -/
theorem resolventCutoff_eq_mul_inverse {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ((resolventCutoff δ b : A) : A⁺¹) = b * Ring.inverse (algebraMap ℝ A⁺¹ δ + b) := by
  rw [← mul_one ((resolventCutoff δ b : A) : A⁺¹),
    ← Ring.mul_inverse_cancel _ (Unitization.isUnit_algebraMap_add_of_nonneg hδ hb), ← mul_assoc,
    resolventCutoff_mul_algebraMap_add hδ hb]

/-- The resolvent sequence `resolventCutoff ((n : ℝ) + 1)⁻¹ h` attached to an element `h` of a
nonunital C⋆-algebra, defined for general `h` as
`cfcₙ (fun t : ℝ ↦ t / (((n : ℝ) + 1)⁻¹ + t)) h`. When `0 ≤ h`, it embeds in `A⁺¹` as
`(h : A⁺¹) * Ring.inverse ((h : A⁺¹) + ((n : ℝ) + 1)⁻¹ • 1)` (`inr_resolventApprox`), and when `h`
is strictly positive it is a monotone sequential increasing approximate unit of `A`. -/
noncomputable def resolventApprox {A : Type*} [NonUnitalCStarAlgebra A] (h : A) (n : ℕ) : A :=
  resolventCutoff ((n : ℝ) + 1)⁻¹ h

/-- Unfolding formula for `resolventApprox` in terms of `resolventCutoff`. -/
theorem resolventApprox_def {A : Type*} [NonUnitalCStarAlgebra A] (h : A) (n : ℕ) :
    resolventApprox h n = resolventCutoff ((n : ℝ) + 1)⁻¹ h :=
  (rfl)

/-- Nonunital continuous functional calculus formula for `resolventApprox`. -/
theorem resolventApprox_eq_cfcₙ {A : Type*} [NonUnitalCStarAlgebra A] (h : A) (n : ℕ) :
    resolventApprox h n = cfcₙ (fun t : ℝ ↦ t / (((n : ℝ) + 1)⁻¹ + t)) h :=
  (rfl)

@[simp, grind =]
theorem resolventApprox_zero {A : Type*} [NonUnitalCStarAlgebra A] (n : ℕ) :
    resolventApprox (0 : A) n = 0 :=
  resolventCutoff_zero_right _

@[simp, grind .]
theorem isSelfAdjoint_resolventApprox {A : Type*} [NonUnitalCStarAlgebra A] (h : A) (n : ℕ) :
    IsSelfAdjoint (resolventApprox h n) :=
  isSelfAdjoint_resolventCutoff _ h

@[simp]
instance instIsStarNormalResolventApprox {A : Type*} [NonUnitalCStarAlgebra A] (h : A) (n : ℕ) :
    IsStarNormal (resolventApprox h n) :=
  instIsStarNormalResolventCutoff _ h

/-- Nonunital star-algebra homomorphisms commute with `resolventApprox` on nonnegative elements. -/
@[simp]
theorem map_resolventApprox {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) {h : A} (hh : 0 ≤ h) (n : ℕ) :
    f (resolventApprox h n) = resolventApprox (f h) n :=
  map_resolventCutoff f (by positivity) hh

/-- For `0 ≤ h`, `resolventApprox h n` agrees with `cfcₙ (fun x : ℝ≥0 => 1 - (1 + x)⁻¹)` at
`((n : ℝ) + 1) • h`, connecting the resolvent formula to Mathlib's operator-monotone contraction. -/
theorem resolventApprox_eq_cfcₙ_one_sub {h : A} (hh : 0 ≤ h) (n : ℕ) :
    resolventApprox h n = cfcₙ (fun x : ℝ≥0 => 1 - (1 + x)⁻¹) (((n : ℝ) + 1) • h) := by
  rw [resolventApprox_def]
  simpa using resolventCutoff_eq_cfcₙ_one_sub (δ := ((n : ℝ) + 1)⁻¹) (by positivity) hh

theorem resolventApprox_nonneg {h : A} (hh : 0 ≤ h) (n : ℕ) : 0 ≤ resolventApprox h n :=
  resolventCutoff_nonneg (by positivity) hh

theorem norm_resolventApprox_lt_one {h : A} (hh : 0 ≤ h) (n : ℕ) :
    ‖resolventApprox h n‖ < 1 :=
  norm_resolventCutoff_lt_one (by positivity) hh

/-- For `0 ≤ h`, `resolventApprox h` is monotone in `n`. -/
theorem monotone_resolventApprox {h : A} (hh : 0 ≤ h) : Monotone (resolventApprox h) :=
  fun _ _ hmn => antitoneOn_resolventCutoff hh (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (inv_anti₀ (by positivity) (by gcongr))

theorem resolventApprox_le_smul {h : A} (hh : 0 ≤ h) (n : ℕ) :
    resolventApprox h n ≤ ((n : ℝ) + 1) • h := by
  rw [resolventApprox_def]
  simpa using resolventCutoff_le_inv_smul (δ := ((n : ℝ) + 1)⁻¹) (by positivity) hh

/-- Algebraic resolvent identity in `A`: `(h (h + c)⁻¹) h + c • (h (h + c)⁻¹) = h` for
`c = ((n : ℝ) + 1)⁻¹`. -/
theorem resolventApprox_mul_self_add_smul {h : A} (hh : 0 ≤ h) (n : ℕ) :
    resolventApprox h n * h + ((n : ℝ) + 1)⁻¹ • resolventApprox h n = h :=
  resolventCutoff_mul_self_add_smul (by positivity) hh

/-- Resolvent approximation bound: `‖resolventApprox h n * h - h‖ ≤ ((n : ℝ) + 1)⁻¹`. -/
theorem norm_resolventApprox_mul_self_sub_le {h : A} (hh : 0 ≤ h) (n : ℕ) :
    ‖resolventApprox h n * h - h‖ ≤ ((n : ℝ) + 1)⁻¹ :=
  norm_resolventCutoff_mul_self_sub_le (by positivity) hh

/-- In the unitization `A⁺¹`, `resolventApprox h n` embeds as
`(h : A⁺¹) * Ring.inverse ((h : A⁺¹) + ((n : ℝ) + 1)⁻¹ • 1)` for `0 ≤ h`. -/
theorem inr_resolventApprox {h : A} (hh : 0 ≤ h) (n : ℕ) :
    ((resolventApprox h n : A) : A⁺¹) =
      (h : A⁺¹) * Ring.inverse ((h : A⁺¹) + ((n : ℝ) + 1)⁻¹ • (1 : A⁺¹)) := by
  rw [resolventApprox_def, resolventCutoff_eq_mul_inverse (by positivity) hh,
    Algebra.algebraMap_eq_smul_one, add_comm]

/-- For `0 ≤ h`, `1 - ((resolventApprox h n : A) : A⁺¹)` is a positive contraction in `A⁺¹`. -/
theorem one_sub_inr_resolventApprox_nonneg_and_norm_le_one {h : A} (hh : 0 ≤ h) (n : ℕ) :
    0 ≤ 1 - ((resolventApprox h n : A) : A⁺¹) ∧
      ‖1 - ((resolventApprox h n : A) : A⁺¹)‖ ≤ 1 :=
  _root_.CStarAlgebra.mem_Icc_iff_norm_le_one.mp <|
    Set.sub_mem_Icc_zero_iff_right.mpr
      (_root_.CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr
        ⟨resolventApprox_nonneg hh n, (norm_resolventApprox_lt_one hh n).le⟩)

end TauCeti.CStarAlgebra

end Resolvent
