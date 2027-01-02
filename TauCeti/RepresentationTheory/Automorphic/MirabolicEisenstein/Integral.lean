/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Continuation
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.MeasureTheory.Integral.ModerateGrowth
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant
import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Growth
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Integrals against mirabolic Eisenstein series: continuation and poles

Let `K` be a number field with adeles `𝔸`, `ι` a finite type with `n` elements, `Φ ∈ S(𝔸^ι)` and `η`
a Hecke character. Let `μ` be a measure on `GL_ι(𝔸)` and `F` a function on `GL_ι(𝔸)` which decays
rapidly with respect to `μ`: for every `N`, the function `H ^ N F` is integrable, where `H(g)` is
the height of `g` and `g⁻¹`. This file studies the integral

`I(s) = ∫ F(g) E(g, s) dμ(g)`

of `F` against the continued mirabolic Eisenstein series (`mirabolicEisensteinIntegral`). The global
Rankin–Selberg integral of cusp forms `φ` and `φ'` on `GL_n` is of this form, with `F = φ φ'` and
`μ` an invariant measure on suitable representatives of `Z(𝔸) GL_n(K) \ GL_n(𝔸)`; the rapid decay is
that of cusp forms. Here `F` and `μ` are arbitrary.

Since `E(g, s)` has moderate growth in `g`, locally uniformly in `s`, the integral converges for
every `s`, and inherits the analytic properties of `E`. It is meromorphic in `s`, and satisfies
`I(1 - s; 𝓕 Φ, η⁻¹, F', μ') = I(s; Φ, η, F, μ)` with `F'(g) = F(ᵗg⁻¹)` and `μ'` the image of `μ`
under `g ↦ ᵗg⁻¹`. If `η` is nontrivial on the norm-one idele classes it is entire. If
`η = ‖·‖ ^ w`, the only possible poles are simple poles at `-w / n` and `1 - w / n`, with residues

`-κ Φ(0) / n ∫ F(g) |det g| ^ (-w / n) dμ(g)` and `κ 𝓕 Φ(0) / n ∫ F(g) |det g| ^ (-w / n) dμ(g)`,

where `κ` is the volume of the norm-one idele classes. So whether there is a pole is decided by the
period `∫ F(g) |det g| ^ (-w / n) dμ(g)`. For `F = φ φ'` this period pairs `φ` with a twist of `φ'`,
which is how the poles of `L(s, π × π')` detect an isomorphism of `π` with a twist of the
contragredient of `π'`.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral ν μ η Φ F s`: the integral `I(s)`.

## Main results

* `Matrix.GeneralLinearGroup.integrable_mul_ideleNorm_det_cpow`,
  `Matrix.GeneralLinearGroup.differentiable_integral_mul_ideleNorm_det_cpow`: the periods
  `∫ F |det| ^ s dμ` converge for every `s` and are an entire function of `s`.
* `TauCeti.GlobalNumberFields.integrable_mul_mirabolicEisensteinContinuation`: absolute convergence
  for every `s`.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral_add_left`,
  `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral_add_right`: additivity in `Φ` and in `F`.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral_eq_integral_mul_mirabolicEisenstein`:
  where the Eisenstein series converges, the integral is the integral of `F` against that series.
  The case of unitary `η` and `Re s > 1` has the same name with the ending `_of_unitary`.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral_inverseTranspose`: the functional
  equation.
* `TauCeti.GlobalNumberFields.differentiable_mirabolicEisensteinIntegral_sub`,
  `TauCeti.GlobalNumberFields.meromorphic_mirabolicEisensteinIntegral`,
  `TauCeti.GlobalNumberFields.differentiableAt_mirabolicEisensteinIntegral`,
  `TauCeti.GlobalNumberFields.differentiable_mirabolicEisensteinIntegral`: the polar part, the
  meromorphic continuation, holomorphy away from the possible poles, and the case without poles.
* `TauCeti.GlobalNumberFields.tendsto_sub_mul_mirabolicEisensteinIntegral_neg_div`,
  `TauCeti.GlobalNumberFields.tendsto_sub_mul_mirabolicEisensteinIntegral_one_sub_div`: the
  residues.
* `TauCeti.GlobalNumberFields.meromorphicOrderAt_mirabolicEisensteinIntegral_neg_div_lt_zero_iff`,
  `meromorphicOrderAt_mirabolicEisensteinIntegral_one_sub_div_lt_zero_iff` in the same namespace:
  the criteria for a pole at `-w / n` and at `1 - w / n`.

## References

* J. W. Cogdell, *Lectures on `L`-functions, converse theorems, and functoriality for `GL_n`*,
  in *Lectures on Automorphic `L`-functions*, Fields Institute Monographs 20 (2004).
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open Filter Matrix Matrix.GeneralLinearGroup MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups Topology

/-! ### Integrals against powers of the determinant -/

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (GL ι 𝔸[K])] [BorelSpace (GL ι 𝔸[K])] {μ : Measure (GL ι 𝔸[K])}
  {F : GL ι 𝔸[K] → ℂ}

/-- If `F` times every power of the height is integrable, then `F |det| ^ s` is integrable for
every `s`. -/
theorem integrable_mul_ideleNorm_det_cpow
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) (s : ℂ) :
    Integrable (fun g ↦ F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s) μ := by
  have h : HasModerateGrowth (dualAugmentedHeight : GL ι 𝔸[K] → ℝ)
      fun g ↦ (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s :=
    (hasModerateGrowth_ideleNorm_det_rpow s.re).of_norm_le fun g ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (coe_ideleNorm_pos _)]
      exact Real.le_norm_self _
  simpa only [smul_eq_mul] using
    h.integrable_smul (continuous_ideleNorm_det_cpow s).aestronglyMeasurable hF

/-- If `F` times every power of the height is integrable, then `∫ F |det| ^ s dμ` is an entire
function of `s`. -/
theorem differentiable_integral_mul_ideleNorm_det_cpow
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Differentiable ℂ fun s : ℂ ↦ ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ := by
  have h (σ : ℝ) : Integrable
      (fun g ↦ F g * ((((ideleNorm (det g) : ℝ≥0) : ℝ) ^ σ : ℝ) : ℂ)) μ := by
    simpa only [Complex.ofReal_cpow (NNReal.coe_nonneg _)] using
      integrable_mul_ideleNorm_det_cpow hF σ
  exact (integrable_and_differentiable_integral_mul_cpow (fun g ↦ coe_ideleNorm_pos (det g))
    (.of_forall h) (.of_forall h)).2

end Matrix.GeneralLinearGroup

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [MeasurableSpace (GL ι 𝔸[K])]

/-- **The integral of `F` against the continued mirabolic Eisenstein series**,
`∫ F(g) E(g, s) dμ(g)`, for a measure `μ` on `GL_ι(𝔸)`. It converges for every `s` if `Φ ∈ S(𝔸^ι)`
and `F` times every power of the height is integrable
(`integrable_mul_mirabolicEisensteinContinuation`). -/
def mirabolicEisensteinIntegral (ν : Measure (IdeleClassGroup (𝓞 K) K)) (μ : Measure (GL ι 𝔸[K]))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (F : GL ι 𝔸[K] → ℂ) (s : ℂ) : ℂ :=
  ∫ g, F g * mirabolicEisensteinContinuation ν η Φ s g ∂μ

theorem mirabolicEisensteinIntegral_def (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (μ : Measure (GL ι 𝔸[K])) (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (F : GL ι 𝔸[K] → ℂ)
    (s : ℂ) :
    mirabolicEisensteinIntegral ν μ η Φ F s =
      ∫ g, F g * mirabolicEisensteinContinuation ν η Φ s g ∂μ :=
  (rfl)

section Linear

variable (ν : Measure (IdeleClassGroup (𝓞 K) K)) (μ : Measure (GL ι 𝔸[K])) (η : HeckeCharacter K)
  (Φ : (ι → 𝔸[K]) → ℂ) (F : GL ι 𝔸[K] → ℂ) (s : ℂ)

/-- The integral for `Φ = 0` is `0`. -/
@[simp]
theorem mirabolicEisensteinIntegral_zero_left :
    mirabolicEisensteinIntegral ν μ η (0 : (ι → 𝔸[K]) → ℂ) F s = 0 := by
  simp [mirabolicEisensteinIntegral_def]

/-- The integral for `F = 0` is `0`. -/
@[simp]
theorem mirabolicEisensteinIntegral_zero_right :
    mirabolicEisensteinIntegral ν μ η Φ (0 : GL ι 𝔸[K] → ℂ) s = 0 := by
  simp [mirabolicEisensteinIntegral_def]

/-- The integral is homogeneous in `Φ`. -/
theorem mirabolicEisensteinIntegral_const_mul_left (r : ℂ) :
    mirabolicEisensteinIntegral ν μ η (fun x ↦ r * Φ x) F s =
      r * mirabolicEisensteinIntegral ν μ η Φ F s := by
  simp only [mirabolicEisensteinIntegral_def, mirabolicEisensteinContinuation_const_mul,
    mul_left_comm _ r, integral_const_mul]

/-- The integral is homogeneous in `F`. -/
theorem mirabolicEisensteinIntegral_const_mul_right (r : ℂ) :
    mirabolicEisensteinIntegral ν μ η Φ (fun g ↦ r * F g) s =
      r * mirabolicEisensteinIntegral ν μ η Φ F s := by
  simp only [mirabolicEisensteinIntegral_def, mul_assoc, integral_const_mul]

end Linear

variable [BorelSpace (GL ι 𝔸[K])]

/-- **The functional equation** of the integrals against mirabolic Eisenstein series: replacing `F`
by `g ↦ F(ᵗg⁻¹)`, `μ` by its image under `g ↦ ᵗg⁻¹`, `Φ` by its self-dual Fourier transform, `η` by
`η⁻¹` and `s` by `1 - s` does not change the integral. Nothing is assumed about `F` and `μ`. -/
theorem mirabolicEisensteinIntegral_inverseTranspose (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (μ : Measure (GL ι 𝔸[K])) (η : HeckeCharacter K) {Φ : (ι → 𝔸[K]) → ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (F : GL ι 𝔸[K] → ℂ) (s : ℂ) :
    mirabolicEisensteinIntegral ν (μ.map inverseTranspose) η⁻¹ (adelePiFourier K ι Φ)
        (F ∘ inverseTranspose) (1 - s) =
      mirabolicEisensteinIntegral ν μ η Φ F s := by
  have he : MeasurableEmbedding (inverseTranspose : GL ι 𝔸[K] → GL ι 𝔸[K]) :=
    (isHomeomorph_iff_exists_inverse.2 ⟨continuous_inverseTranspose, inverseTranspose,
      inverseTranspose_inverseTranspose, inverseTranspose_inverseTranspose,
      continuous_inverseTranspose⟩).isClosedEmbedding.measurableEmbedding
  rw [mirabolicEisensteinIntegral_def, mirabolicEisensteinIntegral_def, he.integral_map]
  simp only [Function.comp_apply, inverseTranspose_inverseTranspose,
    mirabolicEisensteinContinuation_inverseTranspose ν η s hΦ]

variable {μ : Measure (GL ι 𝔸[K])} {F : GL ι 𝔸[K] → ℂ}

/-! ### Continuation -/

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {Φ : (ι → 𝔸[K]) → ℂ}

/-- **Absolute convergence for every `s`** of the integral of `F` against the continued mirabolic
Eisenstein series, if `F` times every power of the height is integrable. -/
theorem integrable_mul_mirabolicEisensteinContinuation (η : HeckeCharacter K)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) (s : ℂ) :
    Integrable (fun g ↦ F g * mirabolicEisensteinContinuation ν η Φ s g) μ := by
  simpa only [smul_eq_mul] using
    (hasModerateGrowth_mirabolicEisensteinContinuation ν η hΦ s).integrable_smul
      (continuous_mirabolicEisensteinContinuation ν η hΦ s).aestronglyMeasurable hF

/-- The integral is additive in `Φ ∈ S(𝔸^ι)`. -/
theorem mirabolicEisensteinIntegral_add_left (η : HeckeCharacter K) {Φ' : (ι → 𝔸[K]) → ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hΦ' : Φ' ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) (s : ℂ) :
    mirabolicEisensteinIntegral ν μ η (Φ + Φ') F s =
      mirabolicEisensteinIntegral ν μ η Φ F s + mirabolicEisensteinIntegral ν μ η Φ' F s := by
  simp only [mirabolicEisensteinIntegral_def, mirabolicEisensteinContinuation_add ν η hΦ hΦ',
    mul_add]
  exact integral_add (integrable_mul_mirabolicEisensteinContinuation ν η hΦ hF s)
    (integrable_mul_mirabolicEisensteinContinuation ν η hΦ' hF s)

/-- The integral is additive in `F`, for functions whose products with the powers of the height are
integrable. -/
theorem mirabolicEisensteinIntegral_add_right (η : HeckeCharacter K) {F' : GL ι 𝔸[K] → ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ)
    (hF' : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F' g) μ) (s : ℂ) :
    mirabolicEisensteinIntegral ν μ η Φ (F + F') s =
      mirabolicEisensteinIntegral ν μ η Φ F s + mirabolicEisensteinIntegral ν μ η Φ F' s := by
  simp only [mirabolicEisensteinIntegral_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_mirabolicEisensteinContinuation ν η hΦ hF s)
    (integrable_mul_mirabolicEisensteinContinuation ν η hΦ hF' s)

omit [BorelSpace (GL ι 𝔸[K])] in
/-- In the range of absolute convergence `n < σ + n Re s` of the mirabolic Eisenstein series, where
`|η (a)| = |a| ^ σ` and `n = #ι`, the integral is the integral of `F` against that series. -/
theorem mirabolicEisensteinIntegral_eq_integral_mul_mirabolicEisenstein {η : HeckeCharacter K}
    {s : ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hs : Fintype.card ι < η.shift + Fintype.card ι * s.re) :
    mirabolicEisensteinIntegral ν μ η Φ F s = ∫ g, F g * mirabolicEisenstein ν η Φ s g ∂μ := by
  simp only [mirabolicEisensteinIntegral_def,
    mirabolicEisensteinContinuation_eq_mirabolicEisenstein ν hΦ hs]

omit [BorelSpace (GL ι 𝔸[K])] in
/-- For a unitary Hecke character `η` and `Re s > 1`, the integral is the integral of `F` against
the convergent mirabolic Eisenstein series. -/
theorem mirabolicEisensteinIntegral_eq_integral_mul_mirabolicEisenstein_of_unitary
    {η : HeckeCharacter K} {s : ℂ} (hη : ∀ c, ‖(η c : ℂ)‖ = 1)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hs : 1 < s.re) :
    mirabolicEisensteinIntegral ν μ η Φ F s = ∫ g, F g * mirabolicEisenstein ν η Φ s g ∂μ := by
  simp only [mirabolicEisensteinIntegral_def,
    mirabolicEisensteinContinuation_eq_mirabolicEisenstein_of_unitary ν hη hΦ hs]

/-- **The polar part of the integral.** With `n = #ι` and `P` the polar terms of Hecke characters,
the difference of `∫ F(g) E(g, s) dμ(g)` and
`𝓕 Φ(0) P(η ‖·‖ ^ (n s - n)) ∫ F |det| ^ (s - 1) dμ - Φ(0) P(η ‖·‖ ^ (n s)) ∫ F |det| ^ s dμ`
is an entire function of `s`. -/
theorem differentiable_mirabolicEisensteinIntegral_sub (η : HeckeCharacter K)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Differentiable ℂ fun s ↦ mirabolicEisensteinIntegral ν μ η Φ F s -
      (adelePiFourier K ι Φ 0 * polarTerm ν (η * normPow K (Fintype.card ι * s - Fintype.card ι)) *
          ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) ∂μ -
        Φ 0 * polarTerm ν (η * normPow K (Fintype.card ι * s)) *
          ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ) := by
  have hΦ' := adelePiFourier_mem_adelePiSchwartzBruhat hΦ
  have hT := continuous_mirabolicEisensteinTail ν η hΦ
  have hT' (s : ℂ) := (continuous_mirabolicEisensteinTail ν η⁻¹ hΦ' (1 - s)).comp
    (continuous_inverseTranspose (n := ι) (R := 𝔸[K]))
  -- the two parts of `E` over `‖c‖ ≥ 1` are entire and grow moderately, uniformly in strips
  have h := differentiable_integral_smul_of_moderateGrowth hF
    (G := fun s g ↦ mirabolicEisensteinTail ν η Φ s g +
      mirabolicEisensteinTail ν η⁻¹ (adelePiFourier K ι Φ) (1 - s) (inverseTranspose g))
    (fun s ↦ ((hT s).add (hT' s)).aestronglyMeasurable)
    (fun a b ↦ by
      obtain ⟨C, N, -, h⟩ := exists_forall_norm_mirabolicEisensteinTail_add_tail_le ν η hΦ a b
      exact ⟨C, N, h⟩)
    fun g ↦ (differentiable_mirabolicEisensteinTail ν η hΦ g).add
      ((differentiable_mirabolicEisensteinTail ν η⁻¹ hΦ' (inverseTranspose g)).fun_comp
        (by fun_prop : Differentiable ℂ fun s : ℂ ↦ 1 - s))
  simp only [smul_eq_mul] at h
  convert h using 1
  funext s
  have i1 := integrable_mul_ideleNorm_det_cpow hF (s - 1)
  have i2 := integrable_mul_ideleNorm_det_cpow hF s
  rw [mirabolicEisensteinIntegral_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i1.const_mul _) (i2.const_mul _),
    ← integral_sub (integrable_mul_mirabolicEisensteinContinuation ν η hΦ hF s)
      (by exact (i1.const_mul _).sub (i2.const_mul _))]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [mirabolicEisensteinContinuation_eq_tail_add_tail_add ν η Φ s g]
  ring

/-- **Meromorphic continuation**: the integral of `F` against the continued mirabolic Eisenstein
series is a meromorphic function of `s`. -/
theorem meromorphic_mirabolicEisensteinIntegral (η : HeckeCharacter K)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Meromorphic (mirabolicEisensteinIntegral ν μ η Φ F) := by
  have hM := differentiable_integral_mul_ideleNorm_det_cpow hF
  have hP := meromorphic_polarTerm_mul_normPow ν η
  intro s
  have h0 : MeromorphicAt (fun s ↦ polarTerm ν (η * normPow K (Fintype.card ι * s))) s :=
    (hP _).comp_analyticAt (g := fun s : ℂ ↦ (Fintype.card ι : ℂ) * s) (by fun_prop)
  have h1 : MeromorphicAt
      (fun s ↦ polarTerm ν (η * normPow K (Fintype.card ι * s - Fintype.card ι))) s :=
    (hP _).comp_analyticAt (g := fun s : ℂ ↦ (Fintype.card ι : ℂ) * s - Fintype.card ι)
      (by fun_prop)
  have h := ((differentiable_mirabolicEisensteinIntegral_sub ν η hΦ hF).analyticAt
    s).meromorphicAt.fun_add ((((MeromorphicAt.const (adelePiFourier K ι Φ 0) s).fun_mul h1).fun_mul
      ((hM.fun_comp (by fun_prop : Differentiable ℂ fun s : ℂ ↦ s - 1)).analyticAt
        s).meromorphicAt).fun_sub
      (((MeromorphicAt.const (Φ 0) s).fun_mul h0).fun_mul (hM.analyticAt s).meromorphicAt))
  simpa only [sub_add_cancel] using h

/-- The integral is holomorphic at every `s` for which neither `η ‖·‖ ^ (n s)` nor
`η ‖·‖ ^ (n s - n)` is trivial. -/
theorem differentiableAt_mirabolicEisensteinIntegral {η : HeckeCharacter K} {s : ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ)
    (h0 : η * normPow K (Fintype.card ι * s) ≠ 1)
    (h1 : η * normPow K (Fintype.card ι * s - Fintype.card ι) ≠ 1) :
    DifferentiableAt ℂ (mirabolicEisensteinIntegral ν μ η Φ F) s := by
  have hM := differentiable_integral_mul_ideleNorm_det_cpow hF
  have hP0 := (differentiableAt_polarTerm_mul_normPow ν h0).fun_comp' s
    (f := fun s ↦ Fintype.card ι * s) (by fun_prop)
  have hP1 := (differentiableAt_polarTerm_mul_normPow ν h1).fun_comp' s
    (f := fun s ↦ Fintype.card ι * s - Fintype.card ι) (by fun_prop)
  have h := (differentiable_mirabolicEisensteinIntegral_sub ν η hΦ hF s).fun_add
    (((hP1.const_mul (adelePiFourier K ι Φ 0)).fun_mul
      (hM.fun_comp (by fun_prop : Differentiable ℂ fun s : ℂ ↦ s - 1) s)).fun_sub
        ((hP0.const_mul (Φ 0)).fun_mul (hM s)))
  simpa only [sub_add_cancel] using h

/-- **If `η` is nontrivial on the norm-one idele classes, the integral is an entire function.** -/
theorem differentiable_mirabolicEisensteinIntegral {η : HeckeCharacter K}
    (hη : ∃ x : IdeleClassGroup.normOne K, η x ≠ 1) (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Differentiable ℂ (mirabolicEisensteinIntegral ν μ η Φ F) := by
  simpa [polarTerm_mul_normPow_eq_zero ν hη] using
    differentiable_mirabolicEisensteinIntegral_sub ν η hΦ hF

/-! ### Residues and the criterion for a pole -/

/-- For `η = ‖·‖ ^ w` the integral is an entire function plus the two polar terms, in explicit
form. -/
private theorem exists_differentiable_mirabolicEisensteinIntegral_normPow_eq (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ s, mirabolicEisensteinIntegral ν μ (normPow K w) Φ F s =
      A s + (ν.ideleClassNormOneVolume * adelePiFourier K ι Φ 0 *
          (∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) ∂μ) /
            (w + Fintype.card ι * s - Fintype.card ι) -
        ν.ideleClassNormOneVolume * Φ 0 *
          (∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ) /
            (w + Fintype.card ι * s)) := by
  refine ⟨_, differentiable_mirabolicEisensteinIntegral_sub ν (normPow K w) hΦ hF, fun s ↦ ?_⟩
  simp only [← normPow_add, polarTerm_normPow, ← add_sub_assoc]
  ring

/-- **The residue at `s = -w / n`** of the integral for `η = ‖·‖ ^ w`, with `n = #ι` and
`κ = ν.ideleClassNormOneVolume`, is `-κ Φ(0) / n` times the period `∫ F |det| ^ (-w / n) dμ`. -/
theorem tendsto_sub_mul_mirabolicEisensteinIntegral_neg_div (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Tendsto (fun s ↦ (s - -w / Fintype.card ι) *
        mirabolicEisensteinIntegral ν μ (normPow K w) Φ F s) (𝓝[≠] (-w / Fintype.card ι))
      (𝓝 (-(ν.ideleClassNormOneVolume * Φ 0 *
        (∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (-w / Fintype.card ι) ∂μ)) /
          Fintype.card ι)) := by
  cases isEmpty_or_nonempty ι
  · simp [mirabolicEisensteinIntegral_def, mirabolicEisensteinContinuation_def]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨A, hA, hIA⟩ := exists_differentiable_mirabolicEisensteinIntegral_normPow_eq ν w hΦ hF
  have hM := (differentiable_integral_mul_ideleNorm_det_cpow hF).continuous
  set M : ℂ → ℂ := fun s ↦ ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ
  exact (Contour.tendsto_sub_mul_add_div_add_div (c := w) (n := Fintype.card ι)
    hA.continuous.continuousAt
    (p := fun s ↦ -(ν.ideleClassNormOneVolume * Φ 0 * M s))
    (q := fun s ↦ ν.ideleClassNormOneVolume * adelePiFourier K ι Φ 0 * M (s - 1))
    (by fun_prop) (by fun_prop) (neg_ne_zero.2 hn) (by field_simp; ring)).congr fun s ↦ by
      rw [hIA]
      ring

/-- **The residue at `s = 1 - w / n`** of the integral for `η = ‖·‖ ^ w`, with `n = #ι` and
`κ = ν.ideleClassNormOneVolume`, is `κ 𝓕 Φ(0) / n` times the period `∫ F |det| ^ (-w / n) dμ`. -/
theorem tendsto_sub_mul_mirabolicEisensteinIntegral_one_sub_div (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Tendsto (fun s ↦ (s - (1 - w / Fintype.card ι)) *
        mirabolicEisensteinIntegral ν μ (normPow K w) Φ F s) (𝓝[≠] (1 - w / Fintype.card ι))
      (𝓝 (ν.ideleClassNormOneVolume * adelePiFourier K ι Φ 0 *
        (∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (-w / Fintype.card ι) ∂μ) /
          Fintype.card ι)) := by
  cases isEmpty_or_nonempty ι
  · simp [mirabolicEisensteinIntegral_def, mirabolicEisensteinContinuation_def]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨A, hA, hIA⟩ := exists_differentiable_mirabolicEisensteinIntegral_normPow_eq ν w hΦ hF
  have hM := (differentiable_integral_mul_ideleNorm_det_cpow hF).continuous
  set M : ℂ → ℂ := fun s ↦ ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ
  have h := Contour.tendsto_sub_mul_add_div_add_div (z₀ := 1 - w / Fintype.card ι)
    (c := w - Fintype.card ι) (n := Fintype.card ι) hA.continuous.continuousAt
    (p := fun s ↦ ν.ideleClassNormOneVolume * adelePiFourier K ι Φ 0 * M (s - 1))
    (q := fun s ↦ -(ν.ideleClassNormOneVolume * Φ 0 * M s))
    (by fun_prop) (by fun_prop) hn (by field_simp; ring)
  rw [show 1 - w / Fintype.card ι - 1 = -w / Fintype.card ι by ring] at h
  refine h.congr fun s ↦ ?_
  rw [hIA]
  ring

/-- **The criterion for a pole at `-w / n`.** For `η = ‖·‖ ^ w` and `n = #ι`, the integral
`∫ F(g) E(g, s) dμ(g)` has a pole at `s = -w / n` if and only if `Φ(0) ≠ 0` and the period
`∫ F |det| ^ (-w / n) dμ` is not zero. The pole is then simple, by
`tendsto_sub_mul_mirabolicEisensteinIntegral_neg_div`. For empty `ι` the integral is zero. -/
theorem meromorphicOrderAt_mirabolicEisensteinIntegral_neg_div_lt_zero_iff [Nonempty ι] (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    meromorphicOrderAt (mirabolicEisensteinIntegral ν μ (normPow K w) Φ F)
        (-w / Fintype.card ι) < 0 ↔
      Φ 0 ≠ 0 ∧
        ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (-w / Fintype.card ι) ∂μ ≠ 0 := by
  have hI := meromorphic_mirabolicEisensteinIntegral ν (normPow K w) hΦ hF (-w / Fintype.card ι)
  rw [hI.meromorphicOrderAt_lt_zero_iff_of_tendsto_sub_smul
    (tendsto_sub_mul_mirabolicEisensteinIntegral_neg_div ν w hΦ hF)]
  simp [ν.ideleClassNormOneVolume_pos.ne', not_or]

/-- **The criterion for a pole at `1 - w / n`.** For `η = ‖·‖ ^ w` and `n = #ι`, the integral
`∫ F(g) E(g, s) dμ(g)` has a pole at `s = 1 - w / n` if and only if `𝓕 Φ(0) ≠ 0` and the period
`∫ F |det| ^ (-w / n) dμ` is not zero. The pole is then simple, by
`tendsto_sub_mul_mirabolicEisensteinIntegral_one_sub_div`. For empty `ι` the integral is zero. -/
theorem meromorphicOrderAt_mirabolicEisensteinIntegral_one_sub_div_lt_zero_iff [Nonempty ι] (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    meromorphicOrderAt (mirabolicEisensteinIntegral ν μ (normPow K w) Φ F)
        (1 - w / Fintype.card ι) < 0 ↔
      adelePiFourier K ι Φ 0 ≠ 0 ∧
        ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (-w / Fintype.card ι) ∂μ ≠ 0 := by
  have hI := meromorphic_mirabolicEisensteinIntegral ν (normPow K w) hΦ hF (1 - w / Fintype.card ι)
  rw [hI.meromorphicOrderAt_lt_zero_iff_of_tendsto_sub_smul
    (tendsto_sub_mul_mirabolicEisensteinIntegral_one_sub_div ν w hΦ hF)]
  simp [ν.ideleClassNormOneVolume_pos.ne', not_or]

end TauCeti.GlobalNumberFields
