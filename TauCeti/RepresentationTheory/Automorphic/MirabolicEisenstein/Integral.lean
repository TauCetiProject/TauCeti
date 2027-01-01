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
`I(1 - s; 𝓕 Φ, η⁻¹, F') = I(s; Φ, η, F)` with `F'(g) = F(ᵗg⁻¹)`. If `η` is nontrivial on the
norm-one idele classes it is entire. If `η = ‖·‖ ^ w`, the only possible poles are simple poles at
`-w / n` and `1 - w / n`, with residues

`-κ Φ(0) / n ∫ F(g) |det g| ^ (-w / n) dμ(g)` and `κ 𝓕 Φ(0) / n ∫ F(g) |det g| ^ (-w / n) dμ(g)`,

where `κ` is the volume of the norm-one idele classes. So whether there is a pole is decided by the
period `∫ F(g) |det g| ^ (-w / n) dμ(g)`. For `F = φ φ'` this period pairs `φ` with a twist of `φ'`,
which is how the poles of `L(s, π × π')` detect an isomorphism of `π` with a twist of the
contragredient of `π'`.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral ν μ η Φ F s`: the integral `I(s)`.

## Main results

* `TauCeti.GlobalNumberFields.integrable_mul_mirabolicEisensteinContinuation`: absolute convergence
  for every `s`.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral_eq_integral`,
  `TauCeti.GlobalNumberFields.mirabolicEisensteinIntegral_eq_integral_of_unitary`: where the
  Eisenstein series converges, in particular for unitary `η` and `Re s > 1`, it is the integral of
  `F` against that series.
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
* `TauCeti.GlobalNumberFields.meromorphicOrderAt_mirabolicEisensteinIntegral_lt_zero_iff`: the
  criterion for a pole at `1 - w / n`.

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

/-! ### Integrals against functions of moderate growth -/

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [MeasurableSpace (GL ι 𝔸[K])]
  [BorelSpace (GL ι 𝔸[K])] in
private theorem norm_mul_le_const_mul_norm_height_pow_smul {g : GL ι 𝔸[K]} {y : ℂ} {C : ℝ} {N : ℕ}
    (h : ‖y‖ ≤ C * dualAugmentedHeight g ^ N) (z : ℂ) :
    ‖z * y‖ ≤ C * ‖dualAugmentedHeight g ^ N • z‖ := by
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg (dualAugmentedHeight_pos g).le N),
    mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- If `F` times every power of the height is integrable, then `F` times every continuous function
of moderate growth is integrable. -/
private theorem integrable_mul_of_hasModerateGrowth
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) {G : GL ι 𝔸[K] → ℂ}
    (hG : Continuous G) (h : HasModerateGrowth (dualAugmentedHeight : GL ι 𝔸[K] → ℝ) G) :
    Integrable (fun g ↦ F g * G g) μ := by
  obtain ⟨C, N, hCN⟩ := (HasModerateGrowth.iff_nat one_le_dualAugmentedHeight).1 h
  have hFm : AEStronglyMeasurable F μ := by simpa using (hF 0).aestronglyMeasurable
  exact ((hF N).norm.const_mul C).mono' (hFm.mul hG.aestronglyMeasurable) (.of_forall fun g ↦
    norm_mul_le_const_mul_norm_height_pow_smul (hCN g) (F g))

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- If `F` times every power of the height is integrable, and `G s` is an entire family of
continuous functions which is of moderate growth uniformly for `s` in vertical strips, then
`∫ F G(s) dμ` is an entire function of `s`. -/
private theorem differentiable_integral_mul
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ)
    {G : ℂ → GL ι 𝔸[K] → ℂ} (hG : ∀ s, Continuous (G s)) (hd : ∀ g, Differentiable ℂ (G · g))
    (h : ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ∀ g,
      ‖G s g‖ ≤ C * dualAugmentedHeight g ^ N) :
    Differentiable ℂ fun s ↦ ∫ g, F g * G s g ∂μ := by
  have hFm : AEStronglyMeasurable F μ := by simpa using (hF 0).aestronglyMeasurable
  refine fun s ↦ (analyticOnNhd_integral_of_dominated (F := fun s g ↦ F g * G s g) isOpen_univ
    (fun s _ ↦ hFm.mul (hG s).aestronglyMeasurable) (fun s _ ↦ ?_)
    (.of_forall fun g ↦ ((hd g).const_mul _).differentiableOn) s trivial).differentiableAt
  obtain ⟨C, N, -, hCN⟩ := h (s.re - 1) (s.re + 1)
  exact ⟨Complex.re ⁻¹' Set.Icc (s.re - 1) (s.re + 1), Complex.continuous_re.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith)), _, (hF N).norm.const_mul C,
    .of_forall fun g t ht ↦ norm_mul_le_const_mul_norm_height_pow_smul (hCN t ht g) (F g)⟩

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- If `F` times every power of the height is integrable, then `F |det| ^ s` is integrable for
every `s`. -/
theorem integrable_mul_ideleNorm_det_cpow
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) (s : ℂ) :
    Integrable (fun g ↦ F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s) μ :=
  integrable_mul_of_hasModerateGrowth hF (continuous_ideleNorm_det_cpow s)
    ((hasModerateGrowth_ideleNorm_det_rpow s.re).of_norm_le fun g ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (coe_ideleNorm_pos _)]
      exact Real.le_norm_self _)

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- If `F` times every power of the height is integrable, then `∫ F |det| ^ s dμ` is an entire
function of `s`. -/
theorem differentiable_integral_mul_ideleNorm_det_cpow
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Differentiable ℂ fun s : ℂ ↦ ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ :=
  differentiable_integral_mul hF continuous_ideleNorm_det_cpow
    (fun g ↦ differentiable_ideleNorm_cpow (det g)) fun a b ↦ by
      obtain ⟨C, N, hC, h⟩ := exists_forall_ideleNorm_det_rpow_le K ι a b
      refine ⟨C, N, hC, fun s hs g ↦ ?_⟩
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (coe_ideleNorm_pos _)]
      exact h _ hs g

/-! ### Continuation -/

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {Φ : (ι → 𝔸[K]) → ℂ}

/-- **Absolute convergence for every `s`** of the integral of `F` against the continued mirabolic
Eisenstein series, if `F` times every power of the height is integrable. -/
theorem integrable_mul_mirabolicEisensteinContinuation (η : HeckeCharacter K)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) (s : ℂ) :
    Integrable (fun g ↦ F g * mirabolicEisensteinContinuation ν η Φ s g) μ :=
  integrable_mul_of_hasModerateGrowth hF (continuous_mirabolicEisensteinContinuation ν η hΦ s)
    (hasModerateGrowth_mirabolicEisensteinContinuation ν η hΦ s)

omit [BorelSpace (GL ι 𝔸[K])] in
/-- In the range of absolute convergence `n < σ + n Re s` of the mirabolic Eisenstein series, where
`|η (a)| = |a| ^ σ` and `n = #ι`, the integral is the integral of `F` against that series. -/
theorem mirabolicEisensteinIntegral_eq_integral {η : HeckeCharacter K} {s : ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hs : Fintype.card ι < η.shift + Fintype.card ι * s.re) :
    mirabolicEisensteinIntegral ν μ η Φ F s = ∫ g, F g * mirabolicEisenstein ν η Φ s g ∂μ := by
  simp only [mirabolicEisensteinIntegral_def,
    mirabolicEisensteinContinuation_eq_mirabolicEisenstein ν hΦ hs]

omit [BorelSpace (GL ι 𝔸[K])] in
/-- For a unitary Hecke character `η` and `Re s > 1`, the integral is the integral of `F` against
the convergent mirabolic Eisenstein series. -/
theorem mirabolicEisensteinIntegral_eq_integral_of_unitary {η : HeckeCharacter K} {s : ℂ}
    (hη : ∀ c, ‖(η c : ℂ)‖ = 1) (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hs : 1 < s.re) :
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
  have h := differentiable_integral_mul hF (G := fun s g ↦ mirabolicEisensteinTail ν η Φ s g +
      mirabolicEisensteinTail ν η⁻¹ (adelePiFourier K ι Φ) (1 - s) (inverseTranspose g))
    (fun s ↦ (hT s).add (hT' s))
    (fun g ↦ (differentiable_mirabolicEisensteinTail ν η hΦ g).add
      ((differentiable_mirabolicEisensteinTail ν η⁻¹ hΦ' (inverseTranspose g)).fun_comp
        (by fun_prop : Differentiable ℂ fun s : ℂ ↦ 1 - s))) fun a b ↦ by
      obtain ⟨C, N, hC, h⟩ := exists_forall_norm_mirabolicEisensteinTail_le ν η hΦ a b
      obtain ⟨C', N', hC', h'⟩ :=
        exists_forall_norm_mirabolicEisensteinTail_le ν η⁻¹ hΦ' (1 - b) (1 - a)
      refine ⟨C + C', N + N', by positivity, fun s hs g ↦ (norm_add_le _ _).trans ?_⟩
      have hH := one_le_dualAugmentedHeight g
      have h2 := h' (1 - s) (by
        constructor <;> rw [Complex.sub_re, Complex.one_re] <;> linarith [hs.1, hs.2])
          (inverseTranspose g)
      rw [dualAugmentedHeight_inverseTranspose] at h2
      rw [add_mul]
      exact add_le_add ((h s hs g).trans (by gcongr; omega)) (h2.trans (by gcongr; omega))
  convert h using 2 with s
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
  set n : ℂ := (Fintype.card ι : ℂ)
  have h0 : w + n * (-w / n) = 0 := by field_simp; ring
  have hn' : HasDerivAt (fun s ↦ w + n * s) n (-w / n) := by
    simpa using ((hasDerivAt_id (-w / n)).const_mul n).const_add w
  refine (Contour.tendsto_sub_mul_add_div_of_hasDerivAt (H := fun s ↦
      A s + ν.ideleClassNormOneVolume * adelePiFourier K ι Φ 0 * M (s - 1) / (w + n * s - n))
    (g := fun s ↦ -(ν.ideleClassNormOneVolume * Φ 0 * M s)) (hA.continuous.continuousAt.add ?_)
    (by fun_prop) hn' h0 hn).congr fun s ↦ by rw [hIA]; ring
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa [h0] using hn)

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
  set n : ℂ := (Fintype.card ι : ℂ)
  have h0 : w + n * (1 - w / n) - n = 0 := by field_simp; ring
  have hn' : HasDerivAt (fun s ↦ w + n * s - n) n (1 - w / n) := by
    simpa using (((hasDerivAt_id (1 - w / n)).const_mul n).const_add w).sub_const n
  have h1 : 1 - w / n - 1 = -w / n := by ring
  have h := Contour.tendsto_sub_mul_add_div_of_hasDerivAt (H := fun s ↦
      A s - ν.ideleClassNormOneVolume * Φ 0 * M s / (w + n * s))
    (g := fun s ↦ ν.ideleClassNormOneVolume * adelePiFourier K ι Φ 0 * M (s - 1))
    (hA.continuous.continuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by rwa [sub_eq_zero.1 h0]))) (by fun_prop) hn' h0 hn
  rw [h1] at h
  exact h.congr fun s ↦ by rw [hIA]; ring

/-- **The criterion for a pole.** For `η = ‖·‖ ^ w` and `n = #ι`, the integral
`∫ F(g) E(g, s) dμ(g)` has a pole at `s = 1 - w / n` if and only if `𝓕 Φ(0) ≠ 0` and the period
`∫ F |det| ^ (-w / n) dμ` is not zero. The pole is then simple, by
`tendsto_sub_mul_mirabolicEisensteinIntegral_one_sub_div`. For empty `ι` the integral is zero. -/
theorem meromorphicOrderAt_mirabolicEisensteinIntegral_lt_zero_iff [Nonempty ι] (w : ℂ)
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
