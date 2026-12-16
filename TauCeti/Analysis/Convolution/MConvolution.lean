/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young

/-!
# Convolution of scalar functions on a group

For functions `f g : G → 𝕜` with values in `ℝ` or `ℂ` on a group `G` with a measure `μ`, the
convolution is

`(f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ`.

It is the Bochner counterpart of Mathlib's `MeasureTheory.mlconvolution`, which integrates
extended nonnegative functions with the lower Lebesgue integral. The group need not be
commutative: the factor `g (y⁻¹ * x)` is evaluated at a left translate, so that convolving the
indicator of a set `A` with `g` averages the left translates `x ↦ g (a⁻¹ * x)`, `a ∈ A`. On a
commutative group the convolution is Mathlib's `MeasureTheory.convolution` along multiplication
(`MeasureTheory.mconvolution_map_ofAdd_apply`), and for the counting measure the convolution of
indicators of finite sets counts representations `a * b = x`, as `Finset.convolution` does
(`MeasureTheory.mconvolution_indicator_count`).

This is the convolution that the almost periodicity arguments of Croot and Sisask use on groups
with a measure invariant under left and right translation and under inversion, such as the
counting measure on a countable group or the Haar probability measure on a compact group.

## Main declarations

* `MeasureTheory.mconvolution`: the convolution `f ⋆ₘ[μ] g`.
* `MeasureTheory.mconvolution_comp_mul_left`, `MeasureTheory.mconvolution_comp_mul_right`:
  convolution commutes with left translation of the first factor and with right translation of
  the second.
* `MeasureTheory.integral_mconvolution`: `∫ f ⋆ₘ[μ] g = (∫ f) * (∫ g)` for integrable `f`, `g`.
* `MeasureTheory.integral_mconvolution_mul`: the transfer identity
  `∫ (f ⋆ₘ[μ] g) * h = ∫ f * (h ⋆ₘ[μ] g')`, where `g' y = g y⁻¹`.
* `MeasureTheory.eLpNorm_mconvolution_le`: Young's inequality `‖f ⋆ₘ[μ] g‖_p ≤ ‖f‖₁ ‖g‖_p`.
* `MeasureTheory.eNorm_mconvolution_le_eLpNorm_mul_eLpNorm`: the pointwise Young inequality
  `‖(f ⋆ₘ[μ] g) x‖ ≤ ‖f‖_p ‖g‖_q` for conjugate exponents, by Hölder's inequality.
* `MeasureTheory.ofReal_mconvolution_apply`: agreement with `MeasureTheory.mlconvolution` for
  nonnegative real functions.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655.
-/

public section

open scoped ENNReal Pointwise

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

section Def

variable [Mul G] [Inv G]

/-- The convolution of scalar functions on a group with respect to a measure `μ`:
`(f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ`. It is the Bochner counterpart of
`MeasureTheory.mlconvolution`. -/
noncomputable def mconvolution (f g : G → 𝕜) (μ : Measure G) : G → 𝕜 :=
  fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ

/-- Scoped notation for the convolution `MeasureTheory.mconvolution` of scalar functions on a
group with respect to a measure `μ`. -/
scoped[MeasureTheory] notation:67 f " ⋆ₘ[" μ:67 "] " g:66 => MeasureTheory.mconvolution f g μ

variable {f g : G → 𝕜} {μ : Measure G}

theorem mconvolution_def (x : G) : (f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ := (rfl)

@[simp]
theorem zero_mconvolution (g : G → 𝕜) (μ : Measure G) : (0 : G → 𝕜) ⋆ₘ[μ] g = 0 := by
  ext x
  simp [mconvolution_def]

@[simp]
theorem mconvolution_zero (f : G → 𝕜) (μ : Measure G) : f ⋆ₘ[μ] (0 : G → 𝕜) = 0 := by
  ext x
  simp [mconvolution_def]

@[simp]
theorem smul_mconvolution (c : 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    (c • f) ⋆ₘ[μ] g = c • (f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, mul_assoc, integral_const_mul]

@[simp]
theorem mconvolution_smul (c : 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    f ⋆ₘ[μ] (c • g) = c • (f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, mul_left_comm _ c, integral_const_mul]

/-- The convolution with a constant function is the constant `(∫ f) * c`. -/
@[simp]
theorem mconvolution_const (f : G → 𝕜) (μ : Measure G) (c : 𝕜) :
    (f ⋆ₘ[μ] fun _ ↦ c) = fun _ ↦ (∫ y, f y ∂μ) * c := by
  ext x
  simp [mconvolution_def, integral_mul_const]

/-- The norm of a convolution is bounded pointwise by the convolution
`MeasureTheory.mlconvolution` of the extended norms. -/
theorem eNorm_mconvolution_le_mlconvolution (x : G) :
    ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ ((fun y ↦ ‖f y‖ₑ) ⋆ₘₗ[μ] fun y ↦ ‖g y‖ₑ) x := by
  rw [mconvolution_def, mlconvolution_def]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp)

end Def

section Group

variable [Group G] {f g h : G → 𝕜} {μ : Measure G}

/-- Convolution commutes with right translation of the second factor:
`(f ⋆ₘ[μ] g) (y * x) = (f ⋆ₘ[μ] g (· * x)) y`. No invariance of `μ` is needed. -/
theorem mconvolution_comp_mul_right (x : G) :
    (fun y ↦ (f ⋆ₘ[μ] g) (y * x)) = f ⋆ₘ[μ] fun y ↦ g (y * x) := by
  ext y
  simp [mconvolution_def, mul_assoc]

/-- Convolution commutes with left translation of the first factor:
`(f ⋆ₘ[μ] g) (x * y) = (f (x * ·) ⋆ₘ[μ] g) y` for a left-invariant measure. -/
theorem mconvolution_comp_mul_left [MeasurableMul G] [μ.IsMulLeftInvariant] (x : G) :
    (fun y ↦ (f ⋆ₘ[μ] g) (x * y)) = (fun y ↦ f (x * y)) ⋆ₘ[μ] g := by
  ext y
  simp only [mconvolution_def]
  rw [← integral_mul_left_eq_self (fun z ↦ f z * g (z⁻¹ * (x * y))) x]
  simp [mul_assoc]

/-- The convolution of indicators of finite sets with respect to the counting measure counts the
representations `a * b = x` with `a ∈ A` and `b ∈ B`, as `Finset.convolution` does. -/
theorem mconvolution_indicator_count [MeasurableSingletonClass G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    ((A : Set G).indicator (1 : G → 𝕜) ⋆ₘ[count] (B : Set G).indicator 1) x =
      (A.convolution B x : 𝕜) := by
  have hmem (y : G) : y ∈ x • (B : Set G)⁻¹ ↔ y⁻¹ * x ∈ B := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_inv, smul_eq_mul, mul_inv_rev, inv_inv,
      Finset.mem_coe]
  have h : (fun y ↦ (A : Set G).indicator (1 : G → 𝕜) y * (B : Set G).indicator 1 (y⁻¹ * x)) =
      ((A ∩ x • B⁻¹ : Finset G) : Set G).indicator fun _ ↦ 1 := by
    ext y
    by_cases hyA : y ∈ A <;> by_cases hyB : y⁻¹ * x ∈ B <;>
      simp [hmem, hyA, hyB]
  rw [mconvolution_def, h, integral_indicator_const _ (Finset.measurableSet _),
    measureReal_def, count_apply_finset, ← Finset.card_inter_smul_inv]
  simp [Algebra.smul_def]

/-- **The pointwise Young inequality.** For a measure invariant under left translation and
inversion and Hölder conjugate exponents `p` and `q`, every value of a convolution satisfies
`‖(f ⋆ₘ[μ] g) x‖ ≤ ‖f‖_p ‖g‖_q`. This is Hölder's inequality, after observing that
`y ↦ y⁻¹ * x` preserves `μ`. -/
theorem eNorm_mconvolution_le_eLpNorm_mul_eLpNorm [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (x : G) :
    ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hmp : MeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ := by
    simpa [Function.comp_def] using
      (measurePreserving_inv μ).comp (measurePreserving_mul_left μ x⁻¹)
  have hgx : AEStronglyMeasurable (fun y ↦ g (y⁻¹ * x)) μ :=
    hg.comp_measurePreserving hmp
  calc ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ eLpNorm (fun y ↦ f y * g (y⁻¹ * x)) 1 μ := by
        rw [mconvolution_def,
          eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y * g (y⁻¹ * x)) (hf.mul hgx)]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ (1 : NNReal) * eLpNorm f p μ * eLpNorm (fun y ↦ g (y⁻¹ * x)) q μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (· * ·) 1 continuous_mul hf hgx
          (Filter.Eventually.of_forall fun _ ↦ by simp)
    _ = eLpNorm f p μ * eLpNorm g q μ := by
        rw [ENNReal.coe_one, one_mul]
        exact congrArg _ (eLpNorm_comp_measurePreserving hg hmp)

variable [SFinite μ]

/-- **The transfer identity.** For the pairing `(u, v) ↦ ∫ u * v`, the operator `f ↦ f ⋆ₘ[μ] g`
is the transpose of `h ↦ h ⋆ₘ[μ] g'`, where `g' y = g y⁻¹`:
`∫ (f ⋆ₘ[μ] g) * h = ∫ f * (h ⋆ₘ[μ] g')`, whenever the integrand
`(x, y) ↦ f y * g (y⁻¹ * x) * h x` is integrable on `G × G`. -/
theorem integral_mconvolution_mul
    (hfgh : Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h p.1) (μ.prod μ)) :
    ∫ x, (f ⋆ₘ[μ] g) x * h x ∂μ = ∫ y, f y * (h ⋆ₘ[μ] fun z ↦ g z⁻¹) y ∂μ := by
  simp only [mconvolution_def, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hfgh]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mul_inv_rev, inv_inv]
  ring

variable [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant]

/-- The integrand `(x, y) ↦ f y * g (y⁻¹ * x)` of a convolution of almost everywhere strongly
measurable functions is almost everywhere strongly measurable on `G × G`. -/
theorem AEStronglyMeasurable.mconvolution_integrand (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod μ) :=
  (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ μ))

/-- The convolution of almost everywhere strongly measurable functions is almost everywhere
strongly measurable. -/
protected theorem AEStronglyMeasurable.mconvolution (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (f ⋆ₘ[μ] g) μ :=
  (hf.mconvolution_integrand hg).integral_prod_right'

/-- The integrand `(x, y) ↦ f y * g (y⁻¹ * x)` of a convolution of integrable functions is
integrable on `G × G`: it is the image of `f ⊗ g` under the measure-preserving shear
`(x, y) ↦ (y, y⁻¹ * x)`. -/
theorem Integrable.mconvolution_integrand (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod μ) :=
  (measurePreserving_prod_inv_mul_swap μ μ).integrable_comp_of_integrable (hf.mul_prod hg)

/-- The integrand of the transfer identity `MeasureTheory.integral_mconvolution_mul` is integrable
when `f` and `g` are integrable and `h` is essentially bounded by `C`. -/
theorem Integrable.mconvolution_integrand_mul (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : AEStronglyMeasurable h μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) :
    Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h p.1) (μ.prod μ) :=
  (hf.mconvolution_integrand hg).mul_bdd
    (hh.comp_quasiMeasurePreserving quasiMeasurePreserving_fst) (quasiMeasurePreserving_fst.ae hC)

/-- The integral of a convolution of integrable functions is the product of their integrals. -/
theorem integral_mconvolution (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f ⋆ₘ[μ] g) x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  simp only [mconvolution_def]
  rw [integral_integral_swap (hf.mconvolution_integrand hg), ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [integral_const_mul]
  rw [integral_mul_left_eq_self g y⁻¹]

/-- **Young's inequality `L¹ ⋆ Lᵖ ⊆ Lᵖ`**: for `1 ≤ p ≤ ∞`,
`‖f ⋆ₘ[μ] g‖_p ≤ ‖f‖₁ ‖g‖_p`. The statement is in `ℝ≥0∞`, so it needs no integrability
hypotheses. -/
theorem eLpNorm_mconvolution_le (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆ₘ[μ] g) p μ ≤ eLpNorm f 1 μ * eLpNorm g p μ := by
  calc eLpNorm (f ⋆ₘ[μ] g) p μ
      ≤ eLpNorm ((fun y ↦ ‖f y‖ₑ) ⋆ₘₗ[μ] fun y ↦ ‖g y‖ₑ) p μ :=
        eLpNorm_mono_eNorm (hf.mconvolution hg) fun x ↦
          (eNorm_mconvolution_le_mlconvolution x).trans_eq (eNorm_eq_self _).symm
    _ ≤ (∫⁻ y, ‖f y‖ₑ ∂μ) * eLpNorm (fun y ↦ ‖g y‖ₑ) p μ :=
        eLpNorm_mlconvolution_le_lintegral_mul hf.aemeasurable.eNorm hg.aemeasurable.eNorm hp
    _ = eLpNorm f 1 μ * eLpNorm g p μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf, eLpNorm_eNorm _ hg]

/-- **Young's inequality**, membership form: the convolution of an integrable function with a
function in `Lᵖ`, `1 ≤ p ≤ ∞`, lies in `Lᵖ`. -/
theorem Integrable.memLp_mconvolution {p : ℝ≥0∞} (hf : Integrable f μ) (hg : MemLp g p μ)
    (hp : 1 ≤ p) : MemLp (f ⋆ₘ[μ] g) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (eLpNorm_mconvolution_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top hg.eLpNorm_lt_top)

end Group

/-- For nonnegative real functions whose convolution integrand at `x` is integrable, the
convolution agrees with Mathlib's lower-integral convolution `MeasureTheory.mlconvolution` of
the functions read in `ℝ≥0∞`. -/
theorem ofReal_mconvolution_apply [Mul G] [Inv G] {f g : G → ℝ} {μ : Measure G} (hf : 0 ≤ f)
    (hg : 0 ≤ g) {x : G} (hfgx : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ) :
    ENNReal.ofReal ((f ⋆ₘ[μ] g) x) =
      ((fun y ↦ ENNReal.ofReal (f y)) ⋆ₘₗ[μ] fun y ↦ ENNReal.ofReal (g y)) x := by
  rw [mconvolution_def, mlconvolution_def,
    ofReal_integral_eq_lintegral_ofReal hfgx
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hf y) (hg _))]
  exact lintegral_congr fun y ↦ ENNReal.ofReal_mul (hf y)

/-- On a commutative group, written additively and read on `Multiplicative`, the convolution is
Mathlib's convolution `MeasureTheory.convolution` along multiplication. -/
theorem mconvolution_map_ofAdd_apply {A : Type*} [AddCommGroup A] [MeasurableSpace A]
    (f g : A → 𝕜) (μ : Measure A) (x : A) :
    ((f ∘ Multiplicative.toAdd) ⋆ₘ[μ.map Multiplicative.ofAdd] (g ∘ Multiplicative.toAdd))
        (Multiplicative.ofAdd x) =
      convolution f g (ContinuousLinearMap.mul 𝕜 𝕜) μ x := by
  have he : MeasurableEmbedding (Multiplicative.ofAdd : A → Multiplicative A) :=
    MeasurableEquiv.multiplicative.measurableEmbedding
  rw [mconvolution_def, convolution_def, he.integral_map]
  simp [neg_add_eq_sub]

end MeasureTheory
