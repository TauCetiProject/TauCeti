/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Continuous

/-!
# Fourier transforms on products: tensor products and partial transforms

On the Euclidean product `WithLp 2 (E × D)` of finite-dimensional real inner product spaces, the
Fourier transform of a tensor product `(x, y) ↦ f x • g y` is the tensor product of the Fourier
transforms of `f` and `g` (`Real.fourier_prod_smul`, and `Real.fourier_prod_mul` for scalar
`g`), by Fubini's theorem: the character `𝐞 (-⟪(x, y), (ξ, η)⟫)` is `𝐞 (-⟪x, ξ⟫) 𝐞 (-⟪y, η⟫)`.
The same holds for a tensor product read through a linear isometry `e : Z ≃ WithLp 2 (E × D)`,
such as `ℝⁿ⁺ᵐ ≃ WithLp 2 (ℝⁿ × ℝᵐ)` (`Real.fourier_comp_linearIsometryEquiv_prod_smul` and
`Real.fourier_comp_linearIsometryEquiv_prod_mul`), in particular for Schwartz functions
(`SchwartzMap.fourier_apply_eq_mul_of_forall_apply_eq_mul`).

The partial Fourier transforms take the Fourier transform in one variable only:
`Real.partialFourierSnd f (x, η) = 𝓕 (f (x, ·)) η` and
`Real.partialFourierFst f (ξ, y) = 𝓕 (f (·, y)) ξ`. They are the fibrewise transforms of the
orthogonal decomposition `E ⊕ D`, and for integrable `f` the same Fubini argument shows that
either composite of the two is the full transform `𝓕 f`
(`Real.fourier_eq_partialFourierFst_partialFourierSnd`,
`Real.fourier_eq_partialFourierSnd_partialFourierFst`), so that the two partial transforms commute
(`Real.partialFourierFst_partialFourierSnd_comm`). Written on `α × D` with the product of a measure
on `α` and the volume of `D`, the partial transform of an almost everywhere strongly measurable
function is almost everywhere strongly measurable
(`MeasureTheory.AEStronglyMeasurable.fourier_prod_right`), and likewise on `D × α` for the
transform in the first variable (`MeasureTheory.AEStronglyMeasurable.fourier_prod_left`). The
inverse transform in the first variable, taken at a fixed point, is almost everywhere strongly
measurable in the remaining variable for any s-finite measure
(`MeasureTheory.AEStronglyMeasurable.fourierInv_prod_left_apply`). On
`WithLp 2 (E × D)` itself both named partial transforms of an almost everywhere strongly
measurable function are almost everywhere strongly measurable
(`MeasureTheory.AEStronglyMeasurable.partialFourierSnd`,
`MeasureTheory.AEStronglyMeasurable.partialFourierFst`). On the plain product `E × D`, the
transform of an integrable function in the first variable at a fixed frequency is integrable in
the second (`Real.integrable_fourier_fst`, and `Real.integrable_fourier_snd` for the other
order), and the transform of such a function transported to `WithLp 2 (E × D)` is the iterated
transform (`Real.fourier_comp_addEquiv_symm_apply`, and
`Real.fourier_comp_addEquiv_symm_apply_snd` for the other order).
A partial transform sends a tensor product to the tensor product with the transformed factor
(`Real.partialFourierSnd_prod_smul`). For complete
`F`, applied twice it reflects its own variable at a point
(`Real.partialFourierSnd_partialFourierSnd`) by Fourier inversion on the fibre through that point,
provided the fibre and its Fourier transform are integrable and the fibre is continuous at the
reflected point. `SchwartzMap.partialFourierSnd` and `SchwartzMap.partialFourierFst` show that the
partial transforms preserve Schwartz space.

The integrability and iterated-transform lemmas `Real.integrable_fourier_fst`,
`Real.integrable_fourier_snd`, `Real.fourier_comp_addEquiv_symm_apply` and
`Real.fourier_comp_addEquiv_symm_apply_snd` are adapted, with AI assistance (Claude), from
`MSSS/RandomFields/SpaceTime.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory WithLp
open scoped FourierTransform RealInnerProductSpace

namespace Real

variable {E D F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier transform of `(x, y) ↦ f x • g y` on the Euclidean product `WithLp 2 (E × D)` is
`(ξ, η) ↦ 𝓕 f ξ • 𝓕 g η`. -/
theorem fourier_prod_smul (f : E → ℂ) (g : D → F) (ζ : WithLp 2 (E × D)) :
    𝓕 (fun p : WithLp 2 (E × D) ↦ f p.fst • g p.snd) ζ = 𝓕 f ζ.fst • 𝓕 g ζ.snd := by
  simp only [Real.fourier_eq]
  rw [← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integral_comp',
    ← integral_prod_smul, ← Measure.volume_eq_prod]
  congr 1
  ext q
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, toLp_fst, toLp_snd,
    prod_inner_apply, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    ofLp_fst, ofLp_snd, smul_smul]
  ring_nf

/-- The Fourier transform of `(x, y) ↦ f x * g y` on the Euclidean product `WithLp 2 (E × D)` is
the product of the Fourier transforms of `f` and `g`. -/
theorem fourier_prod_mul (f : E → ℂ) (g : D → ℂ) (ζ : WithLp 2 (E × D)) :
    𝓕 (fun p : WithLp 2 (E × D) ↦ f p.fst * g p.snd) ζ = 𝓕 f ζ.fst * 𝓕 g ζ.snd :=
  fourier_prod_smul f g ζ

section LinearIsometryEquiv

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- The Fourier transform of a tensor product read through a linear isometry
`e : Z ≃ WithLp 2 (E × D)`: the transform of `z ↦ f (e z).1 • g (e z).2` is
`ζ ↦ 𝓕 f (e ζ).1 • 𝓕 g (e ζ).2`. -/
theorem fourier_comp_linearIsometryEquiv_prod_smul (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) (f : E → ℂ)
    (g : D → F) (ζ : Z) :
    𝓕 (fun z ↦ f (e z).fst • g (e z).snd) ζ = 𝓕 f (e ζ).fst • 𝓕 g (e ζ).snd :=
  (fourier_comp_linearIsometry e (fun p ↦ f p.fst • g p.snd) ζ).trans (fourier_prod_smul f g _)

/-- The Fourier transform of a scalar tensor product read through a linear isometry
`e : Z ≃ WithLp 2 (E × D)`: the transform of `z ↦ f (e z).1 * g (e z).2` is
`ζ ↦ 𝓕 f (e ζ).1 * 𝓕 g (e ζ).2`. -/
theorem fourier_comp_linearIsometryEquiv_prod_mul (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) (f : E → ℂ)
    (g : D → ℂ) (ζ : Z) :
    𝓕 (fun z ↦ f (e z).fst * g (e z).snd) ζ = 𝓕 f (e ζ).fst * 𝓕 g (e ζ).snd :=
  fourier_comp_linearIsometryEquiv_prod_smul e f g ζ

end LinearIsometryEquiv

/-- The Fourier transform of a tensor with its scalar factor in the second variable is
the tensor of the Fourier transforms. -/
theorem fourier_prod_smul_right (f : E → F) (g : D → ℂ) (ζ : WithLp 2 (E × D)) :
    𝓕 (fun z : WithLp 2 (E × D) ↦ g z.snd • f z.fst) ζ =
      𝓕 g ζ.snd • 𝓕 f ζ.fst := by
  simpa only [Function.comp_def, LinearIsometryEquiv.withLpProdComm_apply, toLp_fst, toLp_snd] using
    (fourier_comp_linearIsometry (LinearIsometryEquiv.withLpProdComm 2 ℝ E D)
      (fun z : WithLp 2 (D × E) ↦ g z.fst • f z.snd) ζ).trans
        (fourier_prod_smul g f _)

/-- The inverse Fourier transform of a tensor with scalar factor in the second variable. -/
theorem fourierInv_prod_smul_right (f : E → F) (g : D → ℂ) (ζ : WithLp 2 (E × D)) :
    𝓕⁻ (fun z : WithLp 2 (E × D) ↦ g z.snd • f z.fst) ζ =
      𝓕⁻ g ζ.snd • 𝓕⁻ f ζ.fst := by
  simpa only [fourierInv_eq_fourier_neg, ← ofLp_fst, ← ofLp_snd, ofLp_neg, Prod.fst_neg,
    Prod.snd_neg] using
    fourier_prod_smul_right f g (-ζ)

section Partial

/-- The partial Fourier transform in the second variable of a function on `WithLp 2 (E × D)`:
`(x, η) ↦ 𝓕 (f (x, ·)) η`. -/
def partialFourierSnd (f : WithLp 2 (E × D) → F) (p : WithLp 2 (E × D)) : F :=
  𝓕 (fun y ↦ f (toLp 2 (p.fst, y))) p.snd

/-- The partial Fourier transform in the first variable of a function on `WithLp 2 (E × D)`:
`(ξ, y) ↦ 𝓕 (f (·, y)) ξ`. -/
def partialFourierFst (f : WithLp 2 (E × D) → F) (p : WithLp 2 (E × D)) : F :=
  𝓕 (fun x ↦ f (toLp 2 (x, p.snd))) p.fst

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem partialFourierSnd_apply (f : WithLp 2 (E × D) → F) (p : WithLp 2 (E × D)) :
    partialFourierSnd f p = 𝓕 (fun y ↦ f (toLp 2 (p.fst, y))) p.snd :=
  (rfl)

omit [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] in
theorem partialFourierFst_apply (f : WithLp 2 (E × D) → F) (p : WithLp 2 (E × D)) :
    partialFourierFst f p = 𝓕 (fun x ↦ f (toLp 2 (x, p.snd))) p.fst :=
  (rfl)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
@[simp]
theorem partialFourierSnd_zero : partialFourierSnd (0 : WithLp 2 (E × D) → F) = 0 := by
  ext p
  simp [partialFourierSnd_apply, fourier_eq]

omit [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] in
@[simp]
theorem partialFourierFst_zero : partialFourierFst (0 : WithLp 2 (E × D) → F) = 0 := by
  ext p
  simp [partialFourierFst_apply, fourier_eq]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem partialFourierSnd_const_smul (c : ℂ) (f : WithLp 2 (E × D) → F) :
    partialFourierSnd (c • f) = c • partialFourierSnd f := by
  ext p
  simp only [partialFourierSnd_apply, fourier_eq, Pi.smul_apply, smul_comm _ c, integral_smul]

omit [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] in
theorem partialFourierFst_const_smul (c : ℂ) (f : WithLp 2 (E × D) → F) :
    partialFourierFst (c • f) = c • partialFourierFst f := by
  ext p
  simp only [partialFourierFst_apply, fourier_eq, Pi.smul_apply, smul_comm _ c, integral_smul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The partial Fourier transform in the second variable is additive at `p = (x, η)` on functions
whose fibres `f (x, ·)` and `g (x, ·)` are integrable. -/
theorem partialFourierSnd_add {f g : WithLp 2 (E × D) → F} {p : WithLp 2 (E × D)}
    (hf : Integrable fun y ↦ f (toLp 2 (p.fst, y)))
    (hg : Integrable fun y ↦ g (toLp 2 (p.fst, y))) :
    partialFourierSnd (f + g) p = partialFourierSnd f p + partialFourierSnd g p := by
  simp only [partialFourierSnd_apply, fourier_eq, Pi.add_apply, smul_add]
  exact integral_add ((fourierIntegral_convergent_iff _).mpr hf)
    ((fourierIntegral_convergent_iff _).mpr hg)

omit [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] in
/-- The partial Fourier transform in the first variable is additive at `p = (ξ, y)` on functions
whose fibres `f (·, y)` and `g (·, y)` are integrable. -/
theorem partialFourierFst_add {f g : WithLp 2 (E × D) → F} {p : WithLp 2 (E × D)}
    (hf : Integrable fun x ↦ f (toLp 2 (x, p.snd)))
    (hg : Integrable fun x ↦ g (toLp 2 (x, p.snd))) :
    partialFourierFst (f + g) p = partialFourierFst f p + partialFourierFst g p := by
  simp only [partialFourierFst_apply, fourier_eq, Pi.add_apply, smul_add]
  exact integral_add ((fourierIntegral_convergent_iff _).mpr hf)
    ((fourierIntegral_convergent_iff _).mpr hg)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The partial Fourier transform in the second variable of `(x, y) ↦ f x • g y` is
`(x, η) ↦ f x • 𝓕 g η`. -/
theorem partialFourierSnd_prod_smul (f : E → ℂ) (g : D → F) (p : WithLp 2 (E × D)) :
    partialFourierSnd (fun q : WithLp 2 (E × D) ↦ f q.fst • g q.snd) p = f p.fst • 𝓕 g p.snd := by
  simp only [partialFourierSnd_apply, toLp_fst, toLp_snd, fourier_eq, smul_comm _ (f p.fst),
    integral_smul]

/-- The Fourier integrand of an integrable function on `WithLp 2 (E × D)`, written on `E × D`,
is integrable for the product measure. -/
private theorem integrable_fourierIntegrand_prod {f : WithLp 2 (E × D) → F} (hf : Integrable f)
    (ζ : WithLp 2 (E × D)) :
    Integrable (fun q : E × D ↦ 𝐞 (-⟪toLp 2 q, ζ⟫) • f (toLp 2 q))
      ((volume : Measure E).prod (volume : Measure D)) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) |>.mpr ((fourierIntegral_convergent_iff ζ).mpr hf)

/-- The Fourier transform on `WithLp 2 (E × D)`, written as an integral over `E × D`. -/
private theorem fourier_eq_integral_prod (f : WithLp 2 (E × D) → F) (ζ : WithLp 2 (E × D)) :
    𝓕 f ζ = ∫ q : E × D, 𝐞 (-⟪toLp 2 q, ζ⟫) • f (toLp 2 q)
      ∂(volume : Measure E).prod (volume : Measure D) := by
  rw [fourier_eq,
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integral_comp',
    ← Measure.volume_eq_prod, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] in
/-- The integrand of `𝓕 f (ξ, η)` at `(x, y)` is `𝐞 (-⟪x, ξ⟫) • (𝐞 (-⟪y, η⟫) • f (x, y))`. -/
private theorem fourierIntegrand_prod_eq (f : WithLp 2 (E × D) → F) (ζ : WithLp 2 (E × D))
    (x : E) (y : D) :
    𝐞 (-⟪toLp 2 (x, y), ζ⟫) • f (toLp 2 (x, y)) =
      𝐞 (-⟪x, ζ.fst⟫) • 𝐞 (-⟪y, ζ.snd⟫) • f (toLp 2 (x, y)) := by
  rw [prod_inner_apply, neg_add, AddChar.map_add_eq_mul, mul_smul, ofLp_fst, ofLp_snd, ofLp_fst,
    ofLp_snd, toLp_fst, toLp_snd]

/-- **Fubini for partial Fourier transforms**: the Fourier transform of an integrable function on
`WithLp 2 (E × D)` is its partial transform in the second variable followed by the partial transform
in the first. -/
theorem fourier_eq_partialFourierFst_partialFourierSnd {f : WithLp 2 (E × D) → F}
    (hf : Integrable f) : 𝓕 f = partialFourierFst (partialFourierSnd f) := by
  ext ζ
  rw [fourier_eq_integral_prod, integral_prod _ (integrable_fourierIntegrand_prod hf ζ)]
  simp only [fourierIntegrand_prod_eq]
  simp only [partialFourierFst_apply, partialFourierSnd_apply, fourier_eq, toLp_fst, toLp_snd,
    Circle.smul_def, integral_smul]

/-- **Fubini for partial Fourier transforms**: the Fourier transform of an integrable function on
`WithLp 2 (E × D)` is its partial transform in the first variable followed by the partial transform
in the second. -/
theorem fourier_eq_partialFourierSnd_partialFourierFst {f : WithLp 2 (E × D) → F}
    (hf : Integrable f) : 𝓕 f = partialFourierSnd (partialFourierFst f) := by
  ext ζ
  rw [fourier_eq_integral_prod, integral_prod_symm _ (integrable_fourierIntegrand_prod hf ζ)]
  simp only [fourierIntegrand_prod_eq]
  simp only [partialFourierFst_apply, partialFourierSnd_apply, fourier_eq, toLp_fst, toLp_snd,
    Circle.smul_def, smul_comm (𝐞 (-⟪_, ζ.fst⟫) : ℂ), integral_smul]

/-- The partial Fourier transforms in the two variables commute on integrable functions. -/
theorem partialFourierFst_partialFourierSnd_comm {f : WithLp 2 (E × D) → F}
    (hf : Integrable f) :
    partialFourierFst (partialFourierSnd f) = partialFourierSnd (partialFourierFst f) := by
  rw [← fourier_eq_partialFourierFst_partialFourierSnd hf,
    fourier_eq_partialFourierSnd_partialFourierFst hf]

/-- For an integrable `C` on `E × D`, the Fourier transform in the first variable at a fixed
frequency `ξ` is integrable as a function of the second variable. -/
theorem integrable_fourier_fst {C : E × D → F} (hC : Integrable C) (ξ : E) :
    Integrable (fun y ↦ 𝓕 (fun x ↦ C (x, y)) ξ) := by
  have h : Integrable (fun q : E × D ↦ 𝐞 (-⟪q.1, ξ⟫) • C q)
      ((volume : Measure E).prod (volume : Measure D)) := by
    rw [Measure.volume_eq_prod] at hC
    exact hC.fourierChar_smul (by fun_prop)
  simpa only [fourier_eq] using h.integral_prod_right

/-- For an integrable `C` on `E × D`, the Fourier transform in the second variable at a fixed
frequency `η` is integrable as a function of the first variable. -/
theorem integrable_fourier_snd {C : E × D → F} (hC : Integrable C) (η : D) :
    Integrable (fun x ↦ 𝓕 (fun y ↦ C (x, y)) η) := by
  have h : Integrable (fun q : E × D ↦ 𝐞 (-⟪q.2, η⟫) • C q)
      ((volume : Measure E).prod (volume : Measure D)) := by
    rw [Measure.volume_eq_prod] at hC
    exact hC.fourierChar_smul (by fun_prop)
  simpa only [fourier_eq] using h.integral_prod_left

private theorem fourier_comp_addEquiv_symm_apply_both {C : E × D → F} (hC : Integrable C)
    (ξ : E) (η : D) :
    (𝓕 (C ∘ WithLp.addEquiv 2 (E × D)) ((WithLp.addEquiv 2 (E × D)).symm (ξ, η)) =
      𝓕 (fun y ↦ 𝓕 (fun x ↦ C (x, y)) ξ) η) ∧
    (𝓕 (C ∘ WithLp.addEquiv 2 (E × D)) ((WithLp.addEquiv 2 (E × D)).symm (ξ, η)) =
      𝓕 (fun x ↦ 𝓕 (fun y ↦ C (x, y)) η) ξ) := by
  simpa only [partialFourierSnd_apply, partialFourierFst_apply, toLp_fst, toLp_snd,
    Function.comp_apply, WithLp.addEquiv_apply, WithLp.addEquiv_symm_apply, ofLp_toLp] using
    And.intro
      (congrFun (fourier_eq_partialFourierSnd_partialFourierFst hC.comp_withLp_addEquiv)
        (toLp 2 (ξ, η)))
      (congrFun (fourier_eq_partialFourierFst_partialFourierSnd hC.comp_withLp_addEquiv)
        (toLp 2 (ξ, η)))

/-- For an integrable `C` on `E × D`, the Fourier transform of `C` transported to the Euclidean
product `WithLp 2 (E × D)`, at `(ξ, η)`, is the iterated transform: in the first variable at `ξ`,
then in the second at `η`. -/
theorem fourier_comp_addEquiv_symm_apply {C : E × D → F} (hC : Integrable C) (ξ : E) (η : D) :
    𝓕 (C ∘ WithLp.addEquiv 2 (E × D)) ((WithLp.addEquiv 2 (E × D)).symm (ξ, η)) =
      𝓕 (fun y ↦ 𝓕 (fun x ↦ C (x, y)) ξ) η :=
  (fourier_comp_addEquiv_symm_apply_both hC ξ η).1

/-- For an integrable `C` on `E × D`, the Fourier transform of `C` transported to the Euclidean
product `WithLp 2 (E × D)`, at `(ξ, η)`, is the iterated transform: in the second variable at `η`,
then in the first at `ξ`. -/
theorem fourier_comp_addEquiv_symm_apply_snd {C : E × D → F} (hC : Integrable C)
    (ξ : E) (η : D) :
    𝓕 (C ∘ WithLp.addEquiv 2 (E × D)) ((WithLp.addEquiv 2 (E × D)).symm (ξ, η)) =
      𝓕 (fun x ↦ 𝓕 (fun y ↦ C (x, y)) η) ξ :=
  (fourier_comp_addEquiv_symm_apply_both hC ξ η).2

/-- For an integrable function and its image under a continuous linear map depending only on
the first frequency, inverse Fourier transformation can be performed in the second variable
before applying the map and transforming in the first variable. -/
theorem fourierInv_prod_fst_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {m : E → X →L[ℂ] Y} {a : WithLp 2 (E × D) → X}
    (ha : Integrable a) (hb : Integrable (fun ξ ↦ m ξ.fst (a ξ))) (x : E) (y : D) :
    𝓕⁻ (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst (a ξ)) (toLp 2 (x, y)) =
      𝓕⁻ (fun ξ ↦ m ξ (𝓕⁻ (fun η ↦ a (toLp 2 (ξ, η))) y)) x := by
  let A : E × D → X := fun z ↦ a (toLp 2 z)
  let B : E × D → Y := fun z ↦ m z.1 (A z)
  have hA : Integrable A := by
    simpa only [A, Measure.volume_eq_prod] using ha.comp_toLp_prod
  have hB : Integrable B := by
    simpa only [B, A, toLp_fst, Measure.volume_eq_prod] using hb.comp_toLp_prod
  -- Fubini gives integrable sections almost everywhere; on these sections the symbol
  -- commutes with the integral.
  have h := Real.fourier_comp_addEquiv_symm_apply_snd hB (-x) (-y)
  have heq : (fun ξ ↦ 𝓕 (fun η ↦ B (ξ, η)) (-y)) =ᵐ[volume]
      fun ξ ↦ m ξ (𝓕 (fun η ↦ A (ξ, η)) (-y)) := by
    filter_upwards [hA.prod_right_ae] with ξ hξ
    exact (m ξ).fourier_comp hξ (-y)
  rw [Real.fourier_congr_ae heq] at h
  simpa only [Real.fourierInv_eq_fourier_neg, B, A, Function.comp_def,
    WithLp.addEquiv_apply, WithLp.addEquiv_symm_apply, toLp_ofLp,
    ← toLp_neg, Prod.neg_mk, ofLp_fst] using h

/-- The partial Fourier transform `(x, η) ↦ 𝓕 (f (x, ·)) η` in the second variable of an almost
everywhere strongly measurable function `f` on `α × D` is almost everywhere strongly measurable for
the product of any measure `μ` on `α` with the volume of `D`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fourier_prod_right {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α × D → F}
    (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable (fun z : α × D ↦ 𝓕 (fun y ↦ f (z.1, y)) z.2) (μ.prod volume) := by
  -- The integrand `((x, η), y) ↦ 𝐞 (-⟪y, η⟫) • f (x, y)` is a.e. strongly measurable: `f` is
  -- pulled back along `((x, η), y) ↦ (x, y)`, and the character is continuous in `(η, y)`.
  have h : AEStronglyMeasurable (fun w : (α × D) × D ↦ (𝐞 (-⟪w.2, w.1.2⟫) : ℂ) • f (w.1.1, w.2))
      ((μ.prod volume).prod volume) :=
    ((continuous_subtypeVal.comp (continuous_fourierChar.comp
      (by fun_prop : Continuous fun w : D × D ↦ -⟪w.2, w.1⟫))).stronglyMeasurable.comp_measurable
      (by fun_prop : Measurable fun w : (α × D) × D ↦ (w.1.2, w.2))).aestronglyMeasurable.smul
      (hf.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id _)))
  simpa only [fourier_eq, Circle.smul_def] using h.integral_prod_right'

/-- The partial Fourier transform `(ξ, y) ↦ 𝓕 (f (·, y)) ξ` in the first variable of an almost
everywhere strongly measurable function `f` on `D × α` is almost everywhere strongly measurable for
the product of the volume of `D` with any s-finite measure `μ` on `α`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fourier_prod_left {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f : D × α → F}
    (hf : AEStronglyMeasurable f (volume.prod μ)) :
    AEStronglyMeasurable (fun z : D × α ↦ 𝓕 (fun x ↦ f (x, z.2)) z.1) (volume.prod μ) :=
  -- Swap the factors, apply the second-variable statement, and swap back.
  ((hf.comp_measurePreserving Measure.measurePreserving_swap).fourier_prod_right
    ).comp_measurePreserving Measure.measurePreserving_swap

/-- At a fixed point `η`, the inverse Fourier transform `y ↦ 𝓕⁻ (f (·, y)) η` in the first variable
of an almost everywhere strongly measurable function `f` on `D × α` is almost everywhere strongly
measurable for any s-finite measure `μ` on `α`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fourierInv_prod_left_apply {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f : D × α → F}
    (hf : AEStronglyMeasurable f (volume.prod μ)) (η : D) :
    AEStronglyMeasurable (fun y ↦ 𝓕⁻ (fun x ↦ f (x, y)) η) μ := by
  -- The integrand `(x, y) ↦ 𝐞 ⟪x, η⟫ • f (x, y)` is a.e. strongly measurable, and integrating it
  -- in `x` keeps it so.
  have h : AEStronglyMeasurable (fun z : D × α ↦ (𝐞 ⟪z.1, η⟫ : ℂ) • f z) (volume.prod μ) :=
    (continuous_subtypeVal.comp (continuous_fourierChar.comp
      (by fun_prop : Continuous fun x : D ↦ ⟪x, η⟫))).aestronglyMeasurable.comp_fst.smul hf
  simpa only [fourierInv_eq, Circle.smul_def, Prod.swap_prod_mk] using
    h.prod_swap.integral_prod_right'

/-- The partial Fourier transform `Real.partialFourierSnd f` in the second variable of an almost
everywhere strongly measurable function `f` on `WithLp 2 (E × D)` is almost everywhere strongly
measurable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.partialFourierSnd
    {f : WithLp 2 (E × D) → F} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (partialFourierSnd f) volume := by
  -- Pull `f` back to `E × D`, take the partial transform there, and push it forward again.
  have hf' : AEStronglyMeasurable (f ∘ toLp 2) ((volume : Measure E).prod (volume : Measure D)) :=
    hf.comp_measurePreserving (volume_preserving_toLp E D)
  have h := hf'.fourier_prod_right.comp_measurePreserving (volume_preserving_ofLp E D)
  rw [funext (partialFourierSnd_apply f)]
  simpa only [Function.comp_def, ofLp_fst, ofLp_snd] using h

/-- The partial Fourier transform `Real.partialFourierFst f` in the first variable of an almost
everywhere strongly measurable function `f` on `WithLp 2 (E × D)` is almost everywhere strongly
measurable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.partialFourierFst
    {f : WithLp 2 (E × D) → F} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (partialFourierFst f) volume := by
  -- Pull `f` back to `E × D`, take the partial transform there, and push it forward again.
  have hf' : AEStronglyMeasurable (f ∘ toLp 2) ((volume : Measure E).prod (volume : Measure D)) :=
    hf.comp_measurePreserving (volume_preserving_toLp E D)
  have h := hf'.fourier_prod_left.comp_measurePreserving (volume_preserving_ofLp E D)
  rw [funext (partialFourierFst_apply f)]
  simpa only [Function.comp_def, ofLp_fst, ofLp_snd] using h

variable [CompleteSpace F]

omit [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] in
/-- The partial Fourier transform in the first variable of `(x, y) ↦ f x • g y` is
`(ξ, y) ↦ 𝓕 f ξ • g y`. -/
theorem partialFourierFst_prod_smul (f : E → ℂ) (g : D → F) (p : WithLp 2 (E × D)) :
    partialFourierFst (fun q : WithLp 2 (E × D) ↦ f q.fst • g q.snd) p = 𝓕 f p.fst • g p.snd := by
  simp only [partialFourierFst_apply, toLp_fst, toLp_snd, fourier_eq, ← smul_assoc,
    integral_smul_const]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **Fourier inversion for the partial transform in the second variable**: if the fibre
`f (x, ·)` through `p = (x, η)` and its Fourier transform are integrable, and the fibre is
continuous at `-η`, then applying the partial transform in the second variable twice reflects that
variable at `p`. -/
theorem partialFourierSnd_partialFourierSnd {f : WithLp 2 (E × D) → F} {p : WithLp 2 (E × D)}
    (hf : Integrable fun y ↦ f (toLp 2 (p.fst, y)))
    (hf' : Integrable (𝓕 fun y ↦ f (toLp 2 (p.fst, y))))
    (hc : ContinuousAt (fun y ↦ f (toLp 2 (p.fst, y))) (-p.snd)) :
    partialFourierSnd (partialFourierSnd f) p = f (toLp 2 (p.fst, -p.snd)) := by
  simp only [partialFourierSnd_apply, toLp_fst, toLp_snd]
  rw [← neg_neg p.snd, ← fourierInv_eq_fourier_neg, neg_neg,
    hf.fourierInv_fourier_eq hf' hc]

omit [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] in
/-- **Fourier inversion for the partial transform in the first variable**: if the fibre
`f (·, y)` through `p = (ξ, y)` and its Fourier transform are integrable, and the fibre is
continuous at `-ξ`, then applying the partial transform in the first variable twice reflects that
variable at `p`. -/
theorem partialFourierFst_partialFourierFst {f : WithLp 2 (E × D) → F} {p : WithLp 2 (E × D)}
    (hf : Integrable fun x ↦ f (toLp 2 (x, p.snd)))
    (hf' : Integrable (𝓕 fun x ↦ f (toLp 2 (x, p.snd))))
    (hc : ContinuousAt (fun x ↦ f (toLp 2 (x, p.snd))) (-p.fst)) :
    partialFourierFst (partialFourierFst f) p = f (toLp 2 (-p.fst, p.snd)) := by
  simp only [partialFourierFst_apply, toLp_fst, toLp_snd]
  rw [← neg_neg p.fst, ← fourierInv_eq_fourier_neg, neg_neg,
    hf.fourierInv_fourier_eq hf' hc]

end Partial

end Real

namespace SchwartzMap

variable {E D Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

open scoped SchwartzMap

/-- The Fourier transform of a Schwartz tensor product read through a linear isometry
`e : Z ≃ WithLp 2 (E × D)` is the tensor product of the Fourier transforms: if
`U z = u (e z).1 * v (e z).2`, then `𝓕 U ζ = 𝓕 u (e ζ).1 * 𝓕 v (e ζ).2`. -/
theorem fourier_apply_eq_mul_of_forall_apply_eq_mul (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D))
    {u : 𝓢(E, ℂ)} {v : 𝓢(D, ℂ)} {U : 𝓢(Z, ℂ)} (hU : ∀ z, U z = u (e z).fst * v (e z).snd)
    (ζ : Z) : 𝓕 U ζ = 𝓕 u (e ζ).fst * 𝓕 v (e ζ).snd := by
  rw [fourier_coe, show (U : Z → ℂ) = _ from funext hU,
    Real.fourier_comp_linearIsometryEquiv_prod_mul, fourier_coe, fourier_coe]

end SchwartzMap
