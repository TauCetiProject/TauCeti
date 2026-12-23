/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct
import TauCeti.Probability.Kernel.Composition.IntegralCompProd

/-!
# Plancherel's inequality at a place

Let `A` be a place (`TauCeti.HermitianPlace`), `ι` a finite type, and `v*w = ∑ i, star vᵢ * wᵢ` the
standard hermitian pairing of `A^ι`, written `star v ⬝ᵥ w`. For a unit `η` and an integrable
`f : A^ι → ℂ`, **Plancherel's inequality**

`∫ |∫ ψ(η · v*w) f(w) dw|² dv ≤ (c_A / mod η) ^ |ι| · ∫ |f|²`

holds (`TauCeti.HermitianPlace.lintegral_enorm_integral_sq_le`), where `c_A` is the Plancherel
constant of the place and `mod η = MeasureTheory.distribHaarChar A η` is the modulus of `η`. No
Fourier inversion is part of the axioms of a place: the inequality is derived from the damping
kernel `G` alone.

The proof damps the integrand. For an integrable weight `W ≥ 0`, expanding the square and
integrating in `v` first writes `∫ W(v) |F(v)|² dv` as `∫∫ f(w) conj f(w') K_W(w - w') dw dw'` with
`K_W(z) = ∫ W(v) ψ(η · v*z) dv`, and Schur's test bounds this by `‖K_W‖₁ · ∫ |f|²`
(`TauCeti.HermitianPlace.lintegral_ofReal_mul_enorm_integral_sq_le`). For the weight
`W(v) = ∏ᵢ G(u vᵢ)`, with `G` the damping kernel of the place and `u` a unit, the change of
variables `v ↦ u v` (`MeasureTheory.integral_comp_smul_eq_inv_distribHaarChar_smul` on `A^ι`,
where `u` scales Haar measure by `(mod u) ^ |ι|`, `MeasureTheory.distribHaarChar_pi`) shows
`‖K_W‖₁ ≤ (c_A / mod η) ^ |ι|` for every `u`. As `u` tends to `0` through units, `W` tends to `1`
pointwise, and Fatou's lemma removes the damping.

More generally, for a matrix `J`, measures `ρ`, `ρ'` and sets `S`, `S'`, the kernel `ψ(ξ · v*Jy)`
*multiplies square norms by at most `C`* from `(S, ρ)` to `(S', ρ')`
(`TauCeti.HermitianPlace.FourierSqNormLe`) if
`∫_{S'} |∫ ψ(ξ · v*Jy) φ(y) dρ(y)|² dρ'(v) ≤ C ∫ |φ|² dρ` for measurable `ρ`-integrable `φ`
vanishing off `S`. Plancherel's inequality is the case of the identity matrix and Haar measure
(`TauCeti.HermitianPlace.fourierSqNormLe_one`).

## Main definitions

* `TauCeti.HermitianPlace.FourierSqNormLe`: bounds for the kernel `ψ(ξ · v*Jy)` on `L²`.

## Main results

* `TauCeti.HermitianPlace.FourierSqNormLe.map`: a bound in coordinates gives one for the image
  measures.
* `TauCeti.HermitianPlace.continuous_integral_ψ_mul`: the transform of a function is continuous.
* `TauCeti.HermitianPlace.lintegral_ofReal_mul_enorm_integral_sq_le`: the damped inequality.
* `TauCeti.HermitianPlace.lintegral_enorm_integral_sq_le`: Plancherel's inequality.
* `TauCeti.HermitianPlace.fourierSqNormLe_one`: Plancherel's inequality as a kernel bound.
* `TauCeti.HermitianPlace.lintegral_lintegral_eNorm_integral_sq_le`: Plancherel's inequality in
  the second of two variables.
* `TauCeti.HermitianPlace.lintegral_lintegral_eNorm_integral_kernel_sq_le`: Plancherel's inequality
  in `w` for the integral of `g(y, w, z)` over the fibre `z ∼ ζ(y, w)` of a kernel, after the
  Cauchy–Schwarz inequality in `z`.
* `TauCeti.HermitianPlace.measurable_lintegral_eNorm_integral_kernel`: measurability of the square
  norm of these partial transforms in the frequency `w'` and a parameter, for a jointly measurable
  integrand.
* `TauCeti.HermitianPlace.eNorm_integral_sq_le_of_measurePreserving`: the Cauchy–Schwarz
  inequality in the first variable of `(μ × dw) ⊗ ζ` for the kernel `ψ(ξ · v*Jy)`, when `v*Jy`
  splits along a measure-preserving chart.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §1.6: Plancherel's theorem on
  locally compact abelian groups.

The damping argument is that of the Lean project grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declaration `New.Floors.Place.plancherel_inequality`
in `src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`; the kernel bounds follow
`New.Floors.Place.FourierSqNormLe` and `New.Floors.Place.FourierSqNormLe.map`
in `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean`.
The partial transforms are adapted from grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, folder `grh`, file
`src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean`:
`TauCeti.HermitianPlace.lintegral_lintegral_eNorm_integral_sq_le`,
`TauCeti.HermitianPlace.lintegral_lintegral_eNorm_integral_kernel_sq_le`,
`TauCeti.HermitianPlace.measurable_lintegral_eNorm_integral_kernel` and
`TauCeti.HermitianPlace.eNorm_integral_sq_le_of_measurePreserving` are
`New.Floors.Place.lintegral_lintegral_fourier_le`,
`New.Floors.Place.lintegral_lintegral_fourier_integral_kernel_le`,
`New.Floors.Place.measurable_lintegral_fourier_integral_kernel` and
`New.Floors.Place.enorm_integral_fourier_sq_le`, with the constant `(c_A / mod η) ^ |ι|` of a place
and types of any universe.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology ComplexConjugate
open scoped ENNReal NNReal

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ι : Type*} [Fintype ι]

/-- The kernel of a real weight is conjugated by `z ↦ -z`. -/
private theorem integral_mul_ψ_neg (η : A) (W : (ι → A) → ℝ) (z : ι → A) :
    ∫ v, (W v : ℂ) * P.ψ (η * (star v ⬝ᵥ -z)) =
      conj (∫ v, (W v : ℂ) * P.ψ (η * (star v ⬝ᵥ z))) := by
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [dotProduct_neg, mul_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, map_mul,
    Complex.conj_ofReal]

/-- The kernel `ψ(ξ · v*Jy)` **multiplies square norms by at most `C`** from `(S, ρ)` to
`(S', ρ')` if `∫_{S'} |∫ ψ(ξ · v*Jy) φ(y) dρ(y)|² dρ'(v) ≤ C · ∫ |φ|² dρ` for every measurable
`ρ`-integrable `φ` vanishing off `S`. -/
def FourierSqNormLe (J : Matrix ι ι A) (ξ : A) (ρ ρ' : Measure (ι → A)) (S S' : Set (ι → A))
    (C : ℝ≥0∞) : Prop :=
  ∀ φ : (ι → A) → ℂ, Measurable φ → Integrable φ ρ → (∀ y ∉ S, φ y = 0) →
    ∫⁻ v in S', ‖∫ y, (P.ψ (ξ * (star v ⬝ᵥ J *ᵥ y)) : ℂ) * φ y ∂ρ‖ₑ ^ 2 ∂ρ' ≤
      C * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂ρ

/-- Unfolding a kernel bound: the kernel `ψ(ξ · v*Jy)` multiplies square norms by at most `C` from
`(S, ρ)` to `(S', ρ')` iff `∫_{S'} |∫ ψ(ξ · v*Jy) φ(y) dρ(y)|² dρ'(v) ≤ C · ∫ |φ|² dρ` for every
measurable `ρ`-integrable `φ` vanishing off `S`. -/
theorem fourierSqNormLe_iff {J : Matrix ι ι A} {ξ : A} {ρ ρ' : Measure (ι → A)}
    {S S' : Set (ι → A)} {C : ℝ≥0∞} :
    P.FourierSqNormLe J ξ ρ ρ' S S' C ↔
      ∀ φ : (ι → A) → ℂ, Measurable φ → Integrable φ ρ → (∀ y ∉ S, φ y = 0) →
        ∫⁻ v in S', ‖∫ y, (P.ψ (ξ * (star v ⬝ᵥ J *ᵥ y)) : ℂ) * φ y ∂ρ‖ₑ ^ 2 ∂ρ' ≤
          C * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂ρ :=
  Iff.rfl

/-- A kernel bound persists for smaller sets and a larger constant. -/
theorem FourierSqNormLe.mono {J : Matrix ι ι A} {ξ : A} {ρ ρ' : Measure (ι → A)}
    {S S' T T' : Set (ι → A)} {C C' : ℝ≥0∞} (h : P.FourierSqNormLe J ξ ρ ρ' S S' C)
    (hT : T ⊆ S) (hT' : T' ⊆ S') (hC : C ≤ C') : P.FourierSqNormLe J ξ ρ ρ' T T' C' :=
  fun φ hφm hφ hφT ↦ (lintegral_mono_set hT').trans <|
    (h φ hφm hφ fun y hy ↦ hφT y fun hyT ↦ hy (hT hyT)).trans (by gcongr)

variable [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A]

/-- The transform `v ↦ ∫ ψ(η · v*w) f(w) dw` of a function `f` on `A^ι` is continuous. -/
theorem continuous_integral_ψ_mul (η : A) (f : (ι → A) → ℂ) :
    Continuous fun v : ι → A ↦ ∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w := by
  simpa only [mul_comm (f _)] using continuous_integral_mul_circle
    (k := fun v w ↦ P.ψ (η * (star v ⬝ᵥ w))) (P.continuous_ψ_mul_dotProduct η) f

/-- The kernel `z ↦ ∫ W(v) ψ(η · v*z) dv` of a weight is continuous. -/
private theorem continuous_integral_mul_ψ (η : A) (W : (ι → A) → ℝ) :
    Continuous fun z : ι → A ↦ ∫ v, (W v : ℂ) * P.ψ (η * (star v ⬝ᵥ z)) :=
  continuous_integral_mul_circle (k := fun z v ↦ P.ψ (η * (star v ⬝ᵥ z)))
    ((P.continuous_ψ_mul_dotProduct η).comp continuous_swap) _

omit [ContinuousStar A] in
/-- A kernel bound in coordinates gives one for the image measures. -/
theorem FourierSqNormLe.map {ι' : Type*} [Fintype ι'] {J : Matrix ι ι A}
    {B : Matrix ι ι' A} {ξ : A} {ρ ρ' : Measure (ι' → A)} {S S' : Set (ι → A)} {C : ℝ≥0∞}
    (hS' : MeasurableSet S')
    (h : P.FourierSqNormLe (Bᴴ * J * B) ξ ρ ρ' ((B *ᵥ ·) ⁻¹' S) ((B *ᵥ ·) ⁻¹' S') C) :
    P.FourierSqNormLe J ξ (ρ.map (B *ᵥ ·)) (ρ'.map (B *ᵥ ·)) S S' C := by
  have hB : Measurable (B *ᵥ · : (ι' → A) → ι → A) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  rw [fourierSqNormLe_iff] at h ⊢
  intro φ hφ hφ_int hφS
  have h_form (v y : ι' → A) :
      star (B *ᵥ v) ⬝ᵥ J *ᵥ B *ᵥ y = star v ⬝ᵥ (Bᴴ * J * B) *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h_int (v : ι' → A) :
      ∫ y, (P.ψ (ξ * (star (B *ᵥ v) ⬝ᵥ J *ᵥ y)) : ℂ) * φ y ∂ρ.map (B *ᵥ ·) =
        ∫ y, (P.ψ (ξ * (star v ⬝ᵥ (Bᴴ * J * B) *ᵥ y)) : ℂ) * φ (B *ᵥ y) ∂ρ := by
    rw [integral_map hB.aemeasurable]
    · simp only [h_form]
    · have h_cont : Continuous fun y : ι → A ↦
          (P.ψ (ξ * (star (B *ᵥ v) ⬝ᵥ J *ᵥ y)) : ℂ) :=
        continuous_subtypeVal.comp <| P.continuous_ψ.comp <| continuous_const.mul <|
          continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
      exact (h_cont.measurable.mul hφ).aestronglyMeasurable
  calc _ ≤ ∫⁻ v in (B *ᵥ ·) ⁻¹' S',
        ‖∫ y, (P.ψ (ξ * (star (B *ᵥ v) ⬝ᵥ J *ᵥ y)) : ℂ) * φ y ∂ρ.map (B *ᵥ ·)‖ₑ ^ 2 ∂ρ' := by
        rw [Measure.restrict_map hB hS']
        exact lintegral_map_le _ hB.aemeasurable
    _ ≤ C * ∫⁻ y, ‖φ (B *ᵥ y)‖ₑ ^ 2 ∂ρ := by
        simp only [h_int]
        exact h (fun y ↦ φ (B *ᵥ y)) (hφ.comp hB) (hφ_int.comp_measurable hB)
          fun y hy ↦ hφS _ hy
    _ = _ := by rw [lintegral_map (by fun_prop) hB]

variable [(volume : Measure A).IsAddHaarMeasure]

/-- Expanding the square and integrating in `v` first: `∫ W(v) |F(v)|² dv` is
`∫∫ f(w) conj f(w') K_W(w - w') dw dw'`. -/
private theorem integral_mul_mul_conj_eq (η : A) {W : (ι → A) → ℝ} (hW : Integrable W)
    {f : (ι → A) → ℂ} (hf : Integrable f) :
    ∫ v, (W v : ℂ) * ((∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w) *
        conj (∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w)) =
      ∫ p : (ι → A) × (ι → A),
        f p.1 * conj (f p.2) * ∫ v, (W v : ℂ) * P.ψ (η * (star v ⬝ᵥ (p.1 - p.2))) := by
  set e : (ι → A) → (ι → A) → ℂ := fun v w ↦ P.ψ (η * (star v ⬝ᵥ w))
  have he : Continuous (Function.uncurry e) := P.continuous_ψ_mul_dotProduct η
  have hFF (v : ι → A) : (∫ w, e v w * f w) * conj (∫ w, e v w * f w) =
      ∫ p : (ι → A) × (ι → A), e v p.1 * f p.1 * conj (e v p.2 * f p.2) := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun w ↦ e v w * f w) (fun w ↦ conj (e v w * f w)), integral_conj]
  have he' (g : (ι → A) × ((ι → A) × (ι → A)) → (ι → A) × (ι → A)) (hg : Continuous g) :
      AEStronglyMeasurable (fun q ↦ e (g q).1 (g q).2) (volume.prod volume) :=
    (he.comp hg).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun v (p : (ι → A) × (ι → A)) ↦
      (W v : ℂ) * (e v p.1 * f p.1 * conj (e v p.2 * f p.2))) (volume.prod volume) := by
    refine (hW.norm.mul_prod (hf.norm.mul_prod hf.norm)).mono' ?_ (Eventually.of_forall fun q ↦ ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hW.aestronglyMeasurable).comp_fst.mul
        (((he' (fun q ↦ (q.1, q.2.1)) (by fun_prop)).mul
          hf.aestronglyMeasurable.comp_fst.comp_snd).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable
          ((he' (fun q ↦ (q.1, q.2.2)) (by fun_prop)).mul
            hf.aestronglyMeasurable.comp_snd.comp_snd)))
    · obtain ⟨v, w, w'⟩ := q
      refine le_of_eq ?_
      simp only [Function.uncurry_apply_pair, norm_mul, RCLike.norm_conj, Complex.norm_real, e,
        Circle.norm_coe]
      ring
  calc ∫ v, (W v : ℂ) * ((∫ w, e v w * f w) * conj (∫ w, e v w * f w))
      = ∫ v, ∫ p : (ι → A) × (ι → A),
          (W v : ℂ) * (e v p.1 * f p.1 * conj (e v p.2 * f p.2)) := by
        simp_rw [hFF, integral_const_mul]
    _ = ∫ p : (ι → A) × (ι → A), ∫ v,
          (W v : ℂ) * (e v p.1 * f p.1 * conj (e v p.2 * f p.2)) :=
        integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        simp only [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        beta_reduce
        rw [← P.ψ_mul_dotProduct_mul_conj, map_mul]
        ring

/-- **Damped Plancherel inequality.** For an integrable weight `W ≥ 0` on `A^ι` and an
integrable `f`, `∫ W(v) |∫ ψ(η · v*w) f(w) dw|² dv ≤ ‖K_W‖₁ ∫ |f|²`, where
`K_W(z) = ∫ W(v) ψ(η · v*z) dv`. -/
theorem lintegral_ofReal_mul_enorm_integral_sq_le (η : A) {W : (ι → A) → ℝ}
    (hW0 : ∀ v, 0 ≤ W v) (hW : Integrable W) {f : (ι → A) → ℂ} (hf : Integrable f) :
    ∫⁻ v, ENNReal.ofReal (W v) * ‖∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w‖ₑ ^ 2 ≤
      (∫⁻ z, ‖∫ v, (W v : ℂ) * P.ψ (η * (star v ⬝ᵥ z))‖ₑ) * ∫⁻ w, ‖f w‖ₑ ^ 2 := by
  set F : (ι → A) → ℂ := fun v ↦ ∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w
  set K : (ι → A) → ℂ := fun z ↦ ∫ v, (W v : ℂ) * P.ψ (η * (star v ⬝ᵥ z))
  have hF_le (v : ι → A) : ‖F v‖ ≤ ∫ w, ‖f w‖ :=
    (norm_integral_le_integral_norm _).trans_eq (by simp)
  -- The left side is the norm of the complex integral `∫ W F conj F`.
  have hint : Integrable fun v ↦ W v * ‖F v‖ ^ 2 := by
    refine (hW.mul_const ((∫ w, ‖f w‖) ^ 2)).mono' (hW.aestronglyMeasurable.mul
      ((P.continuous_integral_ψ_mul η f).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 v) (by positivity))]
    gcongr
    exacts [hW0 v, hF_le v]
  have hreal : ∫ v, (W v : ℂ) * (F v * conj (F v)) = ((∫ v, W v * ‖F v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [RCLike.mul_conj])
  have h1 : ∫⁻ v, ENNReal.ofReal (W v) * ‖F v‖ₑ ^ 2 = ‖∫ v, (W v : ℂ) * (F v * conj (F v))‖ₑ := by
    rw [hreal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun v ↦ by
      have := hW0 v; positivity), ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun v ↦ by have := hW0 v; positivity)]
    refine lintegral_congr fun v ↦ ?_
    rw [ENNReal.ofReal_mul (hW0 v), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- Fubini, then Schur's test for the symmetric kernel `‖K (x - y)‖`.
  have hK : Continuous K := P.continuous_integral_mul_ψ η W
  have hfm : AEMeasurable (fun x ↦ ‖f x‖ₑ) := hf.aestronglyMeasurable.eNorm
  calc ∫⁻ v, ENNReal.ofReal (W v) * ‖F v‖ₑ ^ 2
      = ‖∫ p : (ι → A) × (ι → A), f p.1 * conj (f p.2) * K (p.1 - p.2)‖ₑ := by
        rw [h1, P.integral_mul_mul_conj_eq η hW hf]
    _ ≤ ∫⁻ p : (ι → A) × (ι → A), ‖f p.1‖ₑ * (‖K (p.1 - p.2)‖ₑ * ‖f p.2‖ₑ) := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun p ↦ ?_))
        rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
        ring
    _ = ∫⁻ x, ∫⁻ y, ‖f x‖ₑ * (‖K (x - y)‖ₑ * ‖f y‖ₑ) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ ?_]
        have hk : AEMeasurable (fun p : (ι → A) × (ι → A) ↦ ‖K (p.1 - p.2)‖ₑ)
            (volume.prod volume) := (hK.comp continuous_sub).eNorm.measurable.aemeasurable
        exact hfm.comp_fst.mul (hk.mul hfm.comp_snd)
    _ ≤ (∫⁻ z, ‖K z‖ₑ) * ∫⁻ w, ‖f w‖ₑ ^ 2 := by
        refine lintegral_lintegral_mul_sub_mul_le hK.eNorm.measurable (fun z ↦ ?_) hfm
        -- `K (-z) = conj (K z)`, so the two have the same norm
        simpa only [K, RCLike.eNorm_conj] using congrArg (‖·‖ₑ) (P.integral_mul_ψ_neg η W z)

/-- The transform `z ↦ ∫ ∏ᵢ G(vᵢ) ψ(v*z) dv` of a product of damping kernels has `L¹` norm at most
`c ^ |ι|` when the transform of `G` has `L¹` norm at most `c`. -/
private theorem lintegral_enorm_integral_prod_mul_ψ_le {G : A → ℝ} {c : ℝ≥0∞}
    (hG : ∫⁻ w, ‖∫ v, (G v : ℂ) * P.ψ (star v * w)‖ₑ ≤ c) :
    ∫⁻ z : ι → A, ‖∫ v, ((∏ i, G (v i) : ℝ) : ℂ) * P.ψ (star v ⬝ᵥ z)‖ₑ ≤ c ^ Fintype.card ι := by
  set Ghat : A → ℂ := fun w ↦ ∫ v, (G v : ℂ) * P.ψ (star v * w)
  have hGhat : Continuous Ghat := continuous_integral_mul_circle (k := fun w v ↦ P.ψ (star v * w))
    (continuous_subtypeVal.comp (P.continuous_ψ.comp
      ((continuous_star.comp continuous_snd).mul continuous_fst))) _
  have hprod (z : ι → A) :
      ∫ v, ((∏ i, G (v i) : ℝ) : ℂ) * P.ψ (star v ⬝ᵥ z) = ∏ i, Ghat (z i) := by
    rw [← integral_fintype_prod_volume_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hcoe (g : ι → Circle) : ((∏ i, g i : Circle) : ℂ) = ∏ i, (g i : ℂ) :=
      map_prod Circle.coeHom g _
    simp [dotProduct, AddChar.map_sum_eq_prod, hcoe, Finset.prod_mul_distrib]
  calc ∫⁻ z : ι → A, ‖∫ v, ((∏ i, G (v i) : ℝ) : ℂ) * P.ψ (star v ⬝ᵥ z)‖ₑ
      = ∫⁻ z : ι → A, ∏ i, ‖Ghat (z i)‖ₑ := by
        refine lintegral_congr fun z ↦ ?_
        simp only [hprod, eNorm_eq_nnNorm, nnNorm_prod, ENNReal.ofNNReal_finsetProd]
    _ = ∏ _i : ι, ∫⁻ w, ‖Ghat w‖ₑ :=
        TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ volume) fun _ ↦ hGhat.eNorm.measurable
    _ ≤ c ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ]
        exact pow_le_pow_left hG _

/-- Damping by `v ↦ u • v` for a unit `u` leaves the `L¹` norm of the transform unchanged, and a
unit frequency `η` divides it by `mod η ^ |ι|`. -/
private theorem lintegral_enorm_integral_comp_smul_mul_ψ (η u : Aˣ) (D : (ι → A) → ℂ) :
    ∫⁻ z, ‖∫ v, D ((u : A) • v) * P.ψ (η * (star v ⬝ᵥ z))‖ₑ =
      ((distribHaarChar A η)⁻¹ ^ Fintype.card ι : ℝ≥0) *
        ∫⁻ z, ‖∫ v, D v * P.ψ (star v ⬝ᵥ z)‖ₑ := by
  set a : Aˣ := η * star u⁻¹
  have hpt (z : ι → A) : ∫ v, D ((u : A) • v) * P.ψ (η * (star v ⬝ᵥ z)) =
      (distribHaarChar (ι → A) u)⁻¹ • ∫ v, D v * P.ψ (star v ⬝ᵥ ((a : A) • z)) := by
    rw [NNReal.smul_def, NNReal.coe_inv, ← integral_comp_smul_eq_inv_distribHaarChar_smul volume]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have : star ((u : A) • v) ⬝ᵥ ((a : A) • z) = η * (star v ⬝ᵥ z) := by
      simp only [a, star_smul, smul_dotProduct, dotProduct_smul, Units.val_mul, Units.coe_star,
        smul_eq_mul]
      rw [← mul_assoc, mul_assoc (η : A), ← star_mul, Units.mul_inv, star_one, mul_one]
    beta_reduce
    rw [Units.smul_def, this]
  -- The change of variables `z ↦ a • z` in the outer integral.
  have he : MeasurableEmbedding (a • · : (ι → A) → (ι → A)) :=
    (Homeomorph.smul a).measurableEmbedding
  have hl := he.lintegral_map (μ := volume) fun z ↦ ‖∫ v, D v * P.ψ (star v ⬝ᵥ z)‖ₑ
  rw [Measure.map_smul_eq_inv_distribHaarChar_smul, lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul] at hl
  beta_reduce at hl
  have hc : (distribHaarChar (ι → A) u)⁻¹ * (distribHaarChar (ι → A) a)⁻¹ =
      (distribHaarChar A η)⁻¹ ^ Fintype.card ι := by
    simp [a, mul_pow, distribHaarChar_pos.ne']
  simp_rw [hpt, NNReal.smul_def, eNorm_smul, NNReal.eNorm_eq, ← Units.smul_def a]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← hl, ← mul_assoc, ← ENNReal.coe_mul, hc]

/-- **Plancherel's inequality** at a place: for a unit `η` and an integrable function `f` on
`A^ι`, `∫ |∫ ψ(η · v*w) f(w) dw|² dv ≤ (c_A / mod η) ^ |ι| · ∫ |f|²`, where
`v*w = ∑ᵢ star vᵢ * wᵢ` and
`c_A` is the Plancherel constant of the place. -/
theorem lintegral_enorm_integral_sq_le (η : Aˣ) {f : (ι → A) → ℂ} (hf : Integrable f) :
    ∫⁻ v, ‖∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w‖ₑ ^ 2 ≤
      (P.plancherelConst / distribHaarChar A η) ^ Fintype.card ι * ∫⁻ w, ‖f w‖ₑ ^ 2 := by
  obtain ⟨G, hGc, hGi, hG0, hG1, hG⟩ := P.exists_damping_kernel
  obtain ⟨u, hu⟩ := P.exists_seq_units_tendsto_zero
  set F : (ι → A) → ℂ := fun v ↦ ∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * f w
  set D : (ι → A) → ℝ := fun v ↦ ∏ i, G (v i)
  have hD : Integrable D := Integrable.fintype_prod fun _ ↦ hGi
  have hDc : Continuous D := continuous_finsetProd _ fun i _ ↦ hGc.comp (continuous_apply i)
  -- The damped weights `v ↦ D (u n • v)`.
  have hW (n : ℕ) : Integrable fun v ↦ D ((u n : A) • v) := by
    have he : MeasurableEmbedding (u n • · : (ι → A) → (ι → A)) :=
      (Homeomorph.smul (u n)).measurableEmbedding
    refine (he.integrable_map_iff (g := D)).mp ?_
    rw [Measure.map_smul_eq_inv_distribHaarChar_smul]
    exact hD.smul_measure_nnreal
  have hbound (n : ℕ) : ∫⁻ v, ENNReal.ofReal (D ((u n : A) • v)) * ‖F v‖ₑ ^ 2 ≤
      (P.plancherelConst / distribHaarChar A η) ^ Fintype.card ι * ∫⁻ w, ‖f w‖ₑ ^ 2 := by
    refine (P.lintegral_ofReal_mul_enorm_integral_sq_le η
      (fun v ↦ Finset.prod_nonneg fun i _ ↦ hG0 _) (hW n) hf).trans (mul_le_mul_left ?_ _)
    have := P.lintegral_enorm_integral_comp_smul_mul_ψ η (u n) (fun v ↦ (D v : ℂ))
    simp only [D] at this ⊢
    rw [this, div_eq_mul_inv, mul_pow, mul_comm, ENNReal.coe_pow,
      ENNReal.coe_inv distribHaarChar_pos.ne']
    exact mul_le_mul_left (P.lintegral_enorm_integral_prod_mul_ψ_le hG) _
  -- As `u n → 0`, the weights tend to `D 0 = 1`, and Fatou's lemma removes them.
  have hlim (v : ι → A) : Tendsto (fun n ↦ ENNReal.ofReal (D ((u n : A) • v)) * ‖F v‖ₑ ^ 2)
      atTop (𝓝 (‖F v‖ₑ ^ 2)) := by
    have h0 : Tendsto (fun n ↦ D ((u n : A) • v)) atTop (𝓝 1) := by
      have := (hDc.tendsto 0).comp ((hu.smul_const v).trans (by rw [zero_smul]))
      simpa [D, hG1, Function.comp_def] using this
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0) (Or.inl (by simp))
  have hmeas (n : ℕ) : AEMeasurable fun v ↦ ENNReal.ofReal (D ((u n : A) • v)) * ‖F v‖ₑ ^ 2 :=
    ((ENNReal.measurable_ofReal.comp (hDc.comp (continuous_const_smul _)).measurable).mul
      ((P.continuous_integral_ψ_mul η f).eNorm.measurable.pow_const 2)).aemeasurable
  calc ∫⁻ v, ‖F v‖ₑ ^ 2
      = ∫⁻ v, liminf (fun n ↦ ENNReal.ofReal (D ((u n : A) • v)) * ‖F v‖ₑ ^ 2) atTop :=
        lintegral_congr fun v ↦ (hlim v).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ v, ENNReal.ofReal (D ((u n : A) • v)) * ‖F v‖ₑ ^ 2) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- Plancherel's inequality as a kernel bound: for a unit `η`, the kernel `ψ(η · v*y)` multiplies
square norms on Haar measure of `A^ι` by at most `(c_A / mod η) ^ |ι|`. -/
theorem fourierSqNormLe_one [DecidableEq ι] (η : Aˣ) :
    P.FourierSqNormLe (1 : Matrix ι ι A) η volume volume Set.univ Set.univ
      ((P.plancherelConst / distribHaarChar A η) ^ Fintype.card ι) :=
  fun _ _ hφ _ ↦ by simpa using P.lintegral_enorm_integral_sq_le η hφ

/-- **Plancherel's inequality in the second of two variables**: for a unit `η` and a measurable
`g` on `Y × A^ι`, the partial transform `(y, v) ↦ ∫ ψ(η · v*w) g(y, w) dw` has square norm at most
`(c_A / mod η) ^ |ι|` times that of `g`. -/
theorem lintegral_lintegral_eNorm_integral_sq_le (η : Aˣ) {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {g : Y × (ι → A) → ℂ} (hg : Measurable g) :
    ∫⁻ v, ∫⁻ y, ‖∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * g (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.plancherelConst / distribHaarChar A η) ^ Fintype.card ι *
        ∫⁻ q, ‖g q‖ₑ ^ 2 ∂μ.prod volume := by
  have hψ : Measurable fun r : ((ι → A) × Y) × (ι → A) ↦ (P.ψ (η * (star r.1.1 ⬝ᵥ r.2)) : ℂ) :=
    (P.continuous_ψ_mul_dotProduct (η : A)).measurable.comp
      (f := fun r : ((ι → A) × Y) × (ι → A) ↦ (r.1.1, r.2)) (by fun_prop)
  have hg' : StronglyMeasurable fun r : ((ι → A) × Y) × (ι → A) ↦
      (P.ψ (η * (star r.1.1 ⬝ᵥ r.2)) : ℂ) * g (r.1.2, r.2) :=
    (hψ.mul (hg.comp (by fun_prop))).stronglyMeasurable
  have h_meas : Measurable fun q : (ι → A) × Y ↦
      ‖∫ w, (P.ψ (η * (star q.1 ⬝ᵥ w)) : ℂ) * g (q.2, w)‖ₑ ^ 2 :=
    (hg'.integral_prod_right' (ν := volume)).measurable.eNorm.pow_const 2
  have hgm : Measurable fun q ↦ ‖g q‖ₑ ^ 2 := hg.eNorm.pow_const 2
  rw [lintegral_lintegral_swap h_meas.aemeasurable, lintegral_prod _ hgm.aemeasurable,
    ← lintegral_const_mul _ hgm.lintegral_prod_right']
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : Integrable fun w ↦ g (y, w)
  · exact P.lintegral_enorm_integral_sq_le η hy
  -- A fibre that is not integrable has transform `0`, as `|ψ| = 1`.
  have h0 (v : ι → A) : ∫ w, (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * g (y, w) = 0 :=
    integral_undef fun hi ↦ hy <| hi.congr'
      (hg.comp (measurable_prodMk_left (x := y))).aestronglyMeasurable
      (.of_forall fun w ↦ by simp)
  simp [h0]

/-! ### Partial transforms of integrals over the fibres of a kernel -/

omit [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A]
  [(volume : Measure A).IsAddHaarMeasure] in
/-- **Cauchy–Schwarz in the first of three variables** for the kernel `ψ(ξ · v*Jy)`. Let `x` carry
`(μ × dw) ⊗ ζ` to `ρ`, let `φ(x(y, w, z))` vanish almost everywhere unless `y ∈ S`, and let
`v*Jx(y, w, z) = b(y) + w'*w + a(y, w, z)`. The square of `|∫ ψ(ξ · v*Jy) φ(y) dρ(y)|` is at most
`μ(S)` times the square norm in `y` of the partial transform at `w'` of the integral of
`ψ(ξ a) φ(x)` over `z`. -/
theorem eNorm_integral_sq_le_of_measurePreserving [SFinite (volume : Measure (ι → A))]
    {κ : Type*} [Fintype κ] {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {ρ : Measure (κ → A)}
    {x : (Y × (ι → A)) × Z → κ → A}
    (h_chart : MeasurePreserving x ((μ.prod volume) ⊗ₘ ζ) ρ) {φ : (κ → A) → ℂ} {S : Set Y}
    (hφS : ∀ᵐ p ∂(μ.prod volume) ⊗ₘ ζ, p.1.1 ∉ S → φ (x p) = 0) {J : Matrix κ κ A} (ξ : A)
    (v : κ → A) (w' : ι → A) {b : Y → A} {a : (Y × (ι → A)) × Z → A}
    (h_phase : ∀ p, star v ⬝ᵥ J *ᵥ x p = b p.1.1 + (star w' ⬝ᵥ p.1.2 + a p)) :
    ‖∫ y, (P.ψ (ξ * (star v ⬝ᵥ J *ᵥ y)) : ℂ) * φ y ∂ρ‖ₑ ^ 2 ≤
      μ S * ∫⁻ y, ‖∫ w, (P.ψ (ξ * (star w' ⬝ᵥ w)) : ℂ) *
        ∫ z, (P.ψ (ξ * a ((y, w), z)) : ℂ) * φ (x ((y, w), z)) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by
  by_cases hm : AEStronglyMeasurable (fun y ↦ (P.ψ (ξ * (star v ⬝ᵥ J *ᵥ y)) : ℂ) * φ y) ρ
  swap
  · simp [integral_undef fun h ↦ hm h.aestronglyMeasurable]
  rw [← h_chart.map_eq] at hm ⊢
  rw [integral_map h_chart.measurable.aemeasurable hm]
  grw [Measure.eNorm_integral_prod_compProd_sq_le (S := S) (hφS.mono fun p hp hpS ↦ by
    simp [hp hpS])]
  simp only [h_phase, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc,
    integral_const_mul, eNorm_mul, Circle.eNorm_coe, one_mul, le_refl]

omit [(volume : Measure A).IsAddHaarMeasure] in
/-- If `(y', p) ↦ F y' p` is jointly measurable, the square norm in `y` of the partial transform at
`w'` of the integral over `z` of `F y'` is measurable in `(y', w')`. -/
theorem measurable_lintegral_eNorm_integral_kernel [SFinite (volume : Measure (ι → A))]
    {Y Y' Z : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace Z]
    {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] (ξ : A) {F : Y' → (Y × (ι → A)) × Z → ℂ}
    (hF : Measurable fun r : Y' × ((Y × (ι → A)) × Z) ↦ F r.1 r.2) :
    Measurable fun q' : Y' × (ι → A) ↦ ∫⁻ y, ‖∫ w, (P.ψ (ξ * (star q'.2 ⬝ᵥ w)) : ℂ) *
      ∫ z, F q'.1 ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ := by
  have hG : Measurable fun r : Y' × (Y × (ι → A)) ↦ ∫ z, F r.1 (r.2, z) ∂ζ r.2 := by
    simpa only [Kernel.prodMkLeft_apply, Function.comp_apply] using
      (StronglyMeasurable.integral_kernel_prod_right' (κ := ζ.prodMkLeft Y')
        (hF.comp (f := fun r : (Y' × (Y × (ι → A))) × Z ↦ (r.1.1, r.1.2, r.2))
          (by fun_prop)).stronglyMeasurable).measurable
  refine Measurable.lintegral_prod_right' (f := fun s : (Y' × (ι → A)) × Y ↦
    ‖∫ w, (P.ψ (ξ * (star s.1.2 ⬝ᵥ w)) : ℂ) * ∫ z, F s.1.1 ((s.2, w), z) ∂ζ (s.2, w)‖ₑ ^ 2)
    (Measurable.pow_const (Measurable.eNorm ?_) 2)
  exact ((((P.continuous_ψ_mul_dotProduct ξ).measurable.comp
    (f := fun r : ((Y' × (ι → A)) × Y) × (ι → A) ↦ (r.1.1.2, r.2)) (by fun_prop)).fun_mul
    (hG.comp (f := fun r : ((Y' × (ι → A)) × Y) × (ι → A) ↦ (r.1.1.1, r.1.2, r.2))
      (by fun_prop))).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **Plancherel's inequality in `w` after Cauchy–Schwarz in `z`.** Let `g` be measurable, let
almost every measure `ζ(y, w)` give mass at most `M` to `V`, and let `g(y, w, z)` vanish almost
everywhere unless `z ∈ V`. The partial transform in `w` of the integral of `g` over `z` has
square norm at most `(c_A / mod ξ)^|ι| · M` times that of `g`. -/
theorem lintegral_lintegral_eNorm_integral_kernel_sq_le {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} [SFinite μ]
    {ζ : Kernel (Y × (ι → A)) Z} [IsSFiniteKernel ζ] {V : Set Z} {M : ℝ≥0∞} (ξ : Aˣ)
    {g : (Y × (ι → A)) × Z → ℂ} (hg : Measurable g)
    (hgV : ∀ᵐ p ∂(μ.prod volume) ⊗ₘ ζ, p.2 ∉ V → g p = 0)
    (hζ : ∀ᵐ q ∂μ.prod volume, ζ q V ≤ M) :
    ∫⁻ w', ∫⁻ y, ‖∫ w, (P.ψ (ξ * (star w' ⬝ᵥ w)) : ℂ) *
        ∫ z, g ((y, w), z) ∂ζ (y, w)‖ₑ ^ 2 ∂μ ≤
      (P.plancherelConst / distribHaarChar A ξ) ^ Fintype.card ι *
        (M * ∫⁻ p, ‖g p‖ₑ ^ 2 ∂(μ.prod volume) ⊗ₘ ζ) := by
  grw [P.lintegral_lintegral_eNorm_integral_sq_le ξ
      hg.stronglyMeasurable.integral_kernel_prod_right'.measurable,
    Measure.lintegral_eNorm_integral_kernel_sq_le (hg.eNorm.pow_const 2) hgV hζ]

end TauCeti.HermitianPlace
