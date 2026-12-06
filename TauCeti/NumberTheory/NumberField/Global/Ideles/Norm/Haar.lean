/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Integrating over the norm fibres of the idele class group

The idele class norm splits the class group into its compact norm-one subgroup and the
positive real numbers. Transporting probability Haar measure on the compact factor and a
Haar measure on the positive reals gives a Haar measure on the class group. It is independent
of the infinite place used for the splitting. This gives the iterated integral over the norm
that is used in Tate's zeta integrals (J. Tate, *Fourier analysis in number fields and Hecke's
zeta-functions*, §4). A unitary character nontrivial on the norm-one group kills the constant
part of a fibre average, so only the fluctuation on that fibre contributes.
-/

public noncomputable section

open MeasureTheory Measure NumberField
open scoped NNReal NumberField

namespace TauCeti.GlobalNumberFields

open IdeleClassGroup

variable {K : Type*} [Field K] [NumberField K]
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]

variable (K) in
/-- The measure on idele classes obtained by multiplying probability Haar measure on the
norm-one group by `ν` on the norm coordinate. For Haar `ν` this is a Haar measure, normalized
relative to `ν`. The construction does not depend on the choice of norm section. -/
def ideleClassHaar (ν : Measure ℝ≥0ˣ) : Measure (IdeleClassGroup (𝓞 K) K) :=
  ((haarProb (normOne K)).prod ν).map
    (normOneProdEquiv (Classical.arbitrary (InfinitePlace K))).symm

variable (K) in
/-- The defining pushforward of the product measure by the chosen norm splitting. -/
theorem ideleClassHaar_def (ν : Measure ℝ≥0ˣ) :
    ideleClassHaar K ν = ((haarProb (normOne K)).prod ν).map
      (normOneProdEquiv (Classical.arbitrary (InfinitePlace K))).symm := by
  rw [ideleClassHaar]

/-- Changing the infinite place translates the compact coordinate in each fibre and so does
not change the product measure on idele classes. -/
theorem _root_.MeasureTheory.Measure.ideleClassHaar_eq_map_prod (ν : Measure ℝ≥0ˣ)
    (w : InfinitePlace K) :
    ideleClassHaar K ν = ((haarProb (normOne K)).prod ν).map (normOneProdEquiv w).symm := by
  by_cases hν : ¬ SFinite ν
  · simp [ideleClassHaar_def, Measure.prod_eq_zero_of_not_sfinite hν]
  have : SFinite ν := not_not.mp hν
  let v : InfinitePlace K := Classical.arbitrary _
  let a (t : ℝ≥0ˣ) : normOne K :=
    ⟨ideleClassNormSection K v t * (ideleClassNormSection K w t)⁻¹, mem_normOne_iff.mpr (by simp)⟩
  have ha : Continuous a :=
    ((ideleClassNormSection K v).continuous.mul
      ((ideleClassNormSection K w).continuous.inv)).subtype_mk _
  have hshift : MeasurePreserving (fun p : normOne K × ℝ≥0ˣ ↦ (p.1 * a p.2, p.2))
      ((haarProb (normOne K)).prod ν) ((haarProb (normOne K)).prod ν) := by
    have h := (MeasurePreserving.id ν).skew_product
      (g := fun t (u : normOne K) ↦ u * a t)
      (continuous_snd.mul (ha.comp continuous_fst)).measurable
      (Filter.Eventually.of_forall fun t ↦
        (measurePreserving_mul_right (haarProb (normOne K)) (a t)).map_eq)
    exact measurePreserving_swap.comp (h.comp measurePreserving_swap)
  have hcomp : (normOneProdEquiv v).symm =
      (normOneProdEquiv w).symm ∘ (fun p : normOne K × ℝ≥0ˣ ↦ (p.1 * a p.2, p.2)) := by
    funext p
    simp only [Function.comp_apply, normOneProdEquiv_symm_apply, Subgroup.coe_mul, a]
    let x : IdeleClassGroup (𝓞 K) K := p.1
    let y := ideleClassNormSection K v p.2
    let z := ideleClassNormSection K w p.2
    exact ((mul_assoc x (y * z⁻¹) z).trans (congrArg (x * ·) (inv_mul_cancel_right y z))).symm
  have hm : Measurable (normOneProdEquiv w).symm := (normOneProdEquiv w).symm.continuous.measurable
  rw [ideleClassHaar_def, hcomp, ← map_map hm hshift.measurable, hshift.map_eq]

/-- A Haar measure in the norm coordinate gives a Haar measure on the idele class group. -/
instance _root_.MeasureTheory.Measure.isHaarMeasure_ideleClassHaar (ν : Measure ℝ≥0ˣ)
    [ν.IsHaarMeasure] :
    (ideleClassHaar K ν).IsHaarMeasure := by
  rw [ideleClassHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

/-- The norm splitting sends the normalized class-group measure to the product of the
compact probability measure and the measure on the norm coordinate. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_normOneProdEquiv (ν : Measure ℝ≥0ˣ)
    (w : InfinitePlace K) :
    MeasurePreserving (normOneProdEquiv w) (ideleClassHaar K ν)
      ((haarProb (normOne K)).prod ν) := by
  have hm : Measurable (normOneProdEquiv w) := (normOneProdEquiv w).continuous.measurable
  have hm' : Measurable (normOneProdEquiv w).symm := (normOneProdEquiv w).symm.continuous.measurable
  exact ⟨hm, by rw [ν.ideleClassHaar_eq_map_prod w, map_map hm hm',
    ContinuousMulEquiv.self_comp_symm, map_id]⟩

/-- With probability normalization on the compact factor, the norm has pushforward `ν`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_ideleClassNorm (ν : Measure ℝ≥0ˣ)
    [SFinite ν] :
    MeasurePreserving (ideleClassNorm (K := K)) (ideleClassHaar K ν) ν := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  simpa only [Function.comp_def, normOneProdEquiv_snd] using
    measurePreserving_snd.comp (ν.measurePreserving_normOneProdEquiv w)

/-- An integrable function of the idele class is integrated by first averaging on each norm
fibre and then integrating in the norm coordinate. -/
theorem _root_.MeasureTheory.Measure.integral_ideleClassHaar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure ℝ≥0ˣ) [SFinite ν] (w : InfinitePlace K)
    {f : IdeleClassGroup (𝓞 K) K → E} (hf : Integrable f (ideleClassHaar K ν)) :
    ∫ c, f c ∂ideleClassHaar K ν =
      ∫ t, ∫ u : normOne K, f (u * ideleClassNormSection K w t) ∂haarProb (normOne K) ∂ν := by
  let e := (normOneProdEquiv w).toHomeomorph.toMeasurableEquiv
  have h := (ν.measurePreserving_normOneProdEquiv w).symm e
  have he (p : normOne K × ℝ≥0ˣ) : e.symm p = p.1 * ideleClassNormSection K w p.2 :=
    normOneProdEquiv_symm_apply w p
  rw [← h.integral_comp e.symm.measurableEmbedding]
  simpa only [Function.comp_apply, he] using
    integral_prod_symm (f ∘ e.symm) ((h.integrable_comp_emb e.symm.measurableEmbedding).mpr hf)

/-- A unitary character nontrivial on the compact norm-one group cancels the constant part of
an average over any coset of that group. Thus a bound on the deviation of `f` from a constant on
that fibre is also a bound on its character-weighted average. -/
theorem _root_.ContinuousMonoidHom.norm_integral_normOne_mul_le_of_bound
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle)
    (hχ : ∃ v : normOne K, χ v ≠ 1) (c : IdeleClassGroup (𝓞 K) K)
    {f : IdeleClassGroup (𝓞 K) K → ℂ} {a : ℂ} {B : ℝ}
    (hB : ∀ᵐ u : normOne K ∂haarProb (normOne K), ‖f (u * c) - a‖ ≤ B) :
    ‖∫ u : normOne K, (χ (u * c) : ℂ) * f (u * c) ∂haarProb (normOne K)‖ ≤ B := by
  let ψ (u : normOne K) : ℂ := χ (u * c)
  by_cases hprod : Integrable (fun u ↦ ψ u * f (u * c)) (haarProb (normOne K))
  case neg =>
    obtain ⟨u, hu⟩ := hB.exists
    have hzero : (∫ u : normOne K, (χ (u * c) : ℂ) * f (u * c) ∂haarProb (normOne K)) = 0 :=
      integral_undef hprod
    rw [hzero, norm_zero]
    exact (norm_nonneg _).trans hu
  have hψ : Continuous ψ := continuous_subtypeVal.comp
    (χ.continuous.comp ((Homeomorph.mulRight c).continuous.comp continuous_subtypeVal))
  have hψnorm (u : normOne K) : ‖ψ u‖ = 1 := Circle.norm_coe _
  have hi : Integrable ψ (haarProb (normOne K)) := hψ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace ψ)
  obtain ⟨v, hv⟩ := hχ
  have hz : ∫ u, ψ u ∂haarProb (normOne K) = 0 := by
    apply integral_eq_zero_of_mul_left_eq_smul (g := v) (c := (χ v : ℂ))
    · exact fun h ↦ hv (Subtype.ext h)
    · intro u
      simp only [ψ, Subgroup.coe_mul, mul_assoc, map_mul, Circle.coe_mul, smul_eq_mul]
  have hconst := hi.mul_const a
  have hcancel : (∫ u, ψ u * (f (u * c) - a) ∂haarProb (normOne K)) =
      ∫ u, ψ u * f (u * c) ∂haarProb (normOne K) := by
    simp only [mul_sub]
    rw [integral_sub hprod hconst, integral_mul_const, hz, zero_mul, sub_zero]
  rw [← hcancel]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := haarProb (normOne K))
      (hB.mono fun u hu ↦ by rwa [norm_mul, hψnorm, one_mul])

end TauCeti.GlobalNumberFields
