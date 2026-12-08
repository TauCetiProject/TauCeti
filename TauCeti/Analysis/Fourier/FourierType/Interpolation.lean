/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Duality
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bilinear
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Lowering the Fourier type exponent

Interpolating a Fourier bound with the universal `L¹ → L∞` bound lowers the source
exponent. `TauCeti.FourierBound.of_le` gives the bound `A ^ (p' / a')` for
`1 ≤ a ≤ p`, including the two endpoints. `TauCeti.FourierBound.interpolate_one`
expresses the same estimate in terms of the interpolation parameter.

The argument interpolates the scalar integral pairing of a Fourier transform with a
dual-valued test, using `TauCeti.CompatibleCouple.ComplexMethodSpace.bilin` and the
contractive inclusion `TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`.
The norming integral pairing and self-duality of Fourier type then recover the
vector-valued estimate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 2.4, on interpolation of Fourier type.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Theorem 4.4.1.
-/

public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

open CompatibleCouple

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p q a : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ a)]
  [p.HolderConjugate q] {A : ℝ≥0} {θ : ℝ}

private theorem exists_fourierPairing (h : FourierBound X V p q A) :
    let C := lebesgue ℂ X (volume : Measure V) 1 p
    let D := lebesgue ℂ (StrongDual ℂ X) (volume : Measure V) 1 p
    ∃ B : C.inter →L[ℂ] D.inter →L[ℂ] ℂ,
      (∀ x y, B x y = ∫ ξ, D.interFst y ξ (𝓕 (C.interFst x : V → X) ξ)) ∧
      (∀ x y, ‖B x y‖ ≤ ‖C.interFst x‖ * ‖D.interFst y‖) ∧
      ∀ x y, ‖B x y‖ ≤ (A : ℝ) * (‖C.interSnd x‖ * ‖D.interSnd y‖) := by
  let C := lebesgue ℂ X (volume : Measure V) 1 p
  let D := lebesgue ℂ (StrongDual ℂ X) (volume : Measure V) 1 p
  obtain ⟨U₀, hU₀, hF₀⟩ := fourierBound_iff.1
    (fourierBound_one_top : FourierBound X V 1 ∞ 1)
  obtain ⟨U₁, hU₁, hF₁⟩ := fourierBound_iff.1 h
  let B : C.inter →L[ℂ] D.inter →L[ℂ] ℂ :=
    (bochnerDualMap ℂ X volume ∞ 1).flip.bilinearComp
      (U₀.comp C.interFst) D.interFst
  have hB (x : C.inter) (y : D.inter) :
      B x y = ∫ ξ, D.interFst y ξ (𝓕 (C.interFst x : V → X) ξ) := by
    exact bochnerDualMap_apply_of_ae_eq (.rfl) (hF₀ _ (L1.integrable_coeFn _))
  have hB₁ (x : C.inter) (y : D.inter) :
      B x y = bochnerDualMap ℂ X volume q p (D.interSnd y) (U₁ (C.interSnd x)) := by
    rw [hB, bochnerDualMap_apply]
    have he : (C.interFst x : V → X) =ᵐ[volume] C.interSnd x := by
      simpa only [interFst_apply, interSnd_apply] using mem_lebesgue_inter_iff.1 x.property
    have hey : (D.interFst y : V → StrongDual ℂ X) =ᵐ[volume] D.interSnd y := by
      simpa only [interFst_apply, interSnd_apply] using mem_lebesgue_inter_iff.1 y.property
    have hi : Integrable (C.interSnd x : V → X) := (L1.integrable_coeFn _).congr he
    refine integral_congr_ae ?_
    filter_upwards [hey, hF₁ _ hi] with ξ hξ hF
    rw [hξ, hF, Real.fourier_congr_ae he]
  refine ⟨B, hB, ?_, ?_⟩
  · intro x y
    calc ‖B x y‖ = ‖bochnerDualMap ℂ X volume ∞ 1
          (D.interFst y) (U₀ (C.interFst x))‖ := rfl
      _ ≤ ‖D.interFst y‖ * ‖U₀ (C.interFst x)‖ :=
        (bochnerDualMap ℂ X volume ∞ 1 (D.interFst y)).le_of_opNorm_le
          (norm_bochnerDualMap_apply_le _) _
      _ ≤ ‖C.interFst x‖ * ‖D.interFst y‖ := by
        have hu := U₀.le_of_opNorm_le hU₀ (C.interFst x)
        dsimp at hu
        nlinarith [norm_nonneg (D.interFst y)]
  · intro x y
    calc ‖B x y‖ = ‖bochnerDualMap ℂ X volume q p (D.interSnd y) (U₁ (C.interSnd x))‖ := by rw [hB₁]
      _ ≤ ‖D.interSnd y‖ * ‖U₁ (C.interSnd x)‖ :=
        (bochnerDualMap ℂ X volume q p (D.interSnd y)).le_of_opNorm_le
          (norm_bochnerDualMap_apply_le _) _
      _ ≤ (A : ℝ) * (‖C.interSnd x‖ * ‖D.interSnd y‖) := by
        have hu := U₁.le_of_opNorm_le hU₁ (C.interSnd x)
        nlinarith [norm_nonneg (D.interSnd y)]

private theorem integral_fourier_le (h : FourierBound X V p q A)
    (hθ : θ ∈ Ioo 0 1)
    (ha : a⁻¹ = ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ * p⁻¹)
    (x : (lebesgue ℂ X (volume : Measure V) 1 p).inter)
    (y : (lebesgue ℂ (StrongDual ℂ X) (volume : Measure V) 1 p).inter)
    (hx : MemLp ((lebesgue ℂ X volume 1 p).interFst x) a volume)
    (hy : MemLp ((lebesgue ℂ (StrongDual ℂ X) volume 1 p).interFst y) a volume) :
    ‖∫ ξ, ((lebesgue ℂ (StrongDual ℂ X) volume 1 p).interFst y) ξ
      (𝓕 ((lebesgue ℂ X volume 1 p).interFst x : V → X) ξ)‖ ≤
      (A : ℝ) ^ θ * (eLpNorm ((lebesgue ℂ X volume 1 p).interFst x) a volume).toReal *
        (eLpNorm ((lebesgue ℂ (StrongDual ℂ X) volume 1 p).interFst y) a volume).toReal := by
  let C := lebesgue ℂ X (volume : Measure V) 1 p
  let D := lebesgue ℂ (StrongDual ℂ X) (volume : Measure V) 1 p
  let E := refl ℂ ℂ
  obtain ⟨B, hB, h₀, h₁⟩ := exists_fourierPairing h
  let diag : ℂ →L[ℂ] E.inter :=
    ((ContinuousLinearMap.id ℂ ℂ).prod (ContinuousLinearMap.id ℂ ℂ)).codRestrict E.inter
      (fun z => by simp [E, CompatibleCouple.mem_inter_iff])
  let T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter :=
    (diag.postcomp D.inter).comp B
  have h₀' (x : C.inter) (y : D.inter) :
      ‖E.interFst (T x y)‖ ≤ 1 * (‖C.interFst x‖ * ‖D.interFst y‖) := by
    have hd : E.interFst (T x y) = B x y := by
      rw [interFst_apply]
      rfl
    rw [hd, one_mul]
    exact h₀ x y
  have h₁' (x : C.inter) (y : D.inter) :
      ‖E.interSnd (T x y)‖ ≤ (A : ℝ) * (‖C.interSnd x‖ * ‖D.interSnd y‖) := by
    rw [interSnd_apply]
    exact h₁ x y
  have ht := ComplexMethodSpace.opNorm_bilin_le (T := T) (Ioo_subset_Icc_self hθ)
    zero_le_one A.coe_nonneg h₀' h₁'
  have he := ComplexMethodSpace.bilin_ofInter_ofInter (T := T) (Ioo_subset_Icc_self hθ)
    zero_le_one A.coe_nonneg h₀' h₁' x y
  have hnorm : ‖ComplexMethodSpace.ofInter θ (T x y)‖ = ‖B x y‖ := by
    rw [ComplexMethodSpace.norm_refl, ← norm_refl_sumSpaceEmbed,
      ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ),
      sumSpaceEmbed_fstToSum, refl_embed₀, ContinuousLinearMap.id_apply, interFst_apply]
    rfl
  have ha' : a⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * p⁻¹ := by simpa using ha
  rw [← hB, ← hnorm, ← he]
  calc ‖ComplexMethodSpace.bilin θ T (ComplexMethodSpace.ofInter θ x)
        (ComplexMethodSpace.ofInter θ y)‖ ≤
        (1 ^ (1 - θ) * (A : ℝ) ^ θ) * ‖ComplexMethodSpace.ofInter θ x‖ *
          ‖ComplexMethodSpace.ofInter θ y‖ :=
      ((ComplexMethodSpace.bilin θ T).le_opNorm₂ _ _).trans (by gcongr)
    _ ≤ _ := by
      simp only [Real.one_rpow, one_mul]
      gcongr
      · exact ComplexMethodSpace.norm_ofInter_le_of_memLp hθ ha' x hx
      · exact ComplexMethodSpace.norm_ofInter_le_of_memLp hθ ha' y hy

private theorem integral_fourier_simple_le (h : FourierBound X V p q A)
    (hθ : θ ∈ Ioo 0 1)
    (ha : a⁻¹ = ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ * p⁻¹)
    (g : SimpleFunc V X) (f : SimpleFunc V (StrongDual ℂ X))
    (hg : Integrable g volume) (hf : Integrable f volume) :
    ‖∫ ξ, f ξ (𝓕 (g : V → X) ξ)‖ ≤ (A : ℝ) ^ θ *
      (eLpNorm g a volume).toReal * (eLpNorm f a volume).toReal := by
  obtain ⟨x, hx⟩ := (mem_range_lebesgue_interFst_iff (𝕜 := ℂ) (p₁ := p)).2
    ((SimpleFunc.memLp_of_finite_measure_preimage p
      (SimpleFunc.integrable_iff.1 hg)).ae_eq hg.coeFn_toL1.symm)
  obtain ⟨y, hy⟩ := (mem_range_lebesgue_interFst_iff (𝕜 := ℂ) (p₁ := p)).2
    ((SimpleFunc.memLp_of_finite_measure_preimage p
      (SimpleFunc.integrable_iff.1 hf)).ae_eq hf.coeFn_toL1.symm)
  have hxa : MemLp ((lebesgue ℂ X volume 1 p).interFst x) a volume := by
    rw [hx]
    exact (SimpleFunc.memLp_of_finite_measure_preimage a
      (SimpleFunc.integrable_iff.1 hg)).ae_eq hg.coeFn_toL1.symm
  have hya : MemLp ((lebesgue ℂ (StrongDual ℂ X) volume 1 p).interFst y) a volume := by
    rw [hy]
    exact (SimpleFunc.memLp_of_finite_measure_preimage a
      (SimpleFunc.integrable_iff.1 hf)).ae_eq hf.coeFn_toL1.symm
  have hb := integral_fourier_le h hθ ha x y hxa hya
  rw [hx, hy, eLpNorm_congr_ae hg.coeFn_toL1, eLpNorm_congr_ae hf.coeFn_toL1] at hb
  have he : (∫ ξ, (hf.toL1 f) ξ (𝓕 (hg.toL1 g : V → X) ξ)) =
      ∫ ξ, f ξ (𝓕 (g : V → X) ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toL1] with ξ hξ
    rw [hξ, Real.fourier_congr_ae hg.coeFn_toL1]
  rwa [he] at hb

private theorem simpleFunc_fourier_dual_le (h : FourierBound X V p q A)
    (hθ : θ ∈ Ioo 0 1)
    (ha : a⁻¹ = ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ * p⁻¹)
    {r : ℝ≥0∞} [a.HolderConjugate r]
    (f : SimpleFunc V (StrongDual ℂ X)) (hf : Integrable f volume) :
    eLpNorm (𝓕 (f : V → StrongDual ℂ X)) r volume ≤ (A ^ θ : ℝ≥0) * eLpNorm f a volume := by
  refine hf.continuous_fourier.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := a) fun g hg => ?_
  have hb := integral_fourier_simple_le h hθ ha g f hg hf
  have hself := hf.integral_bilin_fourier_eq hg (ContinuousLinearMap.id ℂ (StrongDual ℂ X))
  simp only [ContinuousLinearMap.id_apply] at hself
  rw [hself]
  have hfa : MemLp f a volume :=
    SimpleFunc.memLp_of_finite_measure_preimage a (SimpleFunc.integrable_iff.1 hf)
  have hga : MemLp g a volume :=
    SimpleFunc.memLp_of_finite_measure_preimage a (SimpleFunc.integrable_iff.1 hg)
  have hb' := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg A.coe_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (Real.rpow_nonneg A.coe_nonneg _),
    ENNReal.ofReal_toReal hga.eLpNorm_ne_top, ENNReal.ofReal_toReal hfa.eLpNorm_ne_top,
    ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal, ofReal_norm] at hb'
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hb'

/-- Interpolating a Fourier bound with `L¹ → L∞` gives the bound `A ^ θ` at
`1 / a = 1 - θ + θ / p` and its conjugate exponent. -/
theorem FourierBound.interpolate_one (h : FourierBound X V p q A)
    (hθ : θ ∈ Ioo 0 1)
    (ha : a⁻¹ = ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ * p⁻¹)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] [a.HolderConjugate r] :
    FourierBound X V a r (A ^ θ) := by
  have ha' : a⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * p⁻¹ := by simpa using ha
  have hatop := (mem_Icc_and_ne_top_of_inv_eq (Fact.out : 1 ≤ p)
    ENNReal.one_ne_top hθ ha').2
  apply FourierBound.of_strongDual hatop
  refine fourierBound_of_forall_eLpNorm_fourier_le hatop fun f hf _ => ?_
  -- The same simple approximants converge in L¹ and have convergent Lᵃ norms.
  obtain ⟨g, hg, hlim, hnorm⟩ :=
    (memLp_one_iff_integrable.2 hf).exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm
      ENNReal.one_ne_top
  have hgi (n : ℕ) : Integrable (g n) volume := memLp_one_iff_integrable.1 (hg n)
  have hF := hf.tendstoUniformly_fourier hgi hlim
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (hgi n).continuous_fourier.aestronglyMeasurable) _
    hf.continuous_fourier.aestronglyMeasurable (.of_forall fun ξ => hF.tendsto_at ξ)).trans ?_
  have hlim' := ENNReal.Tendsto.const_mul (hnorm a) (a := (A ^ θ : ℝ≥0))
    (Or.inr ENNReal.coe_ne_top)
  rw [← hlim'.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n => simpleFunc_fourier_dual_le h hθ ha (g n) (hgi n))

/-- **Lowering the Fourier type exponent.** A Fourier bound `A` at conjugate
exponents `(p, q)` gives the bound `A ^ (q.toReal / r.toReal)` at `(a, r)` whenever
`1 ≤ a ≤ p` and `r` is conjugate to `a`. At `a = 1` the power is zero and the
bound is one. For `p > 1` and `a = p` the original bound is recovered. -/
theorem FourierBound.of_le (h : FourierBound X V p q A) (hap : a ≤ p)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] [a.HolderConjugate r] :
    FourierBound X V a r (A ^ (q.toReal / r.toReal)) := by
  by_cases haone : a = 1
  · subst a
    have hr : r = ∞ := ENNReal.HolderConjugate.unique 1 r ∞
    subst r
    simpa using (fourierBound_one_top : FourierBound X V 1 ∞ 1)
  have ha1 : 1 < a := lt_of_le_of_ne (Fact.out : 1 ≤ a) (Ne.symm haone)
  have hqtop : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2
    (ha1.trans_le hap)).ne
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos
    (ENNReal.HolderConjugate.pos q p).ne' hqtop
  rcases eq_or_lt_of_le hap with rfl | hap
  · have hr : r = q := ENNReal.HolderConjugate.unique a r q
    subst r
    simpa only [div_self hqpos.ne', NNReal.rpow_one] using h
  obtain ⟨θ, hθ, hi⟩ := exists_inv_eq_of_mem_Ioo one_ne_zero ⟨ha1, hap⟩
  have hir := inv_conjExponent_eq_of_inv_eq le_rfl (Fact.out : 1 ≤ p)
    (Ioo_subset_Icc_self hθ) hi
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := a) (q := r),
    ENNReal.HolderConjugate.conjExponent_eq (p := 1) (q := ∞),
    ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)] at hir
  simp only [ENNReal.inv_top, mul_zero, zero_add] at hir
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos
    (ENNReal.HolderConjugate.pos r a).ne'
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt r a).2 ha1).ne
  have hir' := congrArg ENNReal.toReal hir
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hθ.1.le] at hir'
  have hθeq : θ = q.toReal / r.toReal := by
    apply (eq_div_iff hrpos.ne').2
    field_simp [hrpos.ne', hqpos.ne'] at hir'
    nlinarith
  simpa only [hθeq] using h.interpolate_one hθ (by simpa only [inv_one, mul_one] using hi)

end TauCeti
