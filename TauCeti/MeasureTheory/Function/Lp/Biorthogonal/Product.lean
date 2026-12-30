/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
public import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Products of biorthogonal systems and of finite coordinate operators

The products `aᵢ(x) cⱼ(y)` of the coordinates of two biorthogonal systems are biorthogonal to the
products of the tests, for the product measure (`TauCeti.BiorthogonalAt.prod`).

The finite coordinate operator of such products
(`TauCeti.finiteBiorthogonalProjection`) acts on `Lᵖ(μ ⊗ ν; E)` as the operator of the second system
in the second variable, followed by the operator of the first system in the first variable
(`TauCeti.coeFn_finiteBiorthogonalProjection_prodMul`). By Fubini's theorem its norm is at most the
product of the norms of the two operators
(`TauCeti.norm_finiteBiorthogonalProjection_prodMul_le`), for every `1 ≤ p ≤ ∞` and s-finite
measures. Biorthogonality is not needed for this bound. For the projection onto double random sums
it gives the square of the norm of the projection onto single random sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4, pp. 29–33, and 7.5.16–7.5.17, pp. 141–142.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω Ω' S S' ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  [MeasurableSpace S'] [RCLike 𝕜]

/-- Products of the coordinates of two biorthogonal systems are biorthogonal to the products of the
tests, on the product measure space. -/
theorem BiorthogonalAt.prod {μ : Measure Ω} {ν : Measure S} [SFinite μ] [SFinite ν] {p : ℝ≥0∞}
    {a b : ι → Ω → 𝕜} {c d : κ → S → 𝕜} (h : BiorthogonalAt a b p μ)
    (h' : BiorthogonalAt c d p ν) :
    BiorthogonalAt (fun (k : ι × κ) (z : Ω × S) ↦ a k.1 z.1 * c k.2 z.2)
      (fun (k : ι × κ) (z : Ω × S) ↦ b k.1 z.1 * d k.2 z.2) p (μ.prod ν) := by
  classical
  have key (k l : ι × κ) : ∫ z, a k.1 z.1 * c k.2 z.2 * conj (b l.1 z.1 * d l.2 z.2) ∂μ.prod ν =
      if k = l then 1 else 0 := by
    calc _ = ∫ z, (a k.1 z.1 * conj (b l.1 z.1)) * (c k.2 z.2 * conj (d l.2 z.2)) ∂μ.prod ν := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [map_mul]
          ring
      _ = _ := by
          rw [integral_prod_mul (fun ω ↦ a k.1 ω * conj (b l.1 ω)) fun s ↦ c k.2 s * conj (d l.2 s),
            h.integral_mul_conj, h'.integral_mul_conj]
          simp only [Prod.ext_iff]
          split_ifs <;> simp_all
  exact ⟨fun k ↦ (h.memLp_left k.1).mul_prod (h'.memLp_left k.2),
    fun k ↦ (h.memLp_right k.1).mul_prod (h'.memLp_right k.2),
    fun k ↦ (key k k).trans (ite_eq_left rfl), fun k l hkl ↦ (key k l).trans (ite_eq_right hkl)⟩

/-- The class of a product coordinate is the product of the classes. -/
@[simp]
theorem BiorthogonalAt.coord_prod {μ : Measure Ω} {ν : Measure S} [SFinite μ] [SFinite ν]
    {p : ℝ≥0∞} {a b : ι → Ω → 𝕜} {c d : κ → S → 𝕜} (h : BiorthogonalAt a b p μ)
    (h' : BiorthogonalAt c d p ν) (k : ι × κ) :
    (h.prod h').coord k = Lp.prodMul (h.coord k.1) (h'.coord k.2) := by
  refine Lp.ext ?_
  filter_upwards [(h.prod h').coeFn_coord k, Lp.coeFn_prodMul (h.coord k.1) (h'.coord k.2),
    ae_of_ae_fst (ν := ν) (h.coeFn_coord k.1), ae_of_ae_snd (μ := μ) (h'.coeFn_coord k.2)]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [Fintype ι] [Fintype κ] {μ : Measure Ω} {μ' : Measure Ω'} {ν : Measure S} {ν' : Measure S'}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p]

/-- The coordinate operator bounds the seminorm of its formula, for every function in `Lᵖ`. -/
private theorem eLpNorm_sum_smul_integral_le (a : ι → Lp 𝕜 p μ') (b : ι → Lp 𝕜 q μ) {f : Ω → E}
    (hf : MemLp f p μ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • ∫ η, conj (b i η) • f η ∂μ) p μ' ≤
      ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ')‖ₑ * eLpNorm f p μ := by
  have h := (finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ').le_opENorm (hf.toLp f)
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_congr_ae (coeFn_finiteBiorthogonalProjection a b _)] at h
  have hm (i : ι) : ∫ η, conj (b i η) • (hf.toLp f) η ∂μ = ∫ η, conj (b i η) • f η ∂μ :=
    integral_congr_ae (hf.coeFn_toLp.mono fun η hη ↦ by simp only [hη])
  simpa only [hm] using h

/-- A coordinate operator acting in the second variable of a function on a product space is bounded
by its norm on functions of that variable. -/
private theorem memLp_and_eLpNorm_sum_smul_integral_snd_le [SFinite μ] [SFinite μ']
    (a : ι → Lp 𝕜 p μ') (b : ι → Lp 𝕜 q μ) {f : S × Ω → E} (hf : MemLp f p (ν.prod μ)) :
    MemLp (fun z : S × Ω' ↦ ∑ i, a i z.2 • ∫ ω, conj (b i ω) • f (z.1, ω) ∂μ) p (ν.prod μ') ∧
      eLpNorm (fun z : S × Ω' ↦ ∑ i, a i z.2 • ∫ ω, conj (b i ω) • f (z.1, ω) ∂μ) p (ν.prod μ') ≤
        ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ')‖ₑ *
          eLpNorm f p (ν.prod μ) := by
  set G : S × Ω' → E := fun z ↦ ∑ i, a i z.2 • ∫ ω, conj (b i ω) • f (z.1, ω) ∂μ
  have hG : AEStronglyMeasurable G (ν.prod μ') :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (Lp.aestronglyMeasurable (a i)).comp_snd.smul
        ((Lp.aestronglyMeasurable (b i)).star.comp_snd.smul
          hf.aestronglyMeasurable).integral_prod_right'.comp_fst
  have hle : eLpNorm G p (ν.prod μ') ≤
      ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ')‖ₑ *
        eLpNorm f p (ν.prod μ) := by
    rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hG, eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable,
      ← eLpNorm_const_mul_ennreal hf.aestronglyMeasurable.eLpNorm_prod_right]
    refine eLpNorm_mono_eNorm_ae hG.eLpNorm_prod_right ?_
    filter_upwards [hf.ae_memLp_prod_right] with s hs
    simpa only [eNorm_eq_self] using eLpNorm_sum_smul_integral_le a b hs
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
    (hle.trans_lt ?_), hle⟩
  have := hf.eLpNorm_ne_top
  finiteness

variable [SFinite μ] [SFinite ν] (a : ι → Lp 𝕜 p μ') (b : ι → Lp 𝕜 q μ) (c : κ → Lp 𝕜 p ν')
  (d : κ → Lp 𝕜 q ν)

/-- **Fubini for coordinate operators.** The coordinate operator of products of coordinates and
tests acts first in the second variable and then in the first one. -/
theorem coeFn_finiteBiorthogonalProjection_prodMul (F : Lp E p (μ.prod ν)) :
    finiteBiorthogonalProjection (fun k : ι × κ ↦ Lp.prodMul (a k.1) (c k.2))
        (fun k : ι × κ ↦ Lp.prodMul (b k.1) (d k.2)) F =ᵐ[μ'.prod ν']
      fun z ↦ ∑ i, a i z.1 • ∫ s, conj (b i s) •
        ∑ j, c j z.2 • ∫ t, conj (d j t) • F (s, t) ∂ν ∂μ := by
  let m (j : κ) (s : Ω) : E := ∫ t, conj (d j t) • F (s, t) ∂ν
  have hint (k : ι × κ) : Integrable
      (fun z : Ω × S ↦ conj (b k.1 z.1 * d k.2 z.2) • F z) (μ.prod ν) :=
    ((Lp.memLp (b k.1)).mul_prod (Lp.memLp (d k.2))).star.integrable_smul (Lp.memLp F)
  have hinner (k : ι × κ) (s : Ω) : ∫ t, conj (b k.1 s * d k.2 t) • F (s, t) ∂ν =
      conj (b k.1 s) • m k.2 s := by
    simp only [m, map_mul, mul_smul, integral_smul]
  -- The moments against the product tests are iterated moments.
  have hmoment (k : ι × κ) : ∫ z, conj (Lp.prodMul (b k.1) (d k.2) z) • F z ∂μ.prod ν =
      ∫ s, conj (b k.1 s) • m k.2 s ∂μ := by
    rw [integral_congr_ae ((Lp.coeFn_prodMul (b k.1) (d k.2)).mono fun z hz ↦
      congrArg (fun w ↦ conj w • F z) hz), integral_prod _ (hint k)]
    simp only [hinner]
  have hbm (i : ι) (j : κ) : Integrable (fun s ↦ conj (b i s) • m j s) μ :=
    (hint (i, j)).integral_prod_left.congr (.of_forall fun s ↦ hinner (i, j) s)
  filter_upwards [coeFn_finiteBiorthogonalProjection
      (fun k : ι × κ ↦ Lp.prodMul (a k.1) (c k.2)) (fun k : ι × κ ↦ Lp.prodMul (b k.1) (d k.2)) F,
    ae_all_iff.2 fun k : ι × κ ↦ Lp.coeFn_prodMul (a k.1) (c k.2)] with z hz hac
  rw [hz, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbm' (j : κ) : Integrable (fun s ↦ c j z.2 • conj (b i s) • m j s) μ :=
    (hbm i j).smul (c j z.2)
  simp only [Finset.smul_sum, smul_comm (conj (b i _)) (c _ z.2)]
  rw [integral_finsetSum _ fun j _ ↦ hbm' j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul, smul_smul]
  exact congrArg₂ (· • ·) (hac (i, j)) (hmoment (i, j))

/-- The norm of the coordinate operator of products of coordinates and tests is at most the product
of the norms of the two coordinate operators, at every exponent, including infinity. -/
theorem norm_finiteBiorthogonalProjection_prodMul_le [SFinite μ'] [SFinite ν'] :
    ‖(finiteBiorthogonalProjection (fun k : ι × κ ↦ Lp.prodMul (a k.1) (c k.2))
        (fun k : ι × κ ↦ Lp.prodMul (b k.1) (d k.2)) :
          Lp E p (μ.prod ν) →L[𝕜] Lp E p (μ'.prod ν'))‖ ≤
      ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ')‖ *
        ‖(finiteBiorthogonalProjection c d : Lp E p ν →L[𝕜] Lp E p ν')‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  obtain ⟨hG, hGle⟩ := memLp_and_eLpNorm_sum_smul_integral_snd_le c d (Lp.memLp F)
  -- Exchange the variables to apply the first operator.
  obtain ⟨hH, hHle⟩ := memLp_and_eLpNorm_sum_smul_integral_snd_le a b
    (hG.comp_measurePreserving Measure.measurePreserving_swap)
  rw [eLpNorm_comp_measurePreserving hG.aestronglyMeasurable
    Measure.measurePreserving_swap] at hHle
  have h : ‖finiteBiorthogonalProjection (fun k : ι × κ ↦ Lp.prodMul (a k.1) (c k.2))
      (fun k : ι × κ ↦ Lp.prodMul (b k.1) (d k.2)) F‖ₑ ≤
      ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ')‖ₑ *
        (‖(finiteBiorthogonalProjection c d : Lp E p ν →L[𝕜] Lp E p ν')‖ₑ * ‖F‖ₑ) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_finiteBiorthogonalProjection_prodMul a b c d F),
      Lp.eNorm_def F]
    refine ((eLpNorm_comp_measurePreserving hH.aestronglyMeasurable
      Measure.measurePreserving_swap).trans_le hHle).trans ?_
    gcongr
  simpa only [ENNReal.toReal_mul, toReal_eNorm, mul_assoc] using
    ENNReal.toReal_mono (by finiteness) h

end TauCeti
