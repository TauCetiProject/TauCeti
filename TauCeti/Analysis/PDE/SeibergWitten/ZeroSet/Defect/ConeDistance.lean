/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.PositiveCone
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold

/-!
# The positivity and the mass of a curvature form with Taubes's coarse estimates

Let `F` be a closed two-form on an almost Hermitian four-manifold with Kähler form `ω`, which
satisfies with the functions `α` and `β` Taubes's coarse estimates at parameter `r ≥ 1`, with
constant `K` (`TauCeti.SeibergWitten.IsCoarselyBounded`). This is the situation of the real
curvature form of a solution of the Seiberg–Witten equations perturbed by `r ω`. This file
proves two consequences which concern `F` as a current.

* **Positivity.** The distance of `F` from the cone of positive `(1,1)`-forms is at most
  `(2 + 7 K) √r` at every point, although `F` itself may have size `r`. The estimates bound
  `|F⁺|` by the `ω`-component of `F` up to a constant. Since `|F⁺|² = ⟨ω, F⟩² / 2 + |F₀|²` for the
  anti-`J`-invariant part `F₀` of `F`, this gives `|F₀|² = O(r)`. Likewise the smallest eigenvalue
  `⟨ω, F⟩ / 2 - |F⁻| / √2` of the Hermitian part of `F` is at least `-3 K √r`.
* **Mass.** The integral of the comass of `F` is at most `(2 + K) E + K (K + 4) Vol(M)`, where `E`
  is the total defect energy `(r / 4) ∫ |1 - |α|² - |β|²|`. So a bound on the defect energy which
  does not depend on `r` bounds the mass of the curvature current independently of `r`.

## Main results

* `TauCeti.SeibergWitten.IsCoarselyBounded.infDist_positiveCone_le`: the distance to the cone.
* `TauCeti.SeibergWitten.IsCoarselyBounded.lintegral_enorm_le`: the `L¹` bound.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Module Set exteriorPower
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-! ### The estimate in an oriented four-space -/

section FourSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [Fact (finrank ℝ U = 4)]
  {o : Orientation ℝ U (Fin 4)} {J : AlmostComplexStructure U} {e : OrthonormalBasis (Fin 4) ℝ U}

/-- **The anti-`J`-invariant part of a two-form is what its self-dual part has beside `ω`**:
`‖D_J² F‖² = 16 ‖F⁺‖² - 8 ⟪ω, F⟫²`, where `-D_J² F / 4` is the anti-`J`-invariant part of `F` and
`F⁺ = (F + ⋆F) / 2`. -/
private theorem norm_lieMap_lieMap_sq_eq (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (hkl : 2 + 2 = finrank ℝ U) (he : e.toBasis.orientation = o) (F : ⋀[ℝ]^2 U) :
    ‖lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap F)‖ ^ 2 =
      16 * ‖(2⁻¹ : ℝ) • (F + o.hodgeStar hkl F)‖ ^ 2 - 8 * ⟪J.kahlerForm, F⟫ ^ 2 := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  set Fp := (2⁻¹ : ℝ) • (F + o.hodgeStar hkl F)
  set Fm := (2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)
  have hF : F = Fp + Fm := by
    simp only [Fp, Fm]
    module
  have hω : ⟪J.kahlerForm, Fp⟫ = ⟪J.kahlerForm, F⟫ := by
    rw [real_inner_smul_right, inner_add_right,
      AlmostComplexStructure.inner_kahlerForm_hodgeStar h₀ h₂ hkl he]
    ring
  have hD : lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap F) =
      (2 * ⟪J.kahlerForm, F⟫) • J.kahlerForm - (4 : ℝ) • Fp := by
    conv_lhs => rw [hF]
    rw [map_add, AlmostComplexStructure.lieMap_of_hodgeStar_eq_neg h₀ h₂ hkl he
      (o.hodgeStar_smul_sub_hodgeStar even_two hkl F), add_zero,
      AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂ hkl he
        (o.hodgeStar_smul_add_hodgeStar even_two hkl F), hω]
  rw [hD, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hω,
    mul_pow, mul_pow, AlmostComplexStructure.norm_kahlerForm_sq_eq_two hJ, Real.norm_eq_abs, sq_abs]
  norm_num
  ring

/-- The arithmetic for the anti-`J`-invariant part: `p` bounds `|F⁺|`, `c = ⟨ω, F⟩ / 2`, and
`w = max (1 - a) 0`. -/
private theorem sq_sub_two_mul_sq_le {r K w p c : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K) (hw₀ : 0 ≤ w)
    (hw₁ : w ≤ 1) (hp₀ : 0 ≤ p) (hc : r / 8 * w - 9 / 8 * K ≤ c)
    (hp : p ≤ r / (4 * √2) * w + K) : p ^ 2 - 2 * c ^ 2 ≤ (2 * (1 + K)) ^ 2 * r := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2' : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2'' : √2 < 1.42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set X := r / (4 * √2) * w with hX
  have hX₀ : 0 ≤ X := by positivity
  have hXw : √2 * (r / 8 * w) = X := by
    rw [hX]
    field_simp
    nlinarith
  have hXr : X ≤ r / 5 := by
    have h₁ : r / (4 * √2) ≤ r / 5 := by gcongr; linarith
    calc X ≤ r / 5 * 1 := mul_le_mul h₁ hw₁ hw₀ (by positivity)
      _ = r / 5 := mul_one _
  -- `√2 c ≥ X - (9 √2 / 8) K`, and `|F⁺| ≤ X + K`.
  have hc' : X - 1.6 * K ≤ √2 * c := by
    have := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 2)
    nlinarith
  have hp₂ : p ^ 2 ≤ (X + K) ^ 2 := by gcongr
  have hcc : 2 * c ^ 2 = (√2 * c) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have key : p ^ 2 - 2 * c ^ 2 ≤ 3 * K * (2 * X + K) := by
    rw [hcc]
    rcases le_total 0 (X - 1.6 * K) with h | h
    · nlinarith [mul_self_le_mul_self h hc', mul_nonneg hK hX₀]
    · nlinarith [sq_nonneg (√2 * c), mul_nonneg hK hX₀]
  nlinarith [mul_nonneg hK hK, mul_nonneg hK (sub_nonneg.2 hr)]

/-- The arithmetic for the Hermitian part: `m` bounds `|F⁻|` and `c = ⟨ω, F⟩ / 2`. -/
private theorem neg_mul_sqrt_le_sub_div_sqrt_two {r K w m c : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hw₁ : w ≤ 1) (hc : r / 8 * w - 9 / 8 * K ≤ c)
    (hm : m ≤ r / (4 * √2) * (1 + K / √r) * w + K) : -(3 * K * √r) ≤ c - m / √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2' : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr₁ : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hrr : √r * √r = r := Real.mul_self_sqrt (by linarith)
  have h : m / √2 ≤ r / 8 * w + K * √r / 8 * w + K := by
    rw [div_le_iff₀ (by positivity)]
    refine hm.trans ?_
    have h₁ : r / (4 * √2) * (1 + K / √r) * w = (r / 8 * w + K * √r / 8 * w) * √2 := by
      have h4 : r / (4 * √2) = r / 8 * √2 := by
        rw [div_eq_iff (by positivity)]
        linear_combination (-r / 2) * h2
      have h5 : r * (K / √r) = K * √r := by
        rw [mul_div_assoc', div_eq_iff (by positivity)]
        linear_combination (-K) * hrr
      rw [h4]
      linear_combination (√2 / 8 * w) * h5
    rw [h₁]
    nlinarith
  have h₃ : K ≤ K * √r := le_mul_of_one_le_right hK hr₁
  have h₂ : K * √r / 8 * w ≤ K * √r / 8 := mul_le_of_le_one_right (by positivity) hw₁
  linarith

/-- **The distance to the cone of positive `(1,1)`-forms, from Taubes's coarse estimates**, in an
oriented four-space with a unitary frame. -/
private theorem infDist_positiveCone_le_mul_sqrt (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
    (hkl : 2 + 2 = finrank ℝ U) (he : e.toBasis.orientation = o) {F : ⋀[ℝ]^2 U} {r K a b : ℝ}
    (hr : 1 ≤ r) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1 + K / r)
    (hc : |⟪J.kahlerForm, F⟫ / 2 - r / 8 * (1 - a + b)| ≤ K)
    (hp : ‖(2⁻¹ : ℝ) • (F + o.hodgeStar hkl F)‖ ≤ r / (4 * √2) * max (1 - a) 0 + K)
    (hm : ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 + K / √r) * max (1 - a) 0 + K) :
    infDist F (J.positiveCone : Set (⋀[ℝ]^2 U)) ≤ (2 + 7 * K) * √r := by
  have hr0 : 0 < r := by linarith
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  set w := max (1 - a) 0
  have hw₁ : w ≤ 1 := max_le (by linarith) zero_le_one
  -- The `ω`-component is at least `r w / 8`, up to a constant.
  have hc' : r / 8 * w - 9 / 8 * K ≤ ⟪J.kahlerForm, F⟫ / 2 := by
    have hrw : r / 8 * w ≤ r / 8 * (1 - a) + K / 8 := by
      have hKr : r / 8 * (K / r) = K / 8 := by field_simp
      have : w ≤ 1 - a + K / r := max_le (by have : 0 ≤ K / r := by positivity
                                             linarith) (by linarith)
      calc r / 8 * w ≤ r / 8 * (1 - a + K / r) := by gcongr
        _ = _ := by rw [mul_add, hKr]
    have hrb : 0 ≤ r / 8 * b := by positivity
    linarith [(abs_le.1 hc).1]
  -- The anti-`J`-invariant part.
  have hD : ‖lieMap 2 J.toLinearMap (lieMap 2 J.toLinearMap F)‖ / 4 ≤ 2 * (1 + K) * √r := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [div_pow, norm_lieMap_lieMap_sq_eq h₀ h₂ hkl he, mul_pow, Real.sq_sqrt hr0.le]
    linarith [sq_sub_two_mul_sq_le hr hK (le_max_right _ _) hw₁ (norm_nonneg _) hc' hp]
  -- The Hermitian part.
  have hB (v : U) : -(3 * K * √r * ‖v‖ ^ 2) ≤ ⟪F, ιMulti ℝ 2 ![v, J v]⟫ := by
    rw [← AlmostComplexStructure.hermitianForm_apply_self]
    have h₁ := (abs_le.1 (AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le
      h₀ h₂ hkl he F v)).1
    nlinarith [mul_le_mul_of_nonneg_right (neg_mul_sqrt_le_sub_div_sqrt_two hr hK hw₁ hc' hm)
      (sq_nonneg ‖v‖)]
  refine (AlmostComplexStructure.infDist_positiveCone_le hJ (by positivity) hB).trans ?_
  have hω : ‖J.kahlerForm‖ ≤ 5 / 3 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [AlmostComplexStructure.norm_kahlerForm_sq_eq_two hJ]
    norm_num
  calc _ ≤ 2 * (1 + K) * √r + 3 * K * √r * (5 / 3) := by gcongr
    _ = _ := by ring

end FourSpace

/-! ### The estimates on a manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
  {hJo : J.IsCompatibleOrientation o} {G G' : Type*} [NormedAddCommGroup G]
  [NormedAddCommGroup G'] {F : SmoothForm I M ℝ 2} {α : M → G} {β : M → G'} {r K : ℝ}

/-- **A coarsely bounded curvature form is within `O(√r)` of the positive `(1,1)`-forms.** Let `F`
satisfy Taubes's coarse estimates at parameter `r ≥ 1` with constant `K ≥ 0`. Then at every point
the distance of `F` from the cone of positive `(1,1)`-forms is at most `(2 + 7 K) √r`. Two-forms are
identified with two-vectors through the metric. -/
theorem IsCoarselyBounded.infDist_positiveCone_le (h : IsCoarselyBounded hJo F α β r K)
    (hr : 1 ≤ r) (hK : 0 ≤ K) (x : M) :
    infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm (F.val x))
      ((J.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) ≤
        (2 + 7 * K) * √r := by
  have hdim := (o.fact_finrank_tangentSpace x).out
  have : Fact (finrank ℝ (TangentSpace I x) = 4) := ⟨hdim⟩
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  have hp := h.sqrt_alternatingFormInner_selfDualPart_le x
  have hm := h.sqrt_alternatingFormInner_antiSelfDualPart_le x
  have hc := h.abs_inner_div_two_sub_le x
  rw [ContinuousAlternatingMap.sqrt_alternatingFormInner_self] at hp hm
  simp only [SmoothForm.coe_antiSelfDualPart, RoughForm.antiSelfDualPart_apply, Pi.smul_apply,
    Pi.sub_apply, RoughForm.hodgeStar_apply, map_smul, map_sub,
    Orientation.alternatingFormEquiv_symm_formHodgeStar] at hm
  simp only [SmoothForm.coe_selfDualPart, RoughForm.selfDualPart_apply, Pi.smul_apply,
    Pi.add_apply, RoughForm.hodgeStar_apply, map_smul, map_add,
    Orientation.alternatingFormEquiv_symm_formHodgeStar] at hp
  rw [alternatingFormInner_apply, J.alternatingFormEquiv_symm_kahlerTwoForm] at hc
  exact infDist_positiveCone_le_mul_sqrt h₀ h₂ hdim.symm he hr hK (sq_nonneg _) (sq_nonneg _)
    (h.norm_sq_add_norm_sq_le x) hc hp hm

/-- **The mass of a coarsely bounded curvature form.** Let `F` satisfy Taubes's coarse estimates at
parameter `r ≥ 1` with constant `K ≥ 0`. Then

`∫ |F| ≤ (2 + K) E + K (K + 4) Vol(M)`

for the comass `|F|` and the total defect energy `E = (r / 4) ∫ |1 - |α|² - |β|²|`. -/
theorem IsCoarselyBounded.lintegral_enorm_le [SigmaCompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (h : IsCoarselyBounded hJo F α β r K) (hr : 1 ≤ r) (hK : 0 ≤ K) :
    ∫⁻ x, ‖F.val x‖ₑ ∂riemannianVolume I M ≤
      ENNReal.ofReal (2 + K) * defectMeasure (riemannianVolume I M) r α β univ +
        ENNReal.ofReal (K * (K + 4)) * riemannianVolume I M univ := by
  set δ : M → ℝ := fun y ↦ r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|
  have hd := h.isCurvatureDensity hr hK
  have hpt (x : M) : ‖F.val x‖ₑ ≤
      ENNReal.ofReal (2 + K) * ENNReal.ofReal (δ x) + ENNReal.ofReal (K * (K + 4)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal
      (ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    have := hd.abs_apply_le x (v 0) (v 1)
    rw [Fin.prod_univ_two]
    rwa [show ![v 0, v 1] = v from FinVec.etaExpand_eq v, mul_assoc, ← Real.norm_eq_abs] at this
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, defectMeasure_apply,
    setLIntegral_univ, lintegral_const_mul _ hd.continuous.measurable.ennreal_ofReal]

end TauCeti.SeibergWitten
