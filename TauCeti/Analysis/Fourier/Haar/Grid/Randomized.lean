/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generation-randomized Haar shifts on the line

Independent real signs, one per generation, turn the Haar shift estimate on a fixed dyadic
grid into an estimate using only the upper randomized martingale constant. The same bound
holds for each realization of the nested random dyadic grid. Averaging the grid yields the
corresponding randomized bound for dyadic convolutions with the correlation kernel.
In particular, the even Haar correlation is covered by taking the generator to be the Haar
step. This estimate supplies the smooth frequency factors in Littlewood–Paley estimates.
The unit-interval input is
`unitInterval.rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_haarCoeff_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 and Lemma 5.3.21.
-/

public noncomputable section

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal NNReal unitInterval Convolution

namespace TauCeti

open _root_.TauCeti.unitInterval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {p : ℝ≥0∞}

private theorem rademacherELpNorm_haarShiftGeneration_restrict_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {L : ℝ} (hL : 0 < L) (a : ℝ) (N : ℕ) (q : ℤ) :
    rademacherELpNorm (fun i : Fin N ↦ fun x ↦
      haarShiftGeneration k (fun y ↦ f (L / 2 ^ i.val * y))
        (a / (L / 2 ^ i.val)) (x / (L / 2 ^ i.val))) p
          (volume.restrict (Ico (a + q • L) (a + q • L + L))) ≤
      B * eLpNorm f p (volume.restrict (Ico (a + q • L) (a + q • L + L))) := by
  let D (i : Fin N) (x : ℝ) := haarShiftGeneration k
    (fun y ↦ f (L / 2 ^ i.val * y)) (a / (L / 2 ^ i.val)) (x / (L / 2 ^ i.val))
  have hD (i : Fin N) : StronglyMeasurable (D i) :=
    (stronglyMeasurable_haarShiftGeneration (measurable_of_eq_sum_haarStep hk)
      (hf.aestronglyMeasurable.comp_smul (by positivity : L / 2 ^ i.val ≠ 0))).comp_measurable
        (measurable_const.prodMk (measurable_id.div_const _))
  let F (x : ℝ) := eLpNorm (fun ε : Fin N → ℤˣ ↦ ∑ i, ε i • D i x) p (uniformOn univ)
  have hF : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_sum_units_smul_prod D volume
      (fun i ↦ (hD i).aestronglyMeasurable)).eLpNorm_prod_left
  let b := a + q • L
  let φ : I → ℝ := fun s ↦ b + L * (s : ℝ)
  have hφe : MeasurableEmbedding φ := measurableEmbedding_unitInterval_add_mul b hL
  have hν := map_volume_unitInterval_add_mul (b := b) hL
  let C : ℝ≥0∞ := ENNReal.ofReal L⁻¹
  have hg : MemLp (f ∘ φ) p volume := by
    rw [← hφe.memLp_map_measure_iff, hν]
    exact (hf.restrict _).smul_measure ENNReal.ofReal_ne_top
  have htransport {g : ℝ → X} (hgm : AEStronglyMeasurable g volume) :
      eLpNorm (g ∘ φ) p volume =
        C ^ (1 / p).toReal * eLpNorm g p (volume.restrict (Ico b (b + L))) := by
    rw [← hφe.eLpNorm_map_measure, hν, eLpNorm_smul_measure_of_ne_top hp_top _ _ hgm.restrict,
      smul_eq_mul]
  have hshift (i : Fin N) : (D i ∘ φ) =ᵐ[volume] fun s ↦
      ∑ J ∈ Finset.Ico (2 ^ i.val) (2 ^ (i.val + 1)), haarBlockGenerator d
        (fun j ↦ c (j % 2 ^ d)) (J - 1) s • haarCoeff (f ∘ φ) J :=
    haarShiftGeneration_comp_unitInterval_ae hk hL a q i.val (hg.integrable hp)
  have hblock := unitInterval.rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_haarCoeff_le N
    (τ := fun i ↦ 2 ^ i) (pow_right_monotone one_le_two) (by positivity)
    (fun i ↦ by rw [pow_succ]; omega)
    (r := d) (a := fun j ↦ c (j % 2 ^ d))
    (fun j _ ↦ hc _ (Nat.mod_lt _ (by positivity))) hB hp hp_top hg
  rw [← rademacherELpNorm_congr_ae _ p volume hshift,
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
      (fun i ↦ (hD i).aestronglyMeasurable.comp_measurable hφe.measurable)] at hblock
  have hFt : eLpNorm (fun s : I ↦ eLpNorm (fun ε : Fin N → ℤˣ ↦
      ∑ i, ε i • D i (φ s)) p (uniformOn univ)) p volume =
      C ^ (1 / p).toReal * eLpNorm F p (volume.restrict (Ico b (b + L))) := by
    calc
      _ = eLpNorm (F ∘ φ) p volume := rfl
      _ = _ := by
        rw [← hφe.eLpNorm_map_measure, hν,
          eLpNorm_smul_measure_of_ne_top hp_top _ _ hF.restrict, smul_eq_mul]
  rw [htransport hf.aestronglyMeasurable] at hblock
  simp only [Function.comp_def] at hblock
  rw [hFt, mul_left_comm] at hblock
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
    (fun i ↦ (hD i).aestronglyMeasurable.restrict)]
  exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).1 hblock
/-- Randomizing once per generation of a fixed dyadic grid of the line costs only the
upper real-sign randomized martingale constant, uniformly in the grid and its depth. -/
theorem rademacherELpNorm_haarShiftGeneration_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {L : ℝ} (hL : 0 < L) (a : ℝ) (N : ℕ) :
    rademacherELpNorm (fun i : Fin N ↦ fun x ↦
      haarShiftGeneration k (fun y ↦ f (L / 2 ^ i.val * y))
        (a / (L / 2 ^ i.val)) (x / (L / 2 ^ i.val))) p volume ≤
      B * eLpNorm f p volume := by
  have hD (i : Fin N) : StronglyMeasurable (fun x ↦ haarShiftGeneration k
      (fun y ↦ f (L / 2 ^ i.val * y)) (a / (L / 2 ^ i.val)) (x / (L / 2 ^ i.val))) :=
    (stronglyMeasurable_haarShiftGeneration (measurable_of_eq_sum_haarStep hk)
      (hf.aestronglyMeasurable.comp_smul (by positivity : L / 2 ^ i.val ≠ 0))).comp_measurable
        (measurable_const.prodMk (measurable_id.div_const _))
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
    (fun i ↦ (hD i).aestronglyMeasurable), volume_eq_sum_restrict_Ico_add_zsmul a hL]
  apply eLpNorm_sum_measure_le_mul_of_forall_le
  intro q
  have h := rademacherELpNorm_haarShiftGeneration_restrict_le hk hc hB hp hp_top hf hL a N q
  rwa [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
    (fun i ↦ (hD i).aestronglyMeasurable.restrict)] at h

/-- The upper randomized martingale bound controls the generation-randomized Haar shift
on every realization of a nested random dyadic grid, with arbitrary positive base scale. -/
theorem rademacherELpNorm_randomHaarShiftGeneration_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) (T : ℤ) (N : ℕ) :
    rademacherELpNorm (fun i : Fin N ↦ randomHaarShiftGeneration k f r (T - i.val) ω)
      p volume ≤ B * eLpNorm f p volume := by
  have heq (i : Fin N) : randomHaarShiftGeneration k f r (T - i.val) ω =
      fun x ↦ haarShiftGeneration k (fun y ↦ f ((2 : ℝ) ^ T * r / 2 ^ i.val * y))
        (r * randomDyadicOffset ω T / ((2 : ℝ) ^ T * r / 2 ^ i.val))
        (x / ((2 : ℝ) ^ T * r / 2 ^ i.val)) :=
    funext (randomHaarShiftGeneration_eq_haarShiftGeneration k f hr ω T i.val)
  simp_rw [heq]
  exact rademacherELpNorm_haarShiftGeneration_le hk hc hB hp hp_top hf (by positivity) _ N

/-- Averaging nested grids preserves a uniform generation-randomized bound, for any finite
selection of scales. The independent real signs randomize scales, rather than grid digits. -/
theorem rademacherELpNorm_dyadic_convolution_le_of_randomHaarShiftGeneration_bound
    {M r : ℝ} (hr : 0 < r) (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : support k ⊆ Ico 0 1) {f : ℝ → X} (hf : LocallyIntegrable f)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {N : ℕ} (j : Fin N → ℤ) {C : ℝ≥0∞}
    (hC : ∀ᵐ ω ∂randomDyadicGridLaw,
      rademacherELpNorm (fun i ↦ randomHaarShiftGeneration k f r (j i) ω) p volume ≤ C) :
    rademacherELpNorm (fun i ↦
      ((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ j i * r))) ⋆ f)) p volume ≤ C := by
  let D (i : Fin N) (z : ℝ × (ℤ → Fin 2)) :=
    randomHaarShiftGeneration k f r (j i) z.2 z.1
  have hD (i : Fin N) : StronglyMeasurable (D i) :=
    stronglyMeasurable_randomHaarShiftGeneration hk hf.aestronglyMeasurable r (j i)
  have hmeas : AEStronglyMeasurable (fun z : ((Fin N → ℤˣ) × ℝ) × (ℤ → Fin 2) ↦
      ∑ i, z.1.1 i • D i (z.1.2, z.2))
      (((uniformOn univ).prod volume).prod randomDyadicGridLaw) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hm : StronglyMeasurable (fun z : ((Fin N → ℤˣ) × ℝ) × (ℤ → Fin 2) ↦
        D i (z.1.2, z.2)) := (hD i).comp_measurable (by fun_prop)
    simp only [Units.smul_def]
    have hsign : StronglyMeasurable (fun z : ((Fin N → ℤˣ) × ℝ) × (ℤ → Fin 2) ↦
        ((z.1.1 i : ℤˣ) : ℤ)) :=
      StronglyMeasurable.of_discrete.comp_measurable (by fun_prop)
    exact (hsign.smul hm).aestronglyMeasurable
  have hint (i : Fin N) (x : ℝ) :
      Integrable (fun ω ↦ randomHaarShiftGeneration k f r (j i) ω x) randomDyadicGridLaw :=
    integrable_randomHaarShiftGeneration hr hk hM hks hf (j i) x
  have hconv (i : Fin N) : AEStronglyMeasurable
      (((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ j i * r))) ⋆ f)) volume := by
    convert (hD i).aestronglyMeasurable.integral_prod_right'
      (ν := randomDyadicGridLaw) using 1
    ext x
    exact (integral_randomHaarShiftGeneration hr hk hM hks hf (j i) x).symm
  rw [rademacherELpNorm_eq_eLpNorm_prod _ _ _ hconv]
  have heq (z : (Fin N → ℤˣ) × ℝ) :
      (∫ ω, ∑ i, z.1 i • D i (z.2, ω) ∂randomDyadicGridLaw) =
        ∑ i, z.1 i • (((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ * shiftCorrelation k
          (t / ((2 : ℝ) ^ j i * r))) ⋆ f) z.2) := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ by
      rcases Int.units_eq_one_or (z.1 i) with h | h
      · simpa [h, D] using hint i z.2
      · simpa [h, D] using (hint i z.2).neg)]
    apply Finset.sum_congr rfl
    intro i _
    rcases Int.units_eq_one_or (z.1 i) with h | h <;>
      simp [h, D, integral_randomHaarShiftGeneration hr hk hM hks hf, integral_neg]
  simp_rw [← heq]
  refine (eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hmeas hp hp_top).trans ?_
  apply lintegral_le_const
  filter_upwards [hC] with ω hω
  have he := rademacherELpNorm_eq_eLpNorm_prod
    (fun i x ↦ D i (x, ω)) p volume (fun i ↦
      ((hD i).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact (le_of_eq he.symm).trans hω

/-- Dyadic convolutions with the correlation of a bounded Haar block generator obey a
real-sign randomized estimate with the upper martingale constant. The even Haar kernel
is the depth-zero case. No lower randomized bound is needed. -/
theorem rademacherELpNorm_dyadic_convolution_shiftCorrelation_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {r : ℝ} (hr : 0 < r) (T : ℤ) (N : ℕ) :
    rademacherELpNorm (fun i : Fin N ↦
      ((fun t ↦ ((2 : ℝ) ^ (T - i.val) * r)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ (T - i.val) * r))) ⋆ f)) p volume ≤
      B * eLpNorm f p volume := by
  have hM (t : ℝ) : ‖k t‖ ≤ ∑ i ∈ Finset.range (2 ^ d), ‖c i‖ := by
    rw [hk]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul, haarStep_apply]
      split_ifs <;> simp)
  apply rademacherELpNorm_dyadic_convolution_le_of_randomHaarShiftGeneration_bound hr
    (measurable_of_eq_sum_haarStep hk) hM
    (support_subset_Ico_of_eq_sum_haarStep hk) (hf.locallyIntegrable hp) hp hp_top
  exact .of_forall fun ω ↦ rademacherELpNorm_randomHaarShiftGeneration_le
    hk hc hB hp hp_top hf hr ω T N

/-- The same randomized correlation estimate holds on any finite set of integer scales,
with one independent real sign per scale and with no loss from gaps between the scales. -/
theorem rademacherELpNorm_dyadic_convolution_shiftCorrelation_finset_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {r : ℝ} (hr : 0 < r) (s : Finset ℤ) :
    rademacherELpNorm (fun i : s ↦
      ((fun t ↦ ((2 : ℝ) ^ (i : ℤ) * r)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ (i : ℤ) * r))) ⋆ f)) p volume ≤ B * eLpNorm f p volume := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (rademacherELpNorm_of_isEmpty _ _ _).le.trans bot_le
  let T := s.max' hs
  let m := s.min' hs
  let N := (T - m).toNat + 1
  have hi (i : s) : m ≤ (i : ℤ) ∧ (i : ℤ) ≤ T :=
    ⟨s.min'_le _ i.property, s.le_max' _ i.property⟩
  let e : s ↪ Fin N :=
    { toFun := fun i ↦ ⟨(T - i).toNat, by have := hi i; dsimp [N]; omega⟩
      inj' := by
        intro i j hij
        have hij' : (T - (i : ℤ)).toNat = (T - (j : ℤ)).toNat := congrArg Fin.val hij
        have := hi i
        have := hi j
        apply Subtype.ext
        omega }
  have he (i : s) : T - ((e i).val : ℤ) = i := by
    have hval : ((e i).val : ℤ) = T - (i : ℤ) := Int.toNat_of_nonneg (sub_nonneg.mpr (hi i).2)
    rw [hval]
    omega
  have hb := rademacherELpNorm_comp_embedding_le p volume (fun i : Fin N ↦
    ((fun t ↦ ((2 : ℝ) ^ (T - i.val) * r)⁻¹ * shiftCorrelation k
      (t / ((2 : ℝ) ^ (T - i.val) * r))) ⋆ f)) e hp
  simpa only [Function.comp_def, he] using hb.trans
    (rademacherELpNorm_dyadic_convolution_shiftCorrelation_le hk hc hB hp hp_top hf hr T N)

end TauCeti
