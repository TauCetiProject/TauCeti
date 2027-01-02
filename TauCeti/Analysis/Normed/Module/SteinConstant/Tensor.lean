/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinConstant
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Integral.TensorCoordinates
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Filtration.Comap
import TauCeti.Probability.Process.Filtration.Lexicographic
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.ProductMeasure.Prod

/-!
# Stein constants of tensor coordinate families

Let `x : ι → E` be a 1-unconditional family over `𝕜 = ℝ` or `ℂ`: the norm of a finite
combination `∑ cᵢ xᵢ` depends only on the moduli `|cᵢ|`. Let `y : κ → F` be any family. A
family `z : ι × κ → G` is a tensor family of `x` and `y` when finite combinations have the
iterated norm

`‖∑ᵢ ∑ⱼ cᵢⱼ z (i, j)‖ = ‖∑ᵢ ‖∑ⱼ cᵢⱼ yⱼ‖ xᵢ‖`.

Then the Stein constant of `z` is at least the product of the Stein constants of `x` and `y`
(`TauCeti.steinConstant_mul_steinConstant_le`).

Given a Stein test for `x` on `(Ω, μ)` and one for `y` on `(T, ν)`, the combined test lives on
`Ω × (ℕ → T)`, with an independent copy of the inner experiment for each outer coordinate. Its
coefficients are the products `aₖ(ω) bₗ(tₖ)`, and its filtration reveals the outer level `k`,
all earlier inner copies and level `l` of the `k`th inner copy, in lexicographic order of
`(k, l)`. Conditioning factors over this filtration, so the conditioned combined sum is the
tensor of the two conditioned sums. Averaging over the inner copies bounds the `L¹` norm of the
combined numerator below by the product of the two numerators, and the `L∞` norm of the
combined denominator above by the product of the two denominators.

On Qiu's iterated mixed norms with `p ≠ q`, this makes the Stein constants of the coordinates
grow at least geometrically with the depth of the iteration.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.5.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–317.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace TauCeti

variable {𝕜 ι κ E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {x : ι → E} {y : κ → F} {z : ι × κ → G}

/-! ### Finite combinations along embeddings -/

/-- 1-unconditionality, for the combinations used by a Stein test. -/
private theorem norm_sum_ofReal_norm_smul_comp
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜), ‖∑ a ∈ s, (‖c a‖ : 𝕜) • x a‖ = ‖∑ a ∈ s, c a • x a‖)
    {n : ℕ} (i : Fin n ↪ ι) (c : Fin n → 𝕜) :
    ‖∑ k, (‖c k‖ : 𝕜) • x (i k)‖ = ‖∑ k, c k • x (i k)‖ := by
  simpa [Finset.sum_map, i.injective.extend_apply] using
    hx (Finset.univ.map i) (extend i c 0)

/-- The tensor norm formula, for the combinations used by a Stein test. -/
private theorem norm_sum_sum_smul_comp
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {n m : ℕ} (i : Fin n ↪ ι) (j : Fin m ↪ κ) (c : Fin n → Fin m → 𝕜) :
    ‖∑ k, ∑ l, c k l • z (i k, j l)‖ = ‖∑ k, (‖∑ l, c k l • y (j l)‖ : 𝕜) • x (i k)‖ := by
  simpa [Finset.sum_map, i.injective.extend_apply, j.injective.extend_apply] using
    hz (Finset.univ.map i) (Finset.univ.map j) fun a b ↦ extend i (fun k ↦ extend j (c k) 0 b) 0 a

section RealScalars

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The tensor norm of product coefficients, written with real inner weights. -/
private theorem norm_sum_sum_mul_smul
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {n m : ℕ} (i : Fin n ↪ ι) (j : Fin m ↪ κ) (u : Fin n → 𝕜) (v : Fin n → Fin m → 𝕜) :
    ‖∑ k, ∑ l, (u k * v k l) • z (i k, j l)‖ =
      ‖∑ k, ‖∑ l, v k l • y (j l)‖ • (‖u k‖ : 𝕜) • x (i k)‖ := by
  rw [norm_sum_sum_smul_comp hz]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_smul, ← Finset.smul_sum, norm_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    smul_smul, RCLike.ofReal_mul, mul_comm]

/-! ### The combined experiment -/

section Product

variable {Ω T : Type} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]

/-- A product coefficient of the combined experiment is a.e. strongly measurable. -/
private theorem aestronglyMeasurable_mul_comp {u : Ω → 𝕜} {v : T → 𝕜}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v ν) (k : ℕ) :
    AEStronglyMeasurable (fun w : Ω × (ℕ → T) ↦ u w.1 * v (w.2 k))
      (μ.prod (Measure.infinitePi fun _ ↦ ν)) :=
  (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hv.comp_quasiMeasurePreserving
      (Probability.measurePreserving_eval_snd_prod_infinitePi _ k).quasiMeasurePreserving)

/-- A combination with product coefficients is a.e. strongly measurable on the combined
experiment. -/
private theorem aestronglyMeasurable_sum_sum_mul_smul {n m : ℕ} {u : Fin n → Ω → 𝕜}
    {v : Fin m → T → 𝕜} (hu : ∀ k, AEStronglyMeasurable (u k) μ)
    (hv : ∀ l, AEStronglyMeasurable (v l) ν) (w : Fin n → Fin m → G) :
    AEStronglyMeasurable (fun p : Ω × (ℕ → T) ↦ ∑ k, ∑ l, (u k p.1 * v l (p.2 k)) • w k l)
      (μ.prod (Measure.infinitePi fun _ ↦ ν)) :=
  Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
    (aestronglyMeasurable_mul_comp μ ν (hu k) (hv l) k).smul_const _

omit [IsScalarTower ℝ 𝕜 E] [IsProbabilityMeasure μ] in
/-- On finitely many inner copies, the outer moduli weighted by the inner norms of the copies
are a.e. strongly measurable. -/
private theorem aestronglyMeasurable_sum_norm_smul_ofReal_norm_smul {n m : ℕ} (i : Fin n ↪ ι)
    (j : Fin m ↪ κ) {α : Fin n → Ω → 𝕜} {β : Fin m → T → 𝕜}
    (hα : ∀ k, AEStronglyMeasurable (α k) μ) (hβ : ∀ l, AEStronglyMeasurable (β l) ν) :
    AEStronglyMeasurable (fun w : Ω × (Fin n → T) ↦
        ∑ k, ‖∑ l, β l (w.2 k) • y (j l)‖ • (‖α k w.1‖ : 𝕜) • x (i k))
      (μ.prod (Measure.pi fun _ ↦ ν)) := by
  have hR : AEStronglyMeasurable (fun t ↦ ‖∑ l, β l t • y (j l)‖) ν :=
    (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hβ l).smul_const _).norm
  have heval (k : Fin n) : AEStronglyMeasurable (fun t : Fin n → T ↦ ‖∑ l, β l (t k) • y (j l)‖)
      (Measure.pi fun _ ↦ ν) :=
    hR.comp_measurePreserving (measurePreserving_eval _ k)
  have hg (k : Fin n) : AEStronglyMeasurable (fun ω ↦ (‖α k ω‖ : 𝕜) • x (i k)) μ :=
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable (hα k).norm).smul_const _
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (heval k).comp_snd.smul (hg k).comp_fst

/-- **Transport to finitely many inner copies.** By the tensor norm formula, the `Lʳ` norm of a
combination with product coefficients on the combined experiment is the `Lʳ` norm, on the first
`n` inner copies, of the outer moduli weighted by the inner norms of the copies. -/
private theorem eLpNorm_sum_sum_mul_smul_eq
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {n m : ℕ} (i : Fin n ↪ ι) (j : Fin m ↪ κ) {α : Fin n → Ω → 𝕜} {β : Fin m → T → 𝕜}
    (hα : ∀ k, AEStronglyMeasurable (α k) μ) (hβ : ∀ l, AEStronglyMeasurable (β l) ν)
    (r : ℝ≥0∞) :
    eLpNorm (fun w : Ω × (ℕ → T) ↦ ∑ k, ∑ l, (α k w.1 * β l (w.2 k)) • z (i k, j l)) r
        (μ.prod (Measure.infinitePi fun _ ↦ ν)) =
      eLpNorm (fun w : Ω × (Fin n → T) ↦
          ∑ k, ‖∑ l, β l (w.2 k) • y (j l)‖ • (‖α k w.1‖ : 𝕜) • x (i k)) r
        (μ.prod (Measure.pi fun _ ↦ ν)) := by
  have hH := aestronglyMeasurable_sum_norm_smul_ofReal_norm_smul μ ν (x := x) (y := y) i j hα hβ
  -- Reading the first `n` inner copies of the combined experiment.
  have hπ := (MeasurePreserving.id μ).prod
    (measurePreserving_infinitePi_pi_comp_of_injective (fun _ : ℕ ↦ ν) (Fin.val_injective (n := n)))
  rw [← eLpNorm_comp_measurePreserving hH hπ]
  exact eLpNorm_congr_norm_ae (aestronglyMeasurable_sum_sum_mul_smul μ ν hα hβ _)
    (hH.comp_measurePreserving hπ) (.of_forall fun w ↦ norm_sum_sum_mul_smul hz i j _ _)

/-- The filtration of the combined experiment: at time `(m + 1) * k + l`, for `l ≤ m`, it
reveals the outer level `k`, the inner copies before `k` and level `l` of inner copy `k`. -/
private def productFiltration (F : Filtration ℕ mΩ) (G : Filtration ℕ mT) (m : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → T))) :=
  (F.comap measurable_fst).lexicographic
    (fun k ↦ G.comap ((measurable_pi_apply k).comp measurable_snd))
    (fun k ↦ mT.comap fun w : Ω × (ℕ → T) ↦ w.2 k)
    (fun k ↦ ((measurable_pi_apply k).comp measurable_snd).comap_le) m
    (fun _ ↦ (Filtration.comap_apply _ _ _).trans_le (MeasurableSpace.comap_mono (G.le m)))

/-- Conditioning a product coefficient of the combined experiment factors into the outer and
inner conditional expectations. -/
private theorem condExp_productFiltration_ae_eq (F : Filtration ℕ mΩ) (G : Filtration ℕ mT)
    {m k l : ℕ} (hl : l ≤ m) {a : Ω → 𝕜} {b : T → 𝕜} (ha : Integrable a μ)
    (hb : Integrable b ν) :
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν))[fun w ↦ a w.1 * b (w.2 k) |
        productFiltration F G m ((m + 1) * k + l)] =ᵐ[μ.prod (Measure.infinitePi fun _ ↦ ν)]
      fun w ↦ μ[a | F k] w.1 * ν[b | G l] (w.2 k) := by
  set P := μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  have hπ : MeasurePreserving ((fun t : ℕ → T ↦ t k) ∘ Prod.snd) P ν :=
    Probability.measurePreserving_eval_snd_prod_infinitePi (μ := μ) (fun _ : ℕ ↦ ν) k
  have hπ₁ : MeasurePreserving Prod.fst P μ := measurePreserving_fst
  have h := Filtration.condExp_lexicographic_bilin_ae_eq (F.comap measurable_fst)
    (fun k ↦ G.comap ((measurable_pi_apply k).comp measurable_snd))
    (fun k ↦ mT.comap fun w : Ω × (ℕ → T) ↦ w.2 k)
    (fun k ↦ ((measurable_pi_apply k).comp measurable_snd).comap_le) m
    (fun _ ↦ (Filtration.comap_apply _ _ _).trans_le (MeasurableSpace.comap_mono (G.le m)))
    (μ := P) measurable_fst.comap_le
    ((Filtration.comap_apply _ _ _).trans_le (MeasurableSpace.comap_mono (F.le k)))
    (Probability.iIndep_comap_fst_comap_eval_prod_infinitePi (μ := μ) (m := mΩ) fun _ : ℕ ↦ ν)
    (ContinuousLinearMap.mul ℝ 𝕜) hl (f := a ∘ Prod.fst) (g := b ∘ (fun t : ℕ → T ↦ t k) ∘ Prod.snd)
    ((hπ₁.map_eq.symm ▸ ha.aestronglyMeasurable).comp_ae_measurable' hπ₁.aemeasurable)
    (hπ₁.integrable_comp_of_integrable ha)
    ((hπ.map_eq.symm ▸ hb.aestronglyMeasurable).comp_ae_measurable' hπ.aemeasurable)
    (hπ.integrable_comp_of_integrable hb)
  rw [productFiltration]
  filter_upwards [h, condExp_prod_fst (ν := Measure.infinitePi fun _ : ℕ ↦ ν) (F.le k)
    ha.aestronglyMeasurable, hπ.condExp_comap (G.le l) hb.aestronglyMeasurable] with w hw h₁ h₂
  simp only [ContinuousLinearMap.mul_apply', Filtration.comap_apply] at hw
  rw [h₁, h₂] at hw
  simpa only [Function.comp_apply] using hw

/-- **Numerator of the combined test.** Averaging over independent inner copies bounds the `L¹`
norm of the tensor of two sums below by the product of their `L¹` norms. -/
private theorem eLpNorm_mul_eLpNorm_le_eLpNorm_tensor
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜), ‖∑ a ∈ s, (‖c a‖ : 𝕜) • x a‖ = ‖∑ a ∈ s, c a • x a‖)
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {n m : ℕ} (i : Fin n ↪ ι) (j : Fin m ↪ κ) {α : Fin n → Ω → 𝕜} {β : Fin m → T → 𝕜}
    (hα : ∀ k, AEStronglyMeasurable (α k) μ) (hβ : ∀ l, Integrable (β l) ν) :
    eLpNorm (fun ω ↦ ∑ k, α k ω • x (i k)) 1 μ * eLpNorm (fun t ↦ ∑ l, β l t • y (j l)) 1 ν ≤
      eLpNorm (fun w : Ω × (ℕ → T) ↦ ∑ k, ∑ l, (α k w.1 * β l (w.2 k)) • z (i k, j l)) 1
        (μ.prod (Measure.infinitePi fun _ ↦ ν)) := by
  -- The inner norm `R` and the moduli `g` of the outer coefficients.
  set R : T → ℝ := fun t ↦ ‖∑ l, β l t • y (j l)‖
  set g : Fin n → Ω → E := fun k ω ↦ (‖α k ω‖ : 𝕜) • x (i k)
  have hsum : Integrable (fun t ↦ ∑ l, β l t • y (j l)) ν :=
    integrable_finsetSum _ fun l _ ↦ (hβ l).smul_const _
  have hR : Integrable R ν := hsum.norm
  have hg (k : Fin n) : AEStronglyMeasurable (g k) μ :=
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable (hα k).norm).smul_const _
  set H : Ω × (Fin n → T) → E := fun w ↦ ∑ k, R (w.2 k) • g k w.1
  have hH : AEStronglyMeasurable H (μ.prod (Measure.pi fun _ ↦ ν)) :=
    aestronglyMeasurable_sum_norm_smul_ofReal_norm_smul μ ν i j hα
      fun l ↦ (hβ l).aestronglyMeasurable
  -- Transport the combined numerator to finitely many inner copies.
  have htrans : eLpNorm (fun w : Ω × (ℕ → T) ↦ ∑ k, ∑ l, (α k w.1 * β l (w.2 k)) • z (i k, j l))
      1 (μ.prod (Measure.infinitePi fun _ ↦ ν)) = eLpNorm H 1 (μ.prod (Measure.pi fun _ ↦ ν)) :=
    eLpNorm_sum_sum_mul_smul_eq μ ν hz i j hα (fun l ↦ (hβ l).aestronglyMeasurable) 1
  -- Each fixed outer point gives the product lower bound for the inner average.
  have hpoint (ω : Ω) : ENNReal.ofReal ((∫ t, R t ∂ν) * ‖∑ k, g k ω‖) ≤
      ∫⁻ t, ‖∑ k, R (t k) • g k ω‖ₑ ∂Measure.pi fun _ ↦ ν := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm
      (integrable_finsetSum _ fun k _ ↦ (integrable_comp_eval hR).smul_const _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_norm_sum_le_integral_norm_sum_comp_eval (fun k ↦ g k ω) (fun _ ↦ hR) fun _ ↦ rfl)
  have hM : eLpNorm (fun t ↦ ∑ l, β l t • y (j l)) 1 ν = ENNReal.ofReal (∫ t, R t ∂ν) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hsum.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm hsum]
  have hgsum : eLpNorm (fun ω ↦ ∑ k, α k ω • x (i k)) 1 μ = ∫⁻ ω, ‖∑ k, g k ω‖ₑ ∂μ := by
    have hgm : AEStronglyMeasurable (fun ω ↦ ∑ k, g k ω) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hg k
    rw [← eLpNorm_one_eq_lintegral_eNorm hgm]
    exact eLpNorm_congr_norm_ae
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hα k).smul_const _) hgm
      (.of_forall fun ω ↦ (norm_sum_ofReal_norm_smul_comp hx i _).symm)
  calc _ = ∫⁻ ω, ENNReal.ofReal ((∫ t, R t ∂ν) * ‖∑ k, g k ω‖) ∂μ := by
        rw [hM, hgsum, mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ ω, ∫⁻ t, ‖H (ω, t)‖ₑ ∂Measure.pi fun _ ↦ ν ∂μ := lintegral_mono hpoint
    _ = _ := by rw [htrans, eLpNorm_one_eq_lintegral_eNorm hH, lintegral_prod _ hH.eNorm]

/-- **Denominator of the combined test.** The essential supremum of the tensor of two sums is at
most the product of their essential suprema, when the inner coefficients are bounded. -/
private theorem eLpNorm_tensor_le_eLpNorm_mul_eLpNorm
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜), ‖∑ a ∈ s, (‖c a‖ : 𝕜) • x a‖ = ‖∑ a ∈ s, c a • x a‖)
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {n m : ℕ} (i : Fin n ↪ ι) (j : Fin m ↪ κ) {a : Fin n → Ω → 𝕜} {b : Fin m → T → 𝕜}
    (ha : ∀ k, AEStronglyMeasurable (a k) μ) (hb : ∀ l, MemLp (b l) ∞ ν) :
    eLpNorm (fun w : Ω × (ℕ → T) ↦ ∑ k, ∑ l, (a k w.1 * b l (w.2 k)) • z (i k, j l)) ∞
        (μ.prod (Measure.infinitePi fun _ ↦ ν)) ≤
      eLpNorm (fun ω ↦ ∑ k, a k ω • x (i k)) ∞ μ * eLpNorm (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν := by
  -- The inner norm `Q`, its essential bound `B`, and the moduli `f` of the outer coefficients.
  set Q : T → ℝ := fun t ↦ ‖∑ l, b l t • y (j l)‖
  set f : Fin n → Ω → E := fun k ω ↦ (‖a k ω‖ : 𝕜) • x (i k) with hf_def
  have hsum : MemLp (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν :=
    memLp_finsetSum _ fun l _ ↦ (hb l).smul (memLp_top_const (y (j l)))
  set B := (eLpNorm (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν).toReal
  have hQ : AEStronglyMeasurable Q ν := hsum.aestronglyMeasurable.norm
  have hf (k : Fin n) : AEStronglyMeasurable (f k) μ :=
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable (ha k).norm).smul_const _
  -- Signs do not change the norm of a combination of the moduli.
  have hsign : ∀ᵐ ω ∂μ, ∀ ε : Fin n → ℤˣ, ‖∑ k, ε k • f k ω‖ ≤ ‖∑ k, f k ω‖ := by
    refine .of_forall fun ω ε ↦ le_of_eq ?_
    set c : Fin n → 𝕜 := fun k ↦ ((ε k : ℤ) : 𝕜) * ‖a k ω‖
    calc ‖∑ k, ε k • f k ω‖ = ‖∑ k, c k • x (i k)‖ := by
          simp_rw [hf_def, c, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul]
      _ = ‖∑ k, (‖c k‖ : 𝕜) • x (i k)‖ := (norm_sum_ofReal_norm_smul_comp hx i c).symm
      _ = ‖∑ k, f k ω‖ := by
          refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
          rcases Int.units_eq_one_or (ε k) with h | h <;> simp [c, hf_def, h]
  have hbound : ∀ᵐ t ∂ν, |Q t| ≤ B := by
    filter_upwards [ae_le_lpNorm_exponent_top hsum] with t ht
    rw [← toReal_eLpNorm] at ht
    rwa [abs_norm]
  calc _ = eLpNorm (fun w : Ω × (Fin n → T) ↦ ∑ k, Q (w.2 k) • f k w.1) ∞
        (μ.prod (Measure.pi fun _ ↦ ν)) :=
        eLpNorm_sum_sum_mul_smul_eq μ ν hz i j ha (fun l ↦ (hb l).aestronglyMeasurable) ∞
    _ ≤ ENNReal.ofReal B * eLpNorm (fun ω ↦ ∑ k, f k ω) ∞ μ :=
        eLpNorm_sum_smul_comp_eval_le hsign (fun _ ↦ hQ) ENNReal.toReal_nonneg (fun _ ↦ hbound) hf ∞
    _ = _ := by
        rw [ENNReal.ofReal_toReal hsum.eLpNorm_ne_top, mul_comm]
        congr 1
        exact eLpNorm_congr_norm_ae (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hf k)
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (ha k).smul_const _)
          (.of_forall fun ω ↦ norm_sum_ofReal_norm_smul_comp hx i _)

/-- **The combined Stein test.** A Stein bound of the tensor family bounds the product of the
numerators of an outer and an inner Stein test by the product of their denominators. -/
private theorem eLpNorm_mul_eLpNorm_le_of_steinBound
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜), ‖∑ a ∈ s, (‖c a‖ : 𝕜) • x a‖ = ‖∑ a ∈ s, c a • x a‖)
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {C : ℝ≥0∞} (hC : SteinBound 𝕜 z C) (F : Filtration ℕ mΩ) (G : Filtration ℕ mT) {n m : ℕ}
    (i : Fin n ↪ ι) (j : Fin (m + 1) ↪ κ) {a : Fin n → Ω → 𝕜} {b : Fin (m + 1) → T → 𝕜}
    (ha : ∀ k, MemLp (a k) ∞ μ) (hb : ∀ l, MemLp (b l) ∞ ν) :
    eLpNorm (fun ω ↦ ∑ k, μ[a k | F k.val] ω • x (i k)) 1 μ *
        eLpNorm (fun t ↦ ∑ l, ν[b l | G l.val] t • y (j l)) 1 ν ≤
      C * (eLpNorm (fun ω ↦ ∑ k, a k ω • x (i k)) ∞ μ *
        eLpNorm (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν) := by
  set P := μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  -- The combined test runs through the pairs `(k, l)` in lexicographic order.
  let e : Fin (n * (m + 1)) ≃ Fin n × Fin (m + 1) := finProdFinEquiv.symm
  let ij : Fin (n * (m + 1)) ↪ ι × κ := e.toEmbedding.trans (i.prodMap j)
  have hre (c : Fin n → Fin (m + 1) → Ω × (ℕ → T) → 𝕜) (w : Ω × (ℕ → T)) :
      ∑ q, c (e q).1 (e q).2 w • z (ij q) = ∑ k, ∑ l, c k l w • z (i k, j l) := by
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    simp [ij, Prod.map]
  have hA (q : Fin (n * (m + 1))) :
      MemLp (fun w : Ω × (ℕ → T) ↦ a (e q).1 w.1 * b (e q).2 (w.2 (e q).1)) ∞ P :=
    ((ha _).comp_measurePreserving measurePreserving_fst).fun_mul
      ((hb _).comp_measurePreserving
        (Probability.measurePreserving_eval_snd_prod_infinitePi _ ((e q).1 : ℕ)))
  have htest := steinBound_iff.mp hC (Ω × (ℕ → T)) P (productFiltration F G m) (n * (m + 1)) ij _ hA
  -- Conditioning factors over the lexicographic filtration.
  have hcond : (fun w ↦ ∑ q, P[fun w : Ω × (ℕ → T) ↦ a (e q).1 w.1 * b (e q).2 (w.2 (e q).1) |
      productFiltration F G m q.val] w • z (ij q)) =ᵐ[P]
      fun w ↦ ∑ k, ∑ l, (μ[a k | F k.val] w.1 * ν[b l | G l.val] (w.2 k)) • z (i k, j l) := by
    have hq : ∀ᵐ w ∂P, ∀ q, P[fun w : Ω × (ℕ → T) ↦ a (e q).1 w.1 * b (e q).2 (w.2 (e q).1) |
        productFiltration F G m q.val] w =
          μ[a (e q).1 | F (e q).1.val] w.1 * ν[b (e q).2 | G (e q).2.val] (w.2 (e q).1) := by
      refine ae_all_iff.2 fun q ↦ ?_
      have hval : q.val = (m + 1) * (e q).1.val + (e q).2.val := by
        conv_lhs => rw [← e.symm_apply_apply q]
        simp [e, add_comm]
      rw [hval]
      exact condExp_productFiltration_ae_eq μ ν F G (Fin.is_le _) ((ha _).integrable le_top)
        ((hb _).integrable le_top)
    filter_upwards [hq] with w hw
    simp_rw [hw]
    exact hre (fun k l w ↦ μ[a k | F k.val] w.1 * ν[b l | G l.val] (w.2 k)) w
  calc _ ≤ eLpNorm (fun w ↦ ∑ k, ∑ l,
        (μ[a k | F k.val] w.1 * ν[b l | G l.val] (w.2 k)) • z (i k, j l)) 1 P :=
        eLpNorm_mul_eLpNorm_le_eLpNorm_tensor μ ν hx hz i j
          (fun _ ↦ integrable_condExp.aestronglyMeasurable) fun _ ↦ integrable_condExp
    _ = _ := (eLpNorm_congr_ae hcond).symm
    _ ≤ _ := htest
    _ = C * eLpNorm (fun w ↦ ∑ k, ∑ l, (a k w.1 * b l (w.2 k)) • z (i k, j l)) ∞ P := by
        simp_rw [hre fun k l w ↦ a k w.1 * b l (w.2 k)]
    _ ≤ _ := by
        gcongr
        exact eLpNorm_tensor_le_eLpNorm_mul_eLpNorm μ ν hx hz i j
          (fun k ↦ (ha k).aestronglyMeasurable) hb

end Product

/-- A Stein bound `C` of the tensor family bounds every Stein test of the inner family, weighted
by the Stein constant of the outer family. -/
private theorem steinConstant_mul_eLpNorm_le
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜), ‖∑ a ∈ s, (‖c a‖ : 𝕜) • x a‖ = ‖∑ a ∈ s, c a • x a‖)
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖)
    {C : ℝ≥0∞} (hC : SteinBound 𝕜 z C) {T : Type} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] (G : Filtration ℕ (inferInstance : MeasurableSpace T)) {m : ℕ}
    (j : Fin m ↪ κ) {b : Fin m → T → 𝕜} (hb : ∀ l, MemLp (b l) ∞ ν) :
    steinConstant 𝕜 x * eLpNorm (fun t ↦ ∑ l, ν[b l | G l.val] t • y (j l)) 1 ν ≤
      C * eLpNorm (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν := by
  set N := eLpNorm (fun t ↦ ∑ l, ν[b l | G l.val] t • y (j l)) 1 ν
  set D := eLpNorm (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν
  rcases m with _ | m
  · simp [N]
  rcases eq_or_ne N 0 with hN | hN
  · simp [hN]
  have hN_top : N ≠ ∞ := (memLp_one_iff_integrable.2
    (integrable_finsetSum _ fun l _ ↦ integrable_condExp.smul_const _)).eLpNorm_ne_top
  -- Dividing by the inner numerator turns the combined test into an outer Stein bound.
  have hbound : SteinBound 𝕜 x (C * D / N) := by
    refine steinBound_iff.2 fun Ω _ μ _ F n i a ha ↦ ?_
    have h := eLpNorm_mul_eLpNorm_le_of_steinBound μ ν hx hz hC F G i j ha hb
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hN) (Or.inl hN_top)] at h
    calc _ ≤ _ := h
      _ = C * D / N * eLpNorm (fun ω ↦ ∑ k, a k ω • x (i k)) ∞ μ := by
        simp only [div_eq_mul_inv]
        ring
  calc steinConstant 𝕜 x * N ≤ C * D / N * N := by gcongr; exact hbound.steinConstant_le
    _ = C * D := ENNReal.div_mul_cancel hN hN_top

end RealScalars

/-- **Stein constants of tensor families** (Qiu). Let `x` be a 1-unconditional family, in the
sense that the norm of a finite combination depends only on the moduli of its coefficients (over
`ℂ` this is stronger than invariance under sign changes). Let `z` be a family indexed by pairs,
whose finite combinations have the iterated norm `‖∑ᵢ ∑ⱼ cᵢⱼ z (i, j)‖ = ‖∑ᵢ ‖∑ⱼ cᵢⱼ yⱼ‖ xᵢ‖`
built from `x` and a family `y`. Then the Stein constant of `z` is at least the product of the
Stein constants of `x` and `y`. -/
theorem steinConstant_mul_steinConstant_le
    (hx : ∀ (s : Finset ι) (c : ι → 𝕜), ‖∑ a ∈ s, (‖c a‖ : 𝕜) • x a‖ = ‖∑ a ∈ s, c a • x a‖)
    (hz : ∀ (s : Finset ι) (u : Finset κ) (c : ι → κ → 𝕜),
      ‖∑ a ∈ s, ∑ b ∈ u, c a b • z (a, b)‖ = ‖∑ a ∈ s, (‖∑ b ∈ u, c a b • y b‖ : 𝕜) • x a‖) :
    steinConstant 𝕜 x * steinConstant 𝕜 y ≤ steinConstant 𝕜 z := by
  -- The averaging estimates use real inner weights on the outer space. The restricted real
  -- action is, by definition, the action of the real scalars of `𝕜`.
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine le_steinConstant_iff.2 fun C hC ↦ ?_
  rcases eq_or_ne C ∞ with rfl | hC_top
  · exact le_top
  rcases eq_or_ne (steinConstant 𝕜 x) 0 with h0 | h0
  · simp [h0]
  have hy : SteinBound 𝕜 y (C / steinConstant 𝕜 x) := by
    refine steinBound_iff.2 fun T _ ν _ G m j b hb ↦ ?_
    have hD : eLpNorm (fun t ↦ ∑ l, b l t • y (j l)) ∞ ν ≠ ∞ :=
      (memLp_finsetSum _ fun l _ ↦ (hb l).smul (memLp_top_const (y (j l)))).eLpNorm_ne_top
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inr (ENNReal.mul_ne_top hC_top hD)), mul_comm]
    exact steinConstant_mul_eLpNorm_le hx hz hC ν G j hb
  calc _ ≤ steinConstant 𝕜 x * (C / steinConstant 𝕜 x) := by gcongr; exact hy.steinConstant_le
    _ ≤ C := ENNReal.mul_div_le

end TauCeti
