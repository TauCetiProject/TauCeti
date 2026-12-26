/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
public import TauCeti.Probability.Independence.IdenticallyDistributed
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Rayleigh test and its chi-squared limit

For independent uniform directions `X₀, X₁, …` on the unit sphere `S^{d-1}` of a `d`-dimensional
real inner product space `E`, the Rayleigh test statistic is `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²`. This
file proves its exact finite-sample mean and variance, the vector-valued spherical central limit
theorem, the chi-squared limit in every dimension `d ≥ 1`, asymptotic tail and cdf convergence,
and the circular (`d = 2`, `expMeasure (1 / 2)`) and antipodal (`d = 1`) specializations.

## Main statements

* `TauCeti.Probability.integral_inner_sq_of_indepFun_uniformSphere`: `E[⟪X, Y⟫²] = d⁻¹` for
  independent `X ~ uniformSphereMeasure E` and any a.e.-measurable unit vector `Y`.
* `TauCeti.Probability.integral_norm_sum_sq_sphere_of_pairwise_indepFun`,
  `TauCeti.Probability.integral_norm_sum_sq_uniformSphere`, and
  `TauCeti.Probability.integral_rayleigh_eq_finrank`: exact finite-sample mean `E[‖S‖²] = #s` and
  `E[(d / n) ‖S‖²] = d` (for `n ≠ 0`) under pairwise independence.
* `TauCeti.Probability.variance_norm_sum_sq_uniformSphere` and
  `TauCeti.Probability.variance_rayleigh_eq`: exact variance `Var[‖S‖²] = 2 #s (#s - 1) / d` and
  `Var[(d / n) ‖S‖²] = 2 d (n - 1) / n`.
* `TauCeti.Probability.tendstoInDistribution_sqrt_finrank_div_smul_sum_uniformSphere`: the
  vector-valued spherical CLT `√(d / n) • ∑_{i < n} Xᵢ → stdGaussian E`.
* `TauCeti.Probability.tendstoInDistribution_rayleigh_of_hasLaw`,
  `TauCeti.Probability.tendstoInDistribution_rayleigh`, and
  `TauCeti.Probability.tendstoInDistribution_rayleigh_pi`: the Rayleigh limit
  `(d / n) ‖∑_{i < n} Xᵢ‖² → χ²(d)` in `HasLaw`, i.i.d., and finite-product forms.
* `TauCeti.Probability.tendsto_measure_rayleigh_gt`, `tendsto_measure_rayleigh_ge`,
  `tendsto_measure_rayleigh_le`, and `tendsto_measureReal_rayleigh_le`: asymptotic tail and cdf
  convergence at every real threshold.
* `TauCeti.Probability.tendstoInDistribution_rayleigh_of_finrank_eq_two`,
  `tendsto_measure_rayleigh_gt_of_finrank_eq_two`,
  `tendsto_measure_rayleigh_gt_critical_of_finrank_eq_two`,
  `tendstoInDistribution_rayleigh_haarAddCircle`,
  `tendstoInDistribution_rayleigh_haarAddCircle_trig`,
  `tendsto_measure_rayleigh_haarAddCircle_gt`, and
  `tendstoInDistribution_rayleigh_of_finrank_eq_one`: circular (`d = 2`) and `d = 1` limits.

## References

* E. García-Portugués and T. Verdebout, *An overview of uniformity tests on the hypersphere*,
  arXiv:1804.00286v1, Sections 2.5 and 3.1.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Sections 6.3 and 10.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Metric Set Real AddCircle
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

section HilbertMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Expanding the squared norm of a finite sum of unit vectors separates `#s` from the
off-diagonal inner products. -/
private theorem norm_sum_sphere_sq_eq_card_add_sum_offDiag {ι : Type*}
    (s : Finset ι) (x : ι → sphere (0 : E) 1) :
    ‖∑ i ∈ s, (x i : E)‖ ^ 2 =
      (s.card : ℝ) + ∑ p ∈ s.offDiag, ⟪(x p.fst : E), (x p.snd : E)⟫ := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not (s ×ˢ s)
    (fun p : ι × ι ↦ p.fst = p.snd)]
  congr 1
  · have hdiag : (s ×ˢ s).filter (fun p : ι × ι ↦ p.fst = p.snd) = s.image (fun i ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hi, _⟩, h⟩ ↦ ⟨i, hi, rfl, h⟩,
        fun ⟨_, hk, h1, h2⟩ ↦ ⟨⟨h1 ▸ hk, h2 ▸ hk⟩, h1.symm.trans h2⟩⟩
    rw [hdiag, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).left)]
    simp
  · exact Finset.sum_congr (by ext ⟨i, j⟩; simp [Finset.mem_offDiag, and_assoc]) fun _ _ ↦ rfl

omit [InnerProductSpace ℝ E] in
/-- An almost everywhere measurable map into the unit sphere embeds as a bounded integrable
vector-valued function on any finite measure space. -/
private theorem integrable_coe_sphere [SecondCountableTopology E] [IsFiniteMeasure μ]
    {X : Ω → sphere (0 : E) 1} (hX : AEMeasurable X μ) : Integrable (fun ω ↦ (X ω : E)) μ :=
  Integrable.of_bound (continuous_subtypeVal.measurable.comp_aemeasurable hX).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ by simp)

/-- The inner product of two almost everywhere measurable unit-sphere variables is integrable on any
finite measure space. -/
private theorem integrable_inner_sphere [SecondCountableTopology E] [IsFiniteMeasure μ]
    {X Y : Ω → sphere (0 : E) 1} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    Integrable (fun ω ↦ ⟪(X ω : E), (Y ω : E)⟫) μ :=
  Integrable.of_bound
    (((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)).measurable.comp_aemeasurable
        (hX.prodMk hY)).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; simpa using abs_real_inner_le_norm (X ω : E) (Y ω : E))

/-- Integrability of the product of two inner products of unit-sphere random variables. -/
private theorem integrable_inner_mul_inner_sphere [SecondCountableTopology E] [IsFiniteMeasure μ]
    {X Y U V : Ω → sphere (0 : E) 1} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) :
    Integrable (fun ω ↦ ⟪(X ω : E), (Y ω : E)⟫ * ⟪(U ω : E), (V ω : E)⟫) μ :=
  Integrable.of_bound ((integrable_inner_sphere hX hY).aestronglyMeasurable.mul
    (integrable_inner_sphere hU hV).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (by simpa using abs_real_inner_le_norm (X ω : E) (Y ω : E))
        (by simpa using abs_real_inner_le_norm (U ω : E) (V ω : E))
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))

/-- **Mean squared resultant length for pairwise independent centered unit vectors.** For a finite
set `s` of pairwise independent centered unit vectors in a separable Hilbert space,
`E[‖∑_{i ∈ s} Xᵢ‖²] = #s`. -/
theorem integral_norm_sum_sq_sphere_of_pairwise_indepFun [CompleteSpace E]
    [SecondCountableTopology E] [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι)
    {X : ι → Ω → sphere (0 : E) 1}
    (hindep : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, ∫ ω, (X i ω : E) ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, (X i ω : E)‖ ^ 2 ∂μ = (s.card : ℝ) := by
  classical
  simp_rw [norm_sum_sphere_sq_eq_card_add_sum_offDiag s fun i ↦ X i _]
  have hint : ∀ p ∈ s.offDiag, Integrable (fun ω ↦ ⟪(X p.fst ω : E), (X p.snd ω : E)⟫) μ :=
    fun p hp ↦ integrable_inner_sphere (hmeas p.fst (Finset.mem_offDiag.1 hp).left)
      (hmeas p.snd (Finset.mem_offDiag.1 hp).right.left)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hint), integral_const,
    probReal_univ, one_smul, integral_finsetSum _ hint]
  have hzero : ∀ p ∈ s.offDiag, ∫ ω, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ ∂μ = 0 := fun p hp ↦ by
    obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 hp
    have hbil := IndepFun.integral_bilin
      ((hindep hi hj hij).comp measurable_subtypeVal measurable_subtypeVal)
      (integrable_coe_sphere (hmeas p.fst hi)) (integrable_coe_sphere (hmeas p.snd hj)) (innerSL ℝ)
    dsimp only [Function.comp_apply] at hbil
    rw [show (fun ω ↦ ⟪(X p.fst ω : E), (X p.snd ω : E)⟫) =
      fun ω ↦ (innerSL ℝ) (X p.fst ω : E) (X p.snd ω : E) from
      funext fun ω ↦ (innerSL_apply_apply (𝕜 := ℝ) _ _).symm, hbil, hmean p.fst hi]; simp
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Integrability of a fourfold coordinate product for two unit-sphere random variables. -/
private theorem integrable_coord_quad [IsFiniteMeasure μ] {X Y : Ω → sphere (0 : E) 1}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Integrable (fun ω ↦ (⟪u, (X ω : E)⟫ * ⟪v, (X ω : E)⟫) *
      (⟪u, (Y ω : E)⟫ * ⟪v, (Y ω : E)⟫)) μ := by
  have hm : Measurable fun x : sphere (0 : E) 1 ↦ ⟪u, (x : E)⟫ * ⟪v, (x : E)⟫ := by fun_prop
  refine Integrable.of_bound ((hm.comp_aemeasurable hX).aestronglyMeasurable.mul
    (hm.comp_aemeasurable hY).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ ?_)
  have hle (w : E) (hw : ‖w‖ = 1) (x : sphere (0 : E) 1) : |⟪w, (x : E)⟫| ≤ 1 := by
    simpa [hw] using abs_real_inner_le_norm w (x : E)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul (hle u hu (X ω)) (hle v hv (X ω)) (abs_nonneg _) zero_le_one)
    (mul_le_mul (hle u hu (Y ω)) (hle v hv (Y ω)) (abs_nonneg _) zero_le_one)
    (by positivity) (by norm_num)).trans_eq (by norm_num)

end HilbertMoments

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a uniform random unit vector `X`, the embedded expectation `E[X]` vanishes. -/
private theorem integral_coe_of_hasLaw_uniformSphere {X : Ω → sphere (0 : E) 1}
    (hX : HasLaw X (uniformSphereMeasure E) μ) : ∫ ω, (X ω : E) ∂μ = 0 := by
  rw [← integral_map hX.aemeasurable continuous_subtypeVal.aestronglyMeasurable,
    hX.map_eq, integral_coe_uniformSphereMeasure]

/-- Expectation of a fourfold coordinate product when `X` is uniform on the sphere and independent
of an a.e.-measurable unit vector `Y`. -/
private theorem integral_coord_quad_uniformSphere {X Y : Ω → sphere (0 : E) 1}
    (hind : X ⟂ᵢ[μ] Y) (hX : HasLaw X (uniformSphereMeasure E) μ) (hY : AEMeasurable Y μ)
    (u v : E) :
    ∫ ω, (⟪u, (X ω : E)⟫ * ⟪v, (X ω : E)⟫) * (⟪u, (Y ω : E)⟫ * ⟪v, (Y ω : E)⟫) ∂μ =
      (⟪u, v⟫ / (Module.finrank ℝ E : ℝ)) * ∫ ω, ⟪u, (Y ω : E)⟫ * ⟪v, (Y ω : E)⟫ ∂μ := by
  have hm : Measurable fun x : sphere (0 : E) 1 ↦ ⟪u, (x : E)⟫ * ⟪v, (x : E)⟫ := by fun_prop
  have hind' : IndepFun (fun ω ↦ ⟪u, (X ω : E)⟫ * ⟪v, (X ω : E)⟫)
      (fun ω ↦ ⟪u, (Y ω : E)⟫ * ⟪v, (Y ω : E)⟫) μ := hind.comp hm hm
  rw [hind'.integral_fun_mul_eq_mul_integral
    (hm.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
    (hm.comp_aemeasurable hY).aestronglyMeasurable,
    ← integral_map hX.aemeasurable hm.aestronglyMeasurable, hX.map_eq,
    integral_inner_mul_inner_uniformSphereMeasure]

/-- For a uniform unit vector `X` in a `d`-dimensional space and any independent a.e.-measurable
unit vector `Y`, `E[⟪X, Y⟫²] = d⁻¹`. -/
theorem integral_inner_sq_of_indepFun_uniformSphere {X Y : Ω → sphere (0 : E) 1}
    (hind : X ⟂ᵢ[μ] Y) (hX : HasLaw X (uniformSphereMeasure E) μ) (hY : AEMeasurable Y μ) :
    ∫ ω, ⟪(X ω : E), (Y ω : E)⟫ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ)⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty Ω := ⟨fun ω ↦ isEmptyElim (X ω)⟩
    simp [Module.finrank_zero_of_subsingleton, Measure.eq_zero_of_isEmpty μ]
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  let b := stdOrthonormalBasis ℝ E
  let e (i : Fin (Module.finrank ℝ E)) : sphere (0 : E) 1 := ⟨b i, by simp [b.orthonormal.left i]⟩
  have hexp (ω : Ω) : ⟪(X ω : E), (Y ω : E)⟫ ^ 2 = ∑ i, ∑ j,
      (⟪b i, (X ω : E)⟫ * ⟪b j, (X ω : E)⟫) * (⟪b i, (Y ω : E)⟫ * ⟪b j, (Y ω : E)⟫) := by
    rw [← b.sum_inner_mul_inner (X ω : E) (Y ω : E), sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [real_inner_comm (X ω : E)]; ring
  have hint (i j : Fin (Module.finrank ℝ E)) :=
    integrable_coord_quad hX.aemeasurable hY (b i) (b j)
      (b.orthonormal.left i) (b.orthonormal.left j)
  have hintY (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun ω ↦ ⟪b i, (Y ω : E)⟫ * ⟪b i, (Y ω : E)⟫) μ :=
    integrable_inner_mul_inner_sphere (X := fun _ ↦ e i) aemeasurable_const hY
      (U := fun _ ↦ e i) aemeasurable_const hY
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j,
    integral_coord_quad_uniformSphere hind hX hY, orthonormal_iff_ite.mp b.orthonormal]
  simp only [ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    one_div, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun i _ ↦ hintY i]
  have hsum (ω : Ω) : ∑ i, ⟪b i, (Y ω : E)⟫ * ⟪b i, (Y ω : E)⟫ = 1 := by
    simpa [real_inner_comm (b _), real_inner_self_eq_norm_sq] using
      b.sum_inner_mul_inner (Y ω : E) (Y ω : E)
  simp_rw [hsum]; simp

/-- **Mean squared resultant length under uniformity.** For pairwise independent uniform unit
vectors indexed by `s`, `E[‖∑_{i ∈ s} Xᵢ‖²] = #s`. -/
theorem integral_norm_sum_sq_uniformSphere [IsProbabilityMeasure μ] {ι : Type*}
    (s : Finset ι) {X : ι → Ω → sphere (0 : E) 1}
    (hindep : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (uniformSphereMeasure E) μ) :
    ∫ ω, ‖∑ i ∈ s, (X i ω : E)‖ ^ 2 ∂μ = (s.card : ℝ) :=
  integral_norm_sum_sq_sphere_of_pairwise_indepFun s hindep (fun i hi ↦ (hlaw i hi).aemeasurable)
    (fun i hi ↦ integral_coe_of_hasLaw_uniformSphere (hlaw i hi))

/-- **Exact mean of the Rayleigh statistic.** For `n ≠ 0` and pairwise independent uniform unit
vectors `X₀, …, X_{n-1}` in `E`, `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` has mean `d`. -/
theorem integral_rayleigh_eq_finrank {n : ℕ} (hn : n ≠ 0) {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : (Finset.range n : Set ℕ).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i ∈ Finset.range n, HasLaw (X i) (uniformSphereMeasure E) μ) :
    ∫ ω, ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ∂μ =
      (Module.finrank ℝ E : ℝ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Module.finrank_zero_of_subsingleton]
  have : IsProbabilityMeasure μ :=
    (hlaw 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.2 inferInstance
  rw [integral_const_mul, integral_norm_sum_sq_uniformSphere (Finset.range n) hindep hlaw,
    Finset.card_range]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn; field_simp [hn']

/-- If `i` is distinct from `j, k, l`, then `E[⟪Xᵢ, Xⱼ⟫ ⟪Xₖ, Xₗ⟫] = 0` under independence. -/
private theorem integral_inner_mul_inner_eq_zero_of_notMem {ι : Type*}
    {s : Finset ι} {X : ι → Ω → sphere (0 : E) 1} (hindep : iIndepFun (s.restrict X) μ)
    (hlaw : ∀ a ∈ s, HasLaw (X a) (uniformSphereMeasure E) μ)
    {i j k l : ι} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    ∫ ω, ⟪(X i ω : E), (X j ω : E)⟫ * ⟪(X k ω : E), (X l ω : E)⟫ ∂μ = 0 := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let S : Finset s := {⟨i, hi⟩}
  let T : Finset s := {⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩}
  have hdisj : Disjoint S T := by
    simp only [S, T, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff]; tauto
  have hmeas (a : s) : AEMeasurable (s.restrict X a) μ := (hlaw a.val a.property).aemeasurable
  let φ : (S → sphere (0 : E) 1) → E := fun f ↦ (f ⟨⟨i, hi⟩, by simp [S]⟩ : E)
  let ψ : (T → sphere (0 : E) 1) → E := fun g ↦
    ⟪(g ⟨⟨k, hk⟩, by simp [T]⟩ : E), (g ⟨⟨l, hl⟩, by simp [T]⟩ : E)⟫ •
      (g ⟨⟨j, hj⟩, by simp [T]⟩ : E)
  have hψm : Measurable ψ := by fun_prop
  have hind : IndepFun (fun ω ↦ (X i ω : E))
      (fun ω ↦ ⟪(X k ω : E), (X l ω : E)⟫ • (X j ω : E)) μ :=
    (hindep.indepFun_finset₀ S T hdisj hmeas).comp (by fun_prop : Measurable φ) hψm
  have hψ_int : Integrable (fun ω ↦ ⟪(X k ω : E), (X l ω : E)⟫ • (X j ω : E)) μ :=
    Integrable.of_bound (hψm.comp_aemeasurable
      (AEMeasurable.of_eval fun a : T ↦ hmeas a.val)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
        simpa using abs_real_inner_le_norm (X k ω : E) (X l ω : E))
  have hbil := hind.integral_bilin (integrable_coe_sphere (hlaw i hi).aemeasurable) hψ_int
    (innerSL ℝ)
  rw [show (fun ω ↦ ⟪(X i ω : E), (X j ω : E)⟫ * ⟪(X k ω : E), (X l ω : E)⟫) =
    fun ω ↦ (innerSL ℝ) (X i ω : E) (⟪(X k ω : E), (X l ω : E)⟫ • (X j ω : E)) from
    funext fun ω ↦ by simp [innerSL_apply_apply, mul_comm], hbil,
    integral_coe_of_hasLaw_uniformSphere (hlaw i hi)]; simp

/-- For a fixed off-diagonal pair `p = (i, j) ∈ s.offDiag`, the sum over `q ∈ s.offDiag` of
`E[⟪X_{p.fst}, X_{p.snd}⟫ ⟪X_{q.fst}, X_{q.snd}⟫]` equals `2 d⁻¹`. -/
private theorem sum_integral_offDiag_mul {ι : Type*} {s : Finset ι}
    {X : ι → Ω → sphere (0 : E) 1} (hindep : iIndepFun (s.restrict X) μ)
    (hlaw : ∀ a ∈ s, HasLaw (X a) (uniformSphereMeasure E) μ)
    {p : ι × ι} (hp : p ∈ s.offDiag) :
    ∑ q ∈ s.offDiag, ∫ ω, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ *
      ⟪(X q.fst ω : E), (X q.snd ω : E)⟫ ∂μ = 2 * (Module.finrank ℝ E : ℝ)⁻¹ := by
  classical
  obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 hp
  have hp_swap : (p.snd, p.fst) ∈ s.offDiag := Finset.mem_offDiag.2 ⟨hj, hi, hij.symm⟩
  have hzero : ∀ q ∈ s.offDiag, q ∉ ({p, (p.snd, p.fst)} : Finset (ι × ι)) →
      ∫ ω, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ * ⟪(X q.fst ω : E), (X q.snd ω : E)⟫ ∂μ = 0 := by
    intro q hq hqnot
    obtain ⟨hk, hl, _⟩ := Finset.mem_offDiag.1 hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
    by_cases h1 : p.fst ≠ q.fst ∧ p.fst ≠ q.snd
    · exact integral_inner_mul_inner_eq_zero_of_notMem hindep hlaw hi hj hk hl hij h1.left h1.right
    · have h2 : p.snd ≠ q.fst ∧ p.snd ≠ q.snd := by
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩ <;> rcases not_and_or.1 h1 with h | h
        · exact hij ((not_not.1 h).trans heq.symm)
        · exact hqnot.right (Prod.ext heq.symm (not_not.1 h).symm)
        · exact hqnot.left (Prod.ext (not_not.1 h).symm heq.symm)
        · exact hij ((not_not.1 h).trans heq.symm)
      simpa only [real_inner_comm (X p.fst _ : E)] using
        integral_inner_mul_inner_eq_zero_of_notMem hindep hlaw hj hi hk hl hij.symm h2.left h2.right
  rw [← Finset.sum_subset (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hp_swap))
    hzero, Finset.sum_pair (fun h ↦ hij (congrArg Prod.fst h))]
  have hsq : ∫ ω, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ)⁻¹ :=
    integral_inner_sq_of_indepFun_uniformSphere
      (hindep.indepFun (i := ⟨p.fst, hi⟩) (j := ⟨p.snd, hj⟩) (fun h ↦ hij (congrArg Subtype.val h)))
      (hlaw p.fst hi) (hlaw p.snd hj).aemeasurable
  rw [show ∫ ω, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ * ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ ∂μ =
      (Module.finrank ℝ E : ℝ)⁻¹ by simpa only [sq] using hsq,
    show ∫ ω, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ * ⟪(X p.snd ω : E), (X p.fst ω : E)⟫ ∂μ =
      (Module.finrank ℝ E : ℝ)⁻¹ by simpa only [real_inner_comm (X p.snd _ : E), sq] using hsq,
    two_mul]

/-- **Exact variance of the squared resultant length.** For mutually independent uniform random
unit vectors indexed by a finite set `s` in a `d`-dimensional space,
`Var[‖∑_{i ∈ s} Xᵢ‖²] = 2 #s (#s - 1) / d`. -/
theorem variance_norm_sum_sq_uniformSphere {ι : Type*} (s : Finset ι)
    {X : ι → Ω → sphere (0 : E) 1} (hindep : iIndepFun (s.restrict X) μ)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (uniformSphereMeasure E) μ) :
    Var[fun ω ↦ ‖∑ i ∈ s, (X i ω : E)‖ ^ 2; μ] =
      2 * (s.card : ℝ) * ((s.card : ℝ) - 1) / (Module.finrank ℝ E : ℝ) := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hpair : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j := fun i hi j hj hij ↦
    hindep.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h ↦ hij (congrArg Subtype.val h))
  have hm_sum : AEMeasurable (fun ω ↦ ‖∑ i ∈ s, (X i ω : E)‖ ^ 2) μ :=
    (continuous_norm.pow 2).measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum s fun i hi ↦
      continuous_subtypeVal.measurable.comp_aemeasurable (hlaw i hi).aemeasurable)
  rw [variance_eq_integral hm_sum, integral_norm_sum_sq_uniformSphere s hpair hlaw]
  have hsub (ω : Ω) : (‖∑ i ∈ s, (X i ω : E)‖ ^ 2 - (s.card : ℝ)) ^ 2 = ∑ p ∈ s.offDiag,
      ∑ q ∈ s.offDiag, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ * ⟪(X q.fst ω : E), (X q.snd ω : E)⟫ := by
    rw [norm_sum_sphere_sq_eq_card_add_sum_offDiag s fun i ↦ X i ω, add_sub_cancel_left, sq,
      Finset.sum_mul_sum]
  have hint (p q : ι × ι) (hp : p ∈ s.offDiag) (hq : q ∈ s.offDiag) :=
    integrable_inner_mul_inner_sphere (hlaw p.fst (Finset.mem_offDiag.1 hp).left).aemeasurable
      (hlaw p.snd (Finset.mem_offDiag.1 hp).right.left).aemeasurable
      (hlaw q.fst (Finset.mem_offDiag.1 hq).left).aemeasurable
      (hlaw q.snd (Finset.mem_offDiag.1 hq).right.left).aemeasurable
  simp_rw [hsub]
  rw [integral_finsetSum _ fun p hp ↦ integrable_finsetSum _ fun q hq ↦ hint p q hp hq]
  have hinner (p : ι × ι) (hp : p ∈ s.offDiag) :
      ∫ ω, ∑ q ∈ s.offDiag, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ *
        ⟪(X q.fst ω : E), (X q.snd ω : E)⟫ ∂μ = 2 * (Module.finrank ℝ E : ℝ)⁻¹ := by
    rw [integral_finsetSum _ fun q hq ↦ hint p q hp hq]
    exact sum_integral_offDiag_mul hindep hlaw hp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
    Nat.cast_sub (Nat.le_mul_self s.card), Nat.cast_mul]; ring

/-- **Exact variance of the Rayleigh statistic.** For every `n : ℕ` and mutually independent
uniform unit vectors `X₀, …, X_{n-1}` in `E`, `Var[(d / n) ‖X₀ + ⋯ + X_{n-1}‖²] = 2 d (n - 1) / n`.
-/
theorem variance_rayleigh_eq (n : ℕ) {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun ((Finset.range n).restrict X) μ)
    (hlaw : ∀ i ∈ Finset.range n, HasLaw (X i) (uniformSphereMeasure E) μ) :
    Var[fun ω ↦ ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2; μ] =
      2 * (Module.finrank ℝ E : ℝ) * ((n : ℝ) - 1) / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [variance_eq_integral aemeasurable_const]
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1
      ((hlaw 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.1 ‹_›)).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [variance_const_mul, variance_norm_sum_sq_uniformSphere (Finset.range n) hindep hlaw,
    Finset.card_range]; field_simp [hd_ne, hn']

end Moments

section CentralLimitTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- Lindeberg condition for the bounded directional projections `W n i ω = √(d / n) * ⟪t, Xᵢ ω⟫`.
-/
private theorem tendsto_lindeberg_inner_uniformSphere {X : ℕ → Ω → sphere (0 : E) 1} (t : E)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ∑ i : Fin n,
        μ[{ω | ε ≤ |√((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫|}.indicator
          fun ω ↦ (√((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫) ^ 2])
      atTop (𝓝 0) := by
  have htend : Tendsto (fun n : ℕ ↦ √((Module.finrank ℝ E : ℝ) / n) * ‖t‖) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp
      (tendsto_const_div_atTop_nhds_zero_nat (Module.finrank ℝ E : ℝ))).mul_const ‖t‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn
  symm
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show (fun ω ↦ ({ω | ε ≤ |√((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫|}.indicator
      fun ω ↦ (√((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫) ^ 2) ω) = fun _ ↦ 0 from
    funext fun ω ↦ Set.indicator_of_notMem (not_le.2 (lt_of_le_of_lt (by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by simpa using abs_real_inner_le_norm t (X i ω : E))
        (Real.sqrt_nonneg _)) hn)) _, integral_zero]

/-- Along any fixed direction `t : E`, the projected triangular array
`W n i ω = √(d / n) * ⟪t, Xᵢ ω⟫` satisfies the Lindeberg–Feller CLT with limit `N(0, ‖t‖²)`. -/
private theorem tendstoInDistribution_sum_inner_uniformSphere
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (t : E) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ∑ i : Fin n,
        √((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫)
      atTop id (fun _ ↦ μ) (gaussianReal 0 (‖t‖₊ ^ 2)) := by
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1 ((hlaw 0).isProbabilityMeasure_iff.1 ‹_›)).ne'
  let W : (n : ℕ) → Fin n → Ω → ℝ :=
    fun n i ω ↦ √((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫
  have hL2 (n : ℕ) (i : Fin n) : MemLp (W n i) 2 μ :=
    MemLp.of_bound ((continuous_const.mul (continuous_const.inner continuous_subtypeVal)).measurable
      |>.comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable
      (√((Module.finrank ℝ E : ℝ) / n) * ‖t‖) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by simpa using abs_real_inner_le_norm t (X i ω : E))
          (Real.sqrt_nonneg _))
  have h0 (n : ℕ) (i : Fin n) : μ[W n i] = 0 := by
    rw [integral_const_mul, integral_inner (integrable_coe_sphere (hlaw i).aemeasurable) t,
      integral_coe_of_hasLaw_uniformSphere (hlaw i), inner_zero_right, mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ i : Fin n, Var[W n i; μ]) atTop (𝓝 ((‖t‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hvi (i : Fin n) : Var[W n i; μ] = ‖t‖ ^ 2 / n := by
      rw [variance_const_mul, ← covariance_self (by fun_prop),
        (hlaw i).covariance_inner_uniformSphereMeasure t t, real_inner_self_eq_norm_sq,
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))]
      field_simp [hd_ne, hn_ne]
    simp only [hvi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_pow, coe_nnNorm]; field_simp [hn_ne]
  exact (HasLaw.id (μ := gaussianReal 0 (‖t‖₊ ^ 2))).tendstoInDistribution_sum_of_lindeberg
    (fun n ↦ (hindep.precomp Fin.val_injective).comp
      (fun _ x ↦ √((Module.finrank ℝ E : ℝ) / n) * ⟪t, (x : E)⟫) (fun _ ↦ by fun_prop))
    hL2 h0 hvar (fun _ hε ↦ tendsto_lindeberg_inner_uniformSphere t hε)

/-- **Vector-valued spherical central limit theorem.** For independent uniform unit vectors
`X₀, X₁, …` in `E`, `√(d / n) • ∑_{i < n} Xᵢ` converges in distribution to `stdGaussian E`. -/
theorem tendstoInDistribution_sqrt_finrank_div_smul_sum_uniformSphere
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → E} (hZ : HasLaw Z (stdGaussian E) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((Module.finrank ℝ E : ℝ) / n) • ∑ i ∈ Finset.range n, (X i ω : E))
      atTop Z (fun _ ↦ μ) μ' := by
  have hm (n : ℕ) : AEMeasurable
      (fun ω ↦ √((Module.finrank ℝ E : ℝ) / n) • ∑ i ∈ Finset.range n, (X i ω : E)) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦
      continuous_subtypeVal.measurable.comp_aemeasurable (hlaw i).aemeasurable).const_smul _
  refine TendstoInDistribution.of_tendsto_charFun hm hZ.aemeasurable fun t ↦ ?_
  have hcharZ : charFun (μ'.map Z) t = charFun (gaussianReal 0 (‖t‖₊ ^ 2)) 1 := by
    rw [hZ.map_eq, charFun_stdGaussian, charFun_gaussianReal]; simp [NNReal.coe_pow, neg_div]
  have hlim := (tendstoInDistribution_sum_inner_uniformSphere hindep hlaw t).tendsto_charFun 1
  rw [Measure.map_id] at hlim; rw [hcharZ]; refine hlim.congr fun n ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one (hm n)]
  refine congrArg (fun ν ↦ charFun ν 1) (Measure.map_congr (Eventually.of_forall fun ω ↦ ?_))
  dsimp only; rw [real_inner_comm, inner_smul_right, inner_sum, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ √((Module.finrank ℝ E : ℝ) / n) * ⟪t, (X i ω : E)⟫)]

/-- **The Rayleigh limit theorem (general `HasLaw` form).** For independent uniform unit vectors
`X₀, X₁, …` in `E`, `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` converges in distribution to any `W` with law
`chiSquaredMeasure d`. -/
theorem tendstoInDistribution_rayleigh_of_hasLaw
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure (Module.finrank ℝ E)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' := by
  have hsq := (tendstoInDistribution_sqrt_finrank_div_smul_sum_uniformSphere hindep hlaw
    (HasLaw.id (μ := stdGaussian E))).continuous_comp (g := fun y : E ↦ ‖y‖ ^ 2)
    (continuous_norm.pow 2)
  have hgauss := hsq.congr (fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))])
    (Eventually.of_forall fun _ ↦ rfl)
  exact hgauss.congr_map hgauss.forall_aemeasurable hW.aemeasurable
    (Eventually.of_forall fun _ ↦ rfl) ((stdGaussian_map_norm_sq E).trans hW.map_eq.symm)

/-- **The Rayleigh limit theorem.** For an i.i.d. sequence `X` of uniform directions on the sphere
of `E`, `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` converges in distribution to `‖Z‖²` for `Z ~ stdGaussian E`
(whose law is `chiSquaredMeasure d`). -/
theorem tendstoInDistribution_rayleigh (X : ℕ → Ω → sphere (0 : E) 1)
    (hX : IsIndependentIdenticallyDistributed μ X (uniformSphereMeasure E)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop (fun z : E ↦ ‖z‖ ^ 2) (fun _ ↦ μ) (stdGaussian E) :=
  tendstoInDistribution_rayleigh_of_hasLaw hX.iIndepFun hX.hasLaw
    (HasLaw.id (μ := stdGaussian E)).norm_sq_stdGaussian

/-- **Sample-space Rayleigh limit theorem on finite products.** In positive dimension, the Rayleigh
statistic on `(Fin n → sphere (0 : E) 1, Measure.pi (fun _ ↦ uniformSphereMeasure E))` converges in
distribution to any random variable with law `chiSquaredMeasure d`. -/
theorem tendstoInDistribution_rayleigh_pi [Nontrivial E]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure (Module.finrank ℝ E)) μ') :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → sphere (0 : E) 1) ↦
        ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i : Fin n, (x i : E)‖ ^ 2)
      atTop W (fun n ↦ Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) μ' := by
  let σ := uniformSphereMeasure E
  let Q : Measure (ℕ → sphere (0 : E) 1) := Measure.infinitePi fun _ : ℕ ↦ σ
  have hseq := tendstoInDistribution_rayleigh_of_hasLaw
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ σ))
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩) hW
  have hT (n : ℕ) : AEMeasurable (fun x : Fin n → sphere (0 : E) 1 ↦
      ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i : Fin n, (x i : E)‖ ^ 2)
      (Measure.pi fun _ : Fin n ↦ σ) :=
    (show Continuous _ by fun_prop).measurable.aemeasurable
  refine hseq.congr_map hT hW.aemeasurable (Eventually.of_forall fun n ↦ ?_) rfl
  let f : (ℕ → sphere (0 : E) 1) → (Fin n → sphere (0 : E) 1) := fun ω i ↦ ω i
  have hf : Measurable f := Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  have hproj : Q.map f = Measure.pi fun _ : Fin n ↦ σ := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hproj, AEMeasurable.map_map_of_aemeasurable (by rw [hproj]; exact hT n) hf.aemeasurable]
  exact Measure.map_congr (Eventually.of_forall fun ω ↦ by
    simp only [Function.comp_apply, f, Fin.sum_univ_eq_sum_range (fun k ↦ (ω k : E))])

end CentralLimitTheorem

section AsymptoticTails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Helper transferring a null-frontier portmanteau limit of the Rayleigh statistic to
`chiSquaredMeasure d`. -/
private theorem tendsto_measure_rayleigh_mem {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) {s : Set ℝ}
    (hs : (0 : ℝ) < Module.finrank ℝ E → chiSquaredMeasure (Module.finrank ℝ E) (frontier s) = 0) :
    Tendsto (fun n : ℕ ↦ μ {ω | ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ∈ s})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) s)) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1 ((hlaw 0).isProbabilityMeasure_iff.1 ‹_›))
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have h := (tendstoInDistribution_rayleigh_of_hasLaw hindep hlaw
    (HasLaw.id (μ := chiSquaredMeasure (Module.finrank ℝ E))))
    |>.tendsto_measure_preimage_of_null_frontier (s := s) (hs hd)
  rw [Set.preimage_id_eq] at h; exact h.congr fun _ ↦ rfl

/-- **Asymptotic upper-tail (strict rejection) probability of the Rayleigh test.** At every real
threshold `c`, `μ {(d / n) ‖X₀ + ⋯ + X_{n-1}‖² > c}` converges to `chiSquaredMeasure d (Ioi c)`. -/
theorem tendsto_measure_rayleigh_gt {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) (Ioi c))) :=
  tendsto_measure_rayleigh_mem hindep hlaw fun hd ↦ by
    rw [frontier_Ioi, chiSquaredMeasure_singleton hd]

/-- **Asymptotic non-strict upper-tail probability of the Rayleigh test.** At every real threshold
`c`, `μ {(d / n) ‖X₀ + ⋯ + X_{n-1}‖² ≥ c}` converges to `chiSquaredMeasure d (Ioi c)`. -/
theorem tendsto_measure_rayleigh_ge {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ {ω | c ≤ ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) (Ioi c))) := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1
      ((hlaw 0).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure))
  have hIci : chiSquaredMeasure (Module.finrank ℝ E) (Ici c) =
      chiSquaredMeasure (Module.finrank ℝ E) (Ioi c) := by
    rw [← Set.Ioi_union_left, measure_union (by simp) (measurableSet_singleton c),
      chiSquaredMeasure_singleton hd, add_zero]
  rw [← hIci]; exact tendsto_measure_rayleigh_mem hindep hlaw fun hd ↦ by
    rw [frontier_Ici, chiSquaredMeasure_singleton hd]

/-- **Asymptotic lower-tail probability of the Rayleigh test.** At every real threshold `c`,
`μ {(d / n) ‖X₀ + ⋯ + X_{n-1}‖² ≤ c}` converges to `chiSquaredMeasure d (Iic c)`. -/
theorem tendsto_measure_rayleigh_le {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ {ω | ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ≤ c})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) (Iic c))) :=
  tendsto_measure_rayleigh_mem hindep hlaw fun hd ↦ by
    rw [frontier_Iic, chiSquaredMeasure_singleton hd]

/-- **Asymptotic cumulative distribution function of the Rayleigh statistic.** At every real `c`,
`μ.real {ω | (d / n) ‖X₀ + ⋯ + X_{n-1}‖² ≤ c}` converges to `cdf (chiSquaredMeasure d) c`. -/
theorem tendsto_measureReal_rayleigh_le {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ≤ c})
      atTop (𝓝 (cdf (chiSquaredMeasure (Module.finrank ℝ E)) c)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  rw [cdf_eq_real, Measure.real_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (tendsto_measure_rayleigh_le hindep hlaw c)

end AsymptoticTails

section SpecialDimensions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Upper tail of the rate-`1 / 2` exponential law at `c ≥ 0`. -/
private theorem expMeasure_one_half_Ioi {c : ℝ} (hc : 0 ≤ c) :
    expMeasure (1 / 2) (Ioi c) = ENNReal.ofReal (Real.exp (-c / 2)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure one_half_pos
  have hIic : expMeasure (1 / 2) (Iic c) = ENNReal.ofReal (1 - Real.exp (-c / 2)) := by
    have hcdf := cdf_expMeasure_eq one_half_pos c
    rw [cdf_eq_real, Measure.real_def, ite_eq_left hc] at hcdf
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hcdf, show -(1 / 2 * c) = -c / 2 by ring]
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hIic,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.2
      (Real.exp_le_one_iff.2 (by linarith))), sub_sub_cancel]

/-- **Two-dimensional (circular) Rayleigh limit.** In dimension two, `(2 / n) ‖X₀ + ⋯ + X_{n-1}‖²`
converges in distribution to `expMeasure (1 / 2)`. -/
theorem tendstoInDistribution_rayleigh_of_finrank_eq_two [IsProbabilityMeasure μ]
    (hd : Module.finrank ℝ E = 2) {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure (1 / 2)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (2 / (n : ℝ)) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' := by
  simpa only [hd, Nat.cast_ofNat] using tendstoInDistribution_rayleigh_of_hasLaw hindep hlaw
    (by simpa only [hd, Nat.cast_ofNat, chiSquaredMeasure_two] using hW)

/-- **Asymptotic circular Rayleigh p-value.** In dimension two, for `c ≥ 0`,
`μ {(2 / n) ‖X₀ + ⋯ + X_{n-1}‖² > c}` converges to `exp (-c / 2)`. -/
theorem tendsto_measure_rayleigh_gt_of_finrank_eq_two (hd : Module.finrank ℝ E = 2)
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < (2 / (n : ℝ)) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-c / 2)))) := by
  simpa only [hd, Nat.cast_ofNat, chiSquaredMeasure_two, expMeasure_one_half_Ioi hc] using
    tendsto_measure_rayleigh_gt hindep hlaw c

/-- **Asymptotic level-`α` circular Rayleigh test.** In dimension two, for `α ∈ (0, 1]`, the
threshold `c = 2 log (1 / α)` gives asymptotic rejection probability `α`. -/
theorem tendsto_measure_rayleigh_gt_critical_of_finrank_eq_two (hd : Module.finrank ℝ E = 2)
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun n : ℕ ↦ μ {ω | 2 * Real.log (1 / α) <
        (2 / (n : ℝ)) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (ENNReal.ofReal α)) := by
  have hc : 0 ≤ 2 * Real.log (1 / α) :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hα0).2 hα1))
  have hexp : Real.exp (-(2 * Real.log (1 / α)) / 2) = α := by
    rw [show -(2 * Real.log (1 / α)) / 2 = -Real.log (1 / α) by ring, Real.exp_neg,
      Real.exp_log (one_div_pos.2 hα0), one_div, inv_inv]
  simpa only [hexp] using tendsto_measure_rayleigh_gt_of_finrank_eq_two hd hindep hlaw hc

local instance factTwoPiPosRayleigh : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The squared norm of the planar resultant equals the sum of squared cosine and sine sums. -/
private theorem norm_sum_circleSphereHomeomorph_sq (θ : ℕ → AddCircle (2 * π)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, (circleSphereHomeomorph (θ i) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (∑ i ∈ Finset.range n, Real.Angle.cos (θ i)) ^ 2 +
        (∑ i ∈ Finset.range n, Real.Angle.sin (θ i)) ^ 2 := by
  have hcoord (α : AddCircle (2 * π)) :
      (circleSphereHomeomorph α : EuclideanSpace ℝ (Fin 2)).ofLp 0 = Real.Angle.cos α ∧
        (circleSphereHomeomorph α : EuclideanSpace ℝ (Fin 2)).ofLp 1 = Real.Angle.sin α := by
    induction α using QuotientAddGroup.induction_on with | H t =>
    rw [circleSphereHomeomorph_coe]
    exact ⟨(Real.Angle.cos_coe t).symm, (Real.Angle.sin_coe t).symm⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_apply]
  exact congrArg₂ (· ^ 2 + · ^ 2)
    (Finset.sum_congr rfl fun i _ ↦ (hcoord (θ i)).left)
    (Finset.sum_congr rfl fun i _ ↦ (hcoord (θ i)).right)

/-- **Rayleigh limit on the additive circle.** For independent Haar-uniform angles `Θ₀, Θ₁, …`,
the circular Rayleigh statistic converges in distribution to `expMeasure (1 / 2)`. -/
theorem tendstoInDistribution_rayleigh_haarAddCircle [IsProbabilityMeasure μ]
    {Θ : ℕ → Ω → AddCircle (2 * π)} (hindep : iIndepFun Θ μ)
    (hlaw : ∀ i, HasLaw (Θ i) haarAddCircle μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure (1 / 2)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (2 / (n : ℝ)) *
        ‖∑ i ∈ Finset.range n, (circleSphereHomeomorph (Θ i ω) : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' :=
  tendstoInDistribution_rayleigh_of_finrank_eq_two (finrank_euclideanSpace_fin (n := 2))
    (hindep.comp (fun _ ↦ circleSphereHomeomorph) fun _ ↦ circleSphereHomeomorph.measurable)
    (fun i ↦ (hlaw i).circleSphereHomeomorph_haarAddCircle) hW

/-- **Trigonometric form of the circular Rayleigh limit.** For independent Haar-uniform angles
`Θ₀, Θ₁, …`, `(2 / n) ((∑ cos Θᵢ)² + (∑ sin Θᵢ)²)` tends in distribution to `expMeasure (1 / 2)`. -/
theorem tendstoInDistribution_rayleigh_haarAddCircle_trig [IsProbabilityMeasure μ]
    {Θ : ℕ → Ω → AddCircle (2 * π)} (hindep : iIndepFun Θ μ)
    (hlaw : ∀ i, HasLaw (Θ i) haarAddCircle μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure (1 / 2)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (2 / (n : ℝ)) *
        ((∑ i ∈ Finset.range n, Real.Angle.cos (Θ i ω)) ^ 2 +
          (∑ i ∈ Finset.range n, Real.Angle.sin (Θ i ω)) ^ 2))
      atTop W (fun _ ↦ μ) μ' :=
  (tendstoInDistribution_rayleigh_haarAddCircle hindep hlaw hW).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [norm_sum_circleSphereHomeomorph_sq (fun i ↦ Θ i ω)])
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Asymptotic rejection probability on the additive circle.** For independent Haar-uniform
angles `Θ₀, Θ₁, …` and `c ≥ 0`, the circular Rayleigh upper tail tends to `exp (-c / 2)`. -/
theorem tendsto_measure_rayleigh_haarAddCircle_gt
    {Θ : ℕ → Ω → AddCircle (2 * π)} (hindep : iIndepFun Θ μ)
    (hlaw : ∀ i, HasLaw (Θ i) haarAddCircle μ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < (2 / (n : ℝ)) *
        ((∑ i ∈ Finset.range n, Real.Angle.cos (Θ i ω)) ^ 2 +
          (∑ i ∈ Finset.range n, Real.Angle.sin (Θ i ω)) ^ 2)})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-c / 2)))) := by
  refine (tendsto_measure_rayleigh_gt_of_finrank_eq_two (finrank_euclideanSpace_fin (n := 2))
    (hindep.comp (fun _ ↦ circleSphereHomeomorph) fun _ ↦ circleSphereHomeomorph.measurable)
    (fun i ↦ (hlaw i).circleSphereHomeomorph_haarAddCircle) hc).congr fun n ↦ congrArg μ ?_
  ext ω
  simp only [Set.mem_ofPred_eq, Function.comp_apply,
    norm_sum_circleSphereHomeomorph_sq (fun i ↦ Θ i ω)]

/-- **One-dimensional (antipodal) Rayleigh limit.** In dimension one, `n⁻¹ ‖X₀ + ⋯ + X_{n-1}‖²`
converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_rayleigh_of_finrank_eq_one [IsProbabilityMeasure μ]
    (hd : Module.finrank ℝ E = 1) {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' := by
  simpa only [hd, Nat.cast_one, one_div] using
    tendstoInDistribution_rayleigh_of_hasLaw hindep hlaw (by simpa only [hd, Nat.cast_one] using hW)

end SpecialDimensions

section Checks

/-- Boundary checks at `n = 0` (`0`) and `n = 1` (`d`), plus `n ≠ 0` sharpness on `ℝ`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ℕ → sphere (0 : E) 1) :
    ((Module.finrank ℝ E : ℝ) / (0 : ℕ)) * ‖∑ i ∈ Finset.range 0, (X i : E)‖ ^ 2 = 0 ∧
    ((Module.finrank ℝ E : ℝ) / (1 : ℕ)) * ‖∑ i ∈ Finset.range 1, (X i : E)‖ ^ 2 =
      Module.finrank ℝ E ∧
    ∫ _ : sphere (0 : ℝ) 1, ((Module.finrank ℝ ℝ : ℝ) / (0 : ℕ)) *
        ‖∑ _ ∈ Finset.range 0, ((0 : ℝ))‖ ^ 2 ∂uniformSphereMeasure ℝ ≠
      (Module.finrank ℝ ℝ : ℝ) := by simp

/-- Level-`5%` circular check: `expMeasure (1 / 2) (Ioi (2 log 20)) = 1 / 20`. -/
example : expMeasure (1 / 2) (Ioi (2 * Real.log 20)) = ENNReal.ofReal (1 / 20) := by
  rw [expMeasure_one_half_Ioi (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))),
    show -(2 * Real.log 20) / 2 = -Real.log 20 by ring, Real.exp_neg, Real.exp_log (by norm_num),
    one_div]

/-- Sharpness of `[IsProbabilityMeasure μ]` in `integral_norm_sum_sq_uniformSphere`: on `Ω = Empty`
with `μ = 0` and `E = PUnit`, `HasLaw` and pairwise independence hold, yet the integral is `0 ≠ 1`.
-/
example :
    ∃ (X : ℕ → Empty → sphere (0 : PUnit) 1),
      (({0} : Finset ℕ) : Set ℕ).Pairwise (fun i j ↦ X i ⟂ᵢ[(0 : Measure Empty)] X j) ∧
      (∀ i ∈ ({0} : Finset ℕ), HasLaw (X i) (uniformSphereMeasure PUnit) (0 : Measure Empty)) ∧
      ∫ ω, ‖∑ i ∈ ({0} : Finset ℕ), (X i ω : PUnit)‖ ^ 2 ∂(0 : Measure Empty) ≠
        (({0} : Finset ℕ).card : ℝ) :=
  ⟨fun _ e ↦ Empty.elim e, by simp,
    fun _ _ ↦ ⟨aemeasurable_zero_measure, by simp [Measure.map_zero]⟩, by simp⟩

/-- A sequence with `(1 / n) ‖∑_{i < n} Xᵢ‖² = n` for `n ≥ 1` is not bounded in probability. -/
private theorem not_tendstoInDistribution_of_rayleigh_eq_nat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → sphere (0 : ℝ) 1}
    (hX : ∀ n ≥ 1, ∀ ω,
      ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2 = n) :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2)
      atTop (fun z : ℝ ↦ ‖z‖ ^ 2) (fun _ ↦ μ) (stdGaussian ℝ) := by
  intro hlim
  obtain ⟨R, hR⟩ := hlim.exists_measure_nnnorm_ge_le (ε := 1 / 2) (by norm_num)
  obtain ⟨n, hnR, hn⟩ := (hR.and (eventually_ge_atTop (max 1 (Nat.ceil (R : ℝ))))).exists
  have hset : {ω : Ω | R ≤ ‖((Module.finrank ℝ ℝ : ℝ) / n) *
      ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2‖₊} = univ := eq_univ_of_forall fun ω ↦ by
    simp only [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm,
      hX n (le_of_max_le_left hn) ω, Real.norm_natCast]
    exact (Nat.le_ceil (R : ℝ)).trans (Nat.cast_le.2 (le_of_max_le_right hn))
  rw [hset, measure_univ] at hnR; norm_num at hnR

/-- Sharpness of independence: identical copies `X i x = x` of one uniform point in `ℝ` share law
`uniformSphereMeasure ℝ`, yet `E[‖X₀ + X₁‖²] = 4 ≠ 2` and `(1 / n) ‖n x‖² = n` diverges. -/
example :
    let X : ℕ → sphere (0 : ℝ) 1 → sphere (0 : ℝ) 1 := fun _ x ↦ x
    (∀ i, HasLaw (X i) (uniformSphereMeasure ℝ) (uniformSphereMeasure ℝ)) ∧
    ∫ x, ‖∑ i ∈ Finset.range 2, (X i x : ℝ)‖ ^ 2 ∂uniformSphereMeasure ℝ = 4 ∧
    ¬ TendstoInDistribution (fun (n : ℕ) (x : sphere (0 : ℝ) 1) ↦
        ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i x : ℝ)‖ ^ 2)
      atTop (fun z : ℝ ↦ ‖z‖ ^ 2) (fun _ ↦ uniformSphereMeasure ℝ) (stdGaussian ℝ) := by
  refine ⟨fun _ ↦ HasLaw.id, ?_, not_tendstoInDistribution_of_rayleigh_eq_nat fun n hn x ↦ ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, norm_mul,
      Real.norm_ofNat, norm_eq_of_mem_sphere, mul_one]; norm_num
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Module.finrank_self, Nat.cast_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, norm_mul, Real.norm_natCast, norm_eq_of_mem_sphere, mul_one]; field_simp [hn_ne]

/-- Sharpness of uniformity: constant unit vectors `X i _ = 1` in `ℝ` are independent, yet
`(1 / n) ‖∑_{i < n} 1‖² = n` diverges and cannot converge in distribution. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let X : ℕ → PUnit → sphere (0 : ℝ) 1 := fun _ _ ↦ e
    iIndepFun X (Measure.dirac PUnit.unit) ∧
    ¬ TendstoInDistribution (fun (n : ℕ) (ω : PUnit) ↦
        ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2)
      atTop (fun z : ℝ ↦ ‖z‖ ^ 2) (fun _ ↦ Measure.dirac PUnit.unit) (stdGaussian ℝ) := by
  intro e X
  refine ⟨?_, not_tendstoInDistribution_of_rayleigh_eq_nat fun n hn _ ↦ ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s S _
    by_cases h : ∀ i ∈ s, e ∈ S i
    · rw [eq_univ_of_forall fun _ ↦ mem_iInter₂.2 fun i hi ↦ h i hi, measure_univ,
        Finset.prod_eq_one fun i hi ↦ by
          simp [X, Measure.dirac_apply' _ MeasurableSet.of_discrete, h i hi]]
    · obtain ⟨i₀, hi₀, hnot⟩ := by simpa using h
      rw [eq_empty_of_forall_notMem fun _ hm ↦ hnot (mem_iInter₂.1 hm i₀ hi₀), measure_empty,
        Finset.prod_eq_zero hi₀ (by
          simp [X, Measure.dirac_apply' _ MeasurableSet.of_discrete, hnot])]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [X, e, Module.finrank_self, Nat.cast_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Real.norm_natCast]; field_simp [hn_ne]

/-- Integration against the symmetric two-point antipodal law on a sphere. -/
private theorem integral_antipodal_two_point {E G : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [SecondCountableTopology G]
    (e : sphere (0 : E) 1) (f : sphere (0 : E) 1 → G) (hf : Continuous f) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac e + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e)) =
      (2 : ℝ)⁻¹ • f e + (2 : ℝ)⁻¹ • f (-e) := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable]; simp

/-- Integration against the product of two symmetric two-point antipodal laws on a sphere. -/
private theorem integral_prod_antipodal_two_point {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : sphere (0 : E) 1) (f : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ) (hf : Continuous f) :
    let ν := (1 / 2 : ℝ≥0∞) • Measure.dirac e + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e)
    ∫ p, f p ∂(ν.prod ν) = (f (e, e) + f (e, -e) + f (-e, e) + f (-e, -e)) / 4 := by
  intro ν; have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  rw [integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [show ∀ x, ∫ y, f (x, y) ∂ν = (2 : ℝ)⁻¹ • f (x, e) + (2 : ℝ)⁻¹ • f (x, -e) from
    fun x ↦ integral_antipodal_two_point e (fun y ↦ f (x, y)) (by fun_prop)]
  rw [integral_antipodal_two_point e _ (by fun_prop)]; simp only [smul_eq_mul]; ring

/-- Sharpness of isotropy in `variance_rayleigh_eq`: two independent symmetric antipodal draws
on `{±e₀} ⊂ S¹ ⊂ ℝ²` are centered, yet their Rayleigh statistic has variance `4 ≠ 2`. -/
example :
    let R2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : sphere (0 : R2) 1 := ⟨EuclideanSpace.single 0 1, by simp [R2]⟩
    let ν : Measure (sphere (0 : R2) 1) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
    (∫ x, (x : R2) ∂ν = 0) ∧
    Var[fun p : sphere (0 : R2) 1 × sphere (0 : R2) 1 ↦
        ((Module.finrank ℝ R2 : ℝ) / (2 : ℕ)) * ‖(p.fst : R2) + (p.snd : R2)‖ ^ 2;
      ν.prod ν] = 4 := by
  intro R2 e₀ ν
  have hadd : ‖(e₀ : R2) + (e₀ : R2)‖ = 2 := by
    rw [← two_smul ℝ (e₀ : R2), norm_smul, Real.norm_ofNat, norm_eq_of_mem_sphere, mul_one]
  have hneg : ‖-(e₀ : R2) + -(e₀ : R2)‖ = 2 := by rw [← neg_add, norm_neg, hadd]
  refine ⟨by rw [integral_antipodal_two_point e₀ _ continuous_subtypeVal]; simp [smul_neg], ?_⟩
  let g : sphere (0 : R2) 1 × sphere (0 : R2) 1 → ℝ :=
    fun p ↦ ((Module.finrank ℝ R2 : ℝ) / (2 : ℕ)) * ‖(p.fst : R2) + (p.snd : R2)‖ ^ 2
  have hmean : ∫ p, g p ∂(ν.prod ν) = 2 := by
    rw [integral_prod_antipodal_two_point e₀ g (by fun_prop)]; simp [g, R2, hadd, hneg]; norm_num
  rw [variance_eq_integral (by fun_prop : Continuous g).measurable.aemeasurable, hmean,
    integral_prod_antipodal_two_point e₀ (fun p ↦ (g p - 2) ^ 2) (by fun_prop)]
  simp [g, R2, hadd, hneg]; norm_num

end Checks

end TauCeti.Probability
