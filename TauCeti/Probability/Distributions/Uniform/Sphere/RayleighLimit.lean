/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Resultants of uniform directions

The squared norm of a sum of independent uniform directions has mean `n` and variance
`2 n (n - 1) / d`. Pairwise independence suffices for the mean. For the variance, an
off-diagonal pair contributes only when matched with itself or its reversal. Projecting onto
each fixed vector gives the Gaussian limit by the scalar i.i.d. CLT and Cramér–Wold.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Metric Set Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Mean squared resultant length for pairwise independent centered unit vectors.** For a finite
set `s` of pairwise independent centered unit vectors in a separable Hilbert space,
`E[‖∑_{i ∈ s} Xᵢ‖²] = #s`. -/
theorem integral_norm_sum_sq_sphere_of_pairwise_indepFun [CompleteSpace E]
    [SecondCountableTopology E] [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι)
    {X : ι → Ω → sphere (0 : E) 1}
    (hindep : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, ∫ ω, (X i ω : E) ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, (X i ω : E)‖ ^ 2 ∂μ = (s.card : ℝ) := by
  have hX (i : ι) (hi : i ∈ s) := memLp_coe_sphere 2 (hmeas i hi)
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (X := fun i ω ↦ (X i ω : E)) hX hmean
    (fun i hi j hj hij ↦ (hindep hi hj hij).comp measurable_subtypeVal measurable_subtypeVal)]
  simp

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a uniform unit vector `X` in a `d`-dimensional space and any independent a.e.-measurable
unit vector `Y`, `E[⟪X, Y⟫²] = d⁻¹`. -/
theorem IndepFun.integral_inner_sq_uniformSphereMeasure {X Y : Ω → sphere (0 : E) 1}
    (hind : X ⟂ᵢ[μ] Y) (hX : HasLaw X (uniformSphereMeasure E) μ) (hY : AEMeasurable Y μ) :
    ∫ ω, ⟪(X ω : E), (Y ω : E)⟫ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ)⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty Ω := ⟨fun ω ↦ isEmptyElim (X ω)⟩
    simp [Module.finrank_zero_of_subsingleton, Measure.eq_zero_of_isEmpty μ]
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  let f := fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫ ^ 2
  have hf : Measurable f := by fun_prop
  have hint : Integrable f ((uniformSphereMeasure E).prod (μ.map Y)) := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    filter_upwards with p
    have hle : |⟪(p.1 : E), (p.2 : E)⟫| ≤ 1 := by
      simpa using abs_real_inner_le_norm (p.1 : E) (p.2 : E)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hle
  have he (y : sphere (0 : E) 1) :
      ∫ x, f (x, y) ∂uniformSphereMeasure E = (Module.finrank ℝ E : ℝ)⁻¹ := by
    simp [f, sq, real_inner_comm (y : E)]
  calc
    _ = ∫ p, f p ∂μ.map (fun ω ↦ (X ω, Y ω)) :=
      (integral_map (hX.aemeasurable.prodMk hY) hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY, hX.map_eq, integral_prod_symm f hint]
      simp_rw [he]
      rw [integral_const, probReal_univ, one_smul]

end ProbabilityTheory

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Mean squared resultant length under uniformity.** For pairwise independent uniform unit
vectors indexed by `s`, `E[‖∑_{i ∈ s} Xᵢ‖²] = #s`. -/
theorem integral_norm_sum_sq_uniformSphereMeasure [IsProbabilityMeasure μ] {ι : Type*}
    (s : Finset ι) {X : ι → Ω → sphere (0 : E) 1}
    (hindep : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (uniformSphereMeasure E) μ) :
    ∫ ω, ‖∑ i ∈ s, (X i ω : E)‖ ^ 2 ∂μ = (s.card : ℝ) :=
  integral_norm_sum_sq_sphere_of_pairwise_indepFun s hindep (fun i hi ↦ (hlaw i hi).aemeasurable)
    (fun i hi ↦ (hlaw i hi).integral_coe_uniformSphereMeasure)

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
  have hbil := hind.integral_bilin
    ((memLp_coe_sphere 1 (hlaw i hi).aemeasurable).integrable le_rfl) hψ_int
    (innerSL ℝ)
  rw [(hlaw i hi).integral_coe_uniformSphereMeasure, map_zero] at hbil
  -- The real semilinear map in the bilinear identity is definitionally the inner product.
  have he : ∫ ω, ⟪(X i ω : E), ⟪(X k ω : E), (X l ω : E)⟫ • (X j ω : E)⟫ ∂μ = 0 := hbil
  simpa only [real_inner_smul_right, mul_comm] using he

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
    IndepFun.integral_inner_sq_uniformSphereMeasure
      (hindep.indepFun (i := ⟨p.fst, hi⟩) (j := ⟨p.snd, hj⟩) (fun h ↦ hij (congrArg Subtype.val h)))
      (hlaw p.fst hi) (hlaw p.snd hj).aemeasurable
  simp only [real_inner_comm (X p.fst _ : E), ← sq, hsq, two_mul]

/-- **Exact variance of the squared resultant length.** For mutually independent uniform random
unit vectors indexed by a finite set `s` in a `d`-dimensional space,
`Var[‖∑_{i ∈ s} Xᵢ‖²] = 2 #s (#s - 1) / d`. -/
theorem variance_norm_sum_sq_uniformSphereMeasure {ι : Type*} (s : Finset ι)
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
  rw [variance_eq_integral hm_sum, integral_norm_sum_sq_uniformSphereMeasure s hpair hlaw]
  have hsub (ω : Ω) : (‖∑ i ∈ s, (X i ω : E)‖ ^ 2 - (s.card : ℝ)) ^ 2 = ∑ p ∈ s.offDiag,
      ∑ q ∈ s.offDiag, ⟪(X p.fst ω : E), (X p.snd ω : E)⟫ * ⟪(X q.fst ω : E), (X q.snd ω : E)⟫ := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag (𝕜 := ℝ) s (fun i ↦ (X i ω : E))]
    simp [sq, Finset.sum_mul_sum]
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

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Vector-valued spherical central limit theorem.** For independent uniform unit vectors
`X₀, X₁, …` in `E`, `√(d / n) • ∑_{i < n} Xᵢ` converges in distribution to `stdGaussian E`. -/
theorem iIndepFun.tendstoInDistribution_sqrt_finrank_div_smul_sum_uniformSphereMeasure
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
  refine MeasureTheory.TendstoInDistribution.of_inner hZ.aemeasurable hm fun t ↦ ?_
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1 ((hlaw 0).isProbabilityMeasure_iff.1 ‹_›)).ne'
  let g := fun x : sphere (0 : E) 1 ↦ √(Module.finrank ℝ E : ℝ) * ⟪t, (x : E)⟫
  have hg : Measurable g := by fun_prop
  let W (i : ℕ) := g ∘ X i
  have h2 : MemLp (W 0) 2 μ := by
    refine MemLp.of_bound (hg.comp_aemeasurable (hlaw 0).aemeasurable).aestronglyMeasurable
      (√(Module.finrank ℝ E : ℝ) * ‖t‖) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [W, g, Function.comp_apply]
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using abs_real_inner_le_norm t (X 0 ω : E))
      (Real.sqrt_nonneg _)
  have h0 : μ[W 0] = 0 := by
    simp only [W, g, Function.comp_def, integral_const_mul]
    rw [integral_inner ((memLp_coe_sphere 1 (hlaw 0).aemeasurable).integrable le_rfl) t,
      (hlaw 0).integral_coe_uniformSphereMeasure, inner_zero_right, mul_zero]
  have hvar : Var[W 0; μ] = ‖t‖ ^ 2 := by
    simp only [W, g, Function.comp_def]
    rw [variance_const_mul, ← covariance_self (by fun_prop),
      (hlaw 0).covariance_inner_uniformSphereMeasure t t, real_inner_self_eq_norm_sq,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  have hlim : HasLaw (fun ω ↦ ⟪Z ω, t⟫) (gaussianReal 0 Var[W 0; μ].toNNReal) μ' := by
    rw [hvar, Real.toNNReal_pow (norm_nonneg _), norm_toNNReal]
    exact HasLaw.fun_comp (Y := fun x ↦ ⟪x, t⟫) ⟨by fun_prop, map_inner_stdGaussian t⟩ hZ
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hlim h2
    (hindep.comp (fun _ ↦ g) (fun _ ↦ hg)) (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hg)
  refine hclt.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [h0, mul_zero, sub_zero, real_inner_comm, inner_smul_right, inner_sum,
    Real.sqrt_div (Nat.cast_nonneg _), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [W, g, Function.comp_apply]; ring

end ProbabilityTheory
