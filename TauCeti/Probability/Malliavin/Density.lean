/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Probability.Malliavin.ChainRule

/-!
# Compactly supported cylinder functionals are a core of the Malliavin derivative

Let `W` be an isonormal Gaussian process on a real inner product space `H`. The graph of the
Malliavin derivative is the closure in `L²(P) × L²(P; H)` of the pairs `(F, DF)` of smooth cylinder
functionals `F = f (W k₁, …, W kₙ)`, where `f` ranges over the smooth functions of temperate growth
and `kᵢ` over all of `H`. The same closure is obtained from far fewer functionals: `f` may be taken
smooth with compact support, and the directions `kᵢ` in a fixed dense subset of `H`, for instance
the linear span of an orthonormal basis. An identity that is continuous for the graph norm, such as
the duality with a divergence, therefore only has to be checked on these.

## Main results

* `TauCeti.IsIsonormal.coe_malliavinGraph_eq_closure_of_dense`: the graph of the Malliavin
  derivative is the closure of the pairs `(F, DF)` with compactly supported smooth profile and
  directions in a dense set.
* `TauCeti.IsIsonormal.mem_malliavinGraph_of_contDiff`: a cylinder functional with `C¹` profile lies
  in `𝔻^{1,2}` with the expected derivative as soon as it and its gradient are square integrable.

## Implementation notes

Both reductions are instances of dominated convergence. A profile `f` is replaced by `χ_N f`, for
smooth compactly supported cutoffs `χ_N` that tend to `1` and whose derivatives tend to `0`
uniformly. For a compactly supported profile and directions `κ_N → k`, the vectors `W κ_N` converge
to `W k` in measure, hence almost surely along a subsequence, and `f` and its derivative are
bounded.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, §1.2, p. 25,
  for the classes `𝒮` and `𝒮₀` of smooth random variables with a profile of polynomial growth and
  with a compactly supported profile.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- Dominated convergence in `L²`, for a sequence of classes with given representatives. -/
private theorem tendsto_of_ae_tendsto_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {y : ℕ → Lp E 2 P} {F : ℕ → Ω → E} (hF : ∀ N, y N =ᵐ[P] F N) {A : Ω → ℝ} (hA : MemLp A 2 P)
    (hFA : ∀ N, ∀ᵐ ω ∂P, ‖F N ω‖ ≤ A ω) {x : Lp E 2 P}
    (hFx : ∀ᵐ ω ∂P, Tendsto (F · ω) atTop (𝓝 (x ω))) : Tendsto y atTop (𝓝 x) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le (by simp)
    (.of_forall fun N ↦ Lp.aestronglyMeasurable _) hA.eNorm (.of_forall fun N ↦ ?_) ?_
  · filter_upwards [hF N, hFA N] with ω h h'
    exact h ▸ eNorm_le_iff_norm_le.2 (h'.trans (Real.le_norm_self _))
  · filter_upwards [hFx, ae_all_iff.2 hF] with ω h h'
    simpa only [h'] using h

/-- Truncating the profile: let `f` be `C¹` and let the cylinder functional `F = f (W k₁, …, W kₙ)`
and its gradient be square integrable. A closed set that contains the pairs of the truncations
`(χ f) (W k₁, …, W kₙ)`, for `χ` smooth with compact support, contains the pair of `F`. -/
private theorem mem_of_forall_cutoff {S : Set (Lp ℝ 2 P × Lp H 2 P)} (hSc : IsClosed S) {n : ℕ}
    {k : Fin n → H} (hk : ∀ i, Measurable (W (k i))) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hS : ∀ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Lp ℝ 2 P × Lp H 2 P),
      ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      y.1 =ᵐ[P] (fun ω ↦ χ (wVec W k ω) * f (wVec W k ω)) →
      y.2 =ᵐ[P] cylinderGrad W k (fun v ↦ χ v * f v) → y ∈ S)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx₁ : x.1 =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hx₂ : x.2 =ᵐ[P] cylinderGrad W k f) : x ∈ S := by
  obtain ⟨χ, C, hC, hχ, hχ1⟩ := exists_expanding_cutoff (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨M, hM⟩ := hC.bddAbove_range
  have hM (N : ℕ) : C N ≤ M := hM ⟨N, rfl⟩
  have hgrad (N : ℕ) (ω : Ω) := cylinderGrad_mul W k (ω := ω)
    ((hχ N).1.differentiable (by simp) _) (hf.differentiable one_ne_zero _)
  -- The derivatives of the cutoffs contribute at most `C N * ∑ i, ‖k i‖`, which tends to `0`.
  have hχd (N : ℕ) (ω : Ω) : ‖cylinderGrad W k (χ N) ω‖ ≤ C N * ∑ i, ‖k i‖ :=
    (norm_cylinderGrad_le W k (χ N) ω).trans (by gcongr; exact ((hχ N).2.2 _).2)
  have hF (N : ℕ) : ∀ᵐ ω ∂P, ‖χ N (wVec W k ω) * f (wVec W k ω)‖ ≤ ‖x.1 ω‖ := by
    filter_upwards [hx₁] with ω h
    rw [h, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hχ N).2.2 _).1
  have hD (N : ℕ) : ∀ᵐ ω ∂P, ‖cylinderGrad W k (fun v ↦ χ N v * f v) ω‖ ≤
      ‖x.2 ω‖ + M * (∑ i, ‖k i‖) * ‖x.1 ω‖ := by
    filter_upwards [hx₁, hx₂] with ω h₁ h₂
    rw [hgrad, h₁, h₂]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ N).2.2 _).1
    · rw [norm_smul, mul_comm]
      gcongr
      exact (hχd N ω).trans (by gcongr; exact hM N)
  have hA := (Lp.memLp x.1).norm
  have hB := (Lp.memLp x.2).norm.add (hA.const_mul (M * ∑ i, ‖k i‖))
  have hχf (N : ℕ) : ContDiff ℝ 1 fun v ↦ χ N v * f v := ((hχ N).1.of_le (by simp)).mul hf
  have hF' (N : ℕ) := hA.mono' ((hχf N).continuous.measurable.comp
    (measurable_wVec hk)).aestronglyMeasurable (hF N)
  have hD' (N : ℕ) := hB.mono' (stronglyMeasurable_cylinderGrad hk _).aestronglyMeasurable
    (hD N)
  refine hSc.mem_of_tendsto (.prodMk_nhds
    (tendsto_of_ae_tendsto_of_norm_le (fun N ↦ (hF' N).coeFn_toLp) hA hF ?_)
    (tendsto_of_ae_tendsto_of_norm_le (fun N ↦ (hD' N).coeFn_toLp) hB hD ?_)) <| .of_forall
    fun N ↦ hS (χ N) _ (hχ N).1 (hχ N).2.1 (hF' N).coeFn_toLp (hD' N).coeFn_toLp
  · filter_upwards [hx₁] with ω h
    simpa [h] using (hχ1 (wVec W k ω)).mul_const (f (wVec W k ω))
  · filter_upwards [hx₂] with ω h
    have h₀ : Tendsto (fun N ↦ cylinderGrad W k (χ N) ω) atTop (𝓝 0) :=
      squeeze_zero_norm (hχd · ω) (by simpa using hC.mul_const (∑ i, ‖k i‖))
    simpa [hgrad, h] using ((hχ1 (wVec W k ω)).smul_const (cylinderGrad W k f ω)).add
      (h₀.const_smul (f (wVec W k ω)))

namespace IsIsonormal

/-- Values along converging directions converge almost surely along a subsequence. -/
private theorem exists_seq_tendsto_wVec (hW : IsIsonormal W P) {n : ℕ} {κ : ℕ → Fin n → H}
    {k : Fin n → H} (hκ : Tendsto κ atTop (𝓝 k)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun N ↦ wVec W (κ (ns N)) ω) atTop (𝓝 (wVec W k ω)) := by
  obtain ⟨ns, hns, h⟩ := (TendstoInMeasure.pi fun i : Fin n ↦
    hW.tendstoInMeasure (tendsto_pi_nhds.1 hκ i)).exists_seq_tendsto_ae
  refine ⟨ns, hns, h.mono fun ω hω ↦ ?_⟩
  have hv (l : Fin n → H) : wVec W l ω = WithLp.toLp 2 fun i ↦ W (l i) ω := by
    ext i
    simp
  simp only [hv]
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hω

/-- Moving the directions: a closed set of pairs that contains the compactly supported smooth
cylinder functionals along a dense set of directions contains those along all directions. -/
private theorem mem_of_hasCompactSupport_of_dense (hW : IsIsonormal W P) {K : Set H} (hK : Dense K)
    {S : Set (Lp ℝ 2 P × Lp H 2 P)} (hSc : IsClosed S) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hS : ∀ (l : Fin n → H) (y : Lp ℝ 2 P × Lp H 2 P), (∀ i, l i ∈ K) →
      y.1 =ᵐ[P] (fun ω ↦ f (wVec W l ω)) → y.2 =ᵐ[P] cylinderGrad W l f → y ∈ S)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx₁ : x.1 =ᵐ[P] fun ω ↦ f (wVec W k ω))
    (hx₂ : x.2 =ᵐ[P] cylinderGrad W k f) : x ∈ S := by
  have := hW.isProbabilityMeasure
  obtain ⟨κ, hκK, hκ⟩ := mem_closure_iff_seq_limit.1 (dense_pi Set.univ (fun _ _ ↦ hK) k)
  obtain ⟨ns, hns, hlim⟩ := hW.exists_seq_tendsto_wVec hκ
  have hκ' (i : Fin n) : Tendsto (fun N ↦ κ (ns N) i) atTop (𝓝 (k i)) :=
    (tendsto_pi_nhds.1 hκ i).comp hns.tendsto_atTop
  obtain ⟨M, hM⟩ := (tendsto_finsetSum Finset.univ fun i _ ↦ (hκ' i).norm).bddAbove_range
  have hfd := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hfd
  have hft := hfc.hasTemperateGrowth hf
  have hF (N : ℕ) := hW.memLp_comp_wVec_of_hasTemperateGrowth (κ (ns N)) hft (p := 2) (by simp)
  have hG (N : ℕ) := hW.memLp_cylinderGrad (κ (ns N)) hft (p := 2) (by simp)
  have hGD (N : ℕ) (ω : Ω) : ‖cylinderGrad W (κ (ns N)) f ω‖ ≤ D * M :=
    (norm_cylinderGrad_le W _ f ω).trans (mul_le_mul (hD _) (hM ⟨N, rfl⟩) (by positivity)
      ((norm_nonneg _).trans (hD 0)))
  refine hSc.mem_of_tendsto (.prodMk_nhds
    (tendsto_of_ae_tendsto_of_norm_le (fun N ↦ (hF N).coeFn_toLp) (memLp_const C)
      (fun N ↦ .of_forall fun ω ↦ hC _) ?_)
    (tendsto_of_ae_tendsto_of_norm_le (fun N ↦ (hG N).coeFn_toLp) (memLp_const (D * M))
      (fun N ↦ .of_forall (hGD N)) ?_)) <| .of_forall
    fun N ↦ hS (κ (ns N)) _ (fun i ↦ hκK _ i trivial) (hF N).coeFn_toLp (hG N).coeFn_toLp
  · filter_upwards [hx₁, hlim] with ω h hω
    exact h ▸ (hf.continuous.tendsto _).comp hω
  · filter_upwards [hx₂, hlim] with ω h hω
    simp only [h, cylinderGrad_def]
    exact tendsto_finsetSum _ fun i _ ↦ (((ContinuousLinearMap.apply ℝ ℝ _).continuous.tendsto
      _).comp ((hfd.tendsto _).comp hω)).smul (hκ' i)

/-- The case of a bounded derivative in `mem_malliavinGraph_of_contDiff`, by the chain rule. -/
private theorem mem_malliavinGraph_of_norm_fderiv_le (hW : IsIsonormal W P) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ f v‖ ≤ C) {x : Lp ℝ 2 P × Lp H 2 P}
    (hx₁ : x.1 =ᵐ[P] fun ω ↦ f (wVec W k ω)) (hx₂ : x.2 =ᵐ[P] cylinderGrad W k f) :
    x ∈ malliavinGraph W P := by
  have := hW.isProbabilityMeasure
  -- The pairs `(W kᵢ, kᵢ)` lie in the smooth graph, with a coordinate of `ℝ¹` as profile.
  have hk (i : Fin n) : MemLp (fun _ ↦ k i) 2 P := memLp_const _
  let y (i : Fin n) : Lp ℝ 2 P × Lp H 2 P := ((hW.memLp_two (k i)).toLp _, (hk i).toLp _)
  have hy₁ (i : Fin n) : (y i).1 =ᵐ[P] W (k i) := (hW.memLp_two (k i)).coeFn_toLp
  have hy₂ (i : Fin n) : (y i).2 =ᵐ[P] fun _ ↦ k i := (hk i).coeFn_toLp
  have hy (i : Fin n) : y i ∈ malliavinGraph W P := by
    let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact smoothGraph_subset_malliavinGraph <| mem_smoothGraph_iff.2 ⟨1, ![k i], π,
      π.hasTemperateGrowth, (hy₁ i).trans (.of_forall fun ω ↦ by simp [π]),
      (hy₂ i).trans (.of_forall fun ω ↦ by
        rw [cylinderGrad_def, Fin.sum_univ_one, π.fderiv]
        simp [π])⟩
  have hv : ∀ᵐ ω ∂P, (WithLp.toLp 2 fun i ↦ (y i).1 ω) = wVec W k ω := by
    filter_upwards [ae_all_iff.2 hy₁] with ω hω
    ext i
    simp [hω]
  refine mk_mem_malliavinGraph_comp hy hf hC ?_ ?_
  · filter_upwards [hx₁, hv] with ω h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [hx₂, hv, ae_all_iff.2 hy₂] with ω h₁ h₂ h₃
    simp only [h₁, h₂, h₃, cylinderGrad_def]

/-- **Cylinder functionals with a `C¹` profile.** Let `f : ℝⁿ → ℝ` be `C¹`. If the cylinder
functional `f (W k₁, …, W kₙ)` and its gradient `∑ᵢ ∂ᵢf (W k₁, …, W kₙ) kᵢ` are square integrable,
they form a pair in the graph of the Malliavin derivative. -/
theorem mem_malliavinGraph_of_contDiff (hW : IsIsonormal W P) {n : ℕ} {k : Fin n → H}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) {x : Lp ℝ 2 P × Lp H 2 P}
    (hx₁ : x.1 =ᵐ[P] fun ω ↦ f (wVec W k ω)) (hx₂ : x.2 =ᵐ[P] cylinderGrad W k f) :
    x ∈ malliavinGraph W P := by
  refine mem_of_forall_cutoff isClosed_malliavinGraph (fun i ↦ hW.measurable (k i)) hf
    (fun χ y hχ hχc hy₁ hy₂ ↦ ?_) hx₁ hx₂
  have hχf : ContDiff ℝ 1 fun v ↦ χ v * f v := (hχ.of_le (by simp)).mul hf
  obtain ⟨C, hC⟩ := (hχc.mul_right.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχf.continuous_fderiv one_ne_zero)
  exact hW.mem_malliavinGraph_of_norm_fderiv_le hχf hC hy₁ hy₂

/-- **A core of the Malliavin derivative.** Let `K` be a dense set of directions in `H`. The graph
of the Malliavin derivative is the closure in `L²(P) × L²(P; H)` of the pairs `(F, DF)` of cylinder
functionals `F = f (W k₁, …, W kₙ)` with `f` smooth and compactly supported and all `kᵢ` in `K`,
and their gradients. -/
theorem coe_malliavinGraph_eq_closure_of_dense (hW : IsIsonormal W P) {K : Set H} (hK : Dense K) :
    (malliavinGraph W P : Set (Lp ℝ 2 P × Lp H 2 P)) =
      closure {x | ∃ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, k i ∈ K) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          x.1 =ᵐ[P] (fun ω ↦ f (wVec W k ω)) ∧ x.2 =ᵐ[P] cylinderGrad W k f} := by
  refine subset_antisymm ?_ (closure_minimal ?_ isClosed_malliavinGraph)
  · rw [coe_malliavinGraph]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    obtain ⟨n, k, f, hf, hx₁, hx₂⟩ := mem_smoothGraph_iff.1 hx
    refine mem_of_forall_cutoff isClosed_closure (fun i ↦ hW.measurable (k i))
      (hf.1.of_le (by simp)) (fun χ y hχ hχc hy₁ hy₂ ↦ ?_) hx₁ hx₂
    refine hW.mem_of_hasCompactSupport_of_dense hK isClosed_closure (hχ.mul hf.1) hχc.mul_right
      (fun l z hl hz₁ hz₂ ↦ ?_) hy₁ hy₂
    exact subset_closure ⟨n, l, _, hl, hχ.mul hf.1, hχc.mul_right, hz₁, hz₂⟩
  · rintro x ⟨n, k, f, -, hf, hfc, h₁, h₂⟩
    exact smoothGraph_subset_malliavinGraph
      (mem_smoothGraph_iff.2 ⟨n, k, f, hfc.hasTemperateGrowth hf, h₁, h₂⟩)

end IsIsonormal

end TauCeti
