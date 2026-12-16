/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Derivative
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The chain rule for the Malliavin derivative

Let `W : H → Ω → ℝ` be an isonormal Gaussian process. For `F₁, …, Fₘ` in the Sobolev space
`𝔻^{1,2}` and `φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative, the random variable
`φ(F) = φ(F₁, …, Fₘ)` lies in `𝔻^{1,2}`, and its Malliavin derivative is
`D φ(F) = ∑ᵢ ∂ᵢφ(F) DFᵢ`. This is the rule by which the derivative acts on nonlinear functionals;
it turns the integration by parts on `𝔻^{1,2}` into identities `E[F f(F)] = E[f′(F) ⟪DF, u⟫]` for
test functions `f`, which is how Stein's method meets the Malliavin calculus.

## Main results

* `TauCeti.exists_common_cylinder_of_mem_smoothGraph`: finitely many pairs of the smooth graph
  share one family of coordinates.
* `TauCeti.mk_mem_smoothGraph_comp`: the chain rule on the smooth graph, for `φ` smooth with
  derivatives of polynomial growth.
* `TauCeti.coe_malliavinGraph`: the smooth graph is a subspace
  (`TauCeti.zero_mem_smoothGraph`, `TauCeti.add_mem_smoothGraph`, `TauCeti.smul_mem_smoothGraph`),
  so the graph of the Malliavin derivative is its closure.
* `TauCeti.memLp_comp_toLp_of_norm_fderiv_le`, `TauCeti.memLp_sum_fderiv_smul`: `φ(F)` and
  `∑ᵢ ∂ᵢφ(F) Dᵢ` are square integrable.
* `TauCeti.mk_mem_malliavinGraph_comp`: the chain rule on the closed graph: if each `(Fᵢ, Dᵢ)` lies
  in the graph of the Malliavin derivative, so does `(φ(F), ∑ᵢ ∂ᵢφ(F) Dᵢ)`.
* `TauCeti.mem_sobolev12_comp` and `TauCeti.IsIsonormal.malliavinDeriv_comp`: the chain rule,
  `φ(F) ∈ 𝔻^{1,2}` and `D φ(F) = ∑ᵢ ∂ᵢφ(F) DFᵢ`.

## Implementation notes

The chain rule is proved in three closure steps. For smooth cylinder functionals `Fᵢ` and `φ` of
temperate growth, `φ(F)` is again a smooth cylinder functional, once the `Fᵢ` are written in
common coordinates, and the gradient formula is the classical chain rule. For general `Fᵢ` in
`𝔻^{1,2}`, approximate each `(Fᵢ, DFᵢ)` by pairs of the smooth graph; along a subsequence the
approximations of `F` converge almost everywhere, and since `φ` is Lipschitz with bounded
continuous derivative, both components converge in `L²` by dominated convergence. Finally a `C¹`
function `φ` with bounded derivative is the pointwise limit, with its derivative, of smooth
compactly supported functions with uniformly bounded derivatives
(`ContDiff.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv`), and dominated convergence
passes to the limit once more. The graph statements need only a finite measure; the derivative is
read off the graph through closability, which needs the isonormal process and a complete `H`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Proposition 1.2.3, p. 28.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.3.7, p. 31.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Proposition 3.3.2, p. 54.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-! ### The chain rule on the smooth graph -/

/-- **Common coordinates.** Finitely many pairs of the smooth graph are cylinder functionals and
their gradients in one common family of coordinates `K`. -/
theorem exists_common_cylinder_of_mem_smoothGraph {ι : Type*} [Finite ι]
    {x : ι → Lp ℝ 2 P × Lp H 2 P} (hx : ∀ i, x i ∈ smoothGraph W P) :
    ∃ (N : ℕ) (K : Fin N → H) (g : ι → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ i, (g i).HasTemperateGrowth) ∧ (∀ i, (x i).1 =ᵐ[P] fun ω ↦ g i (wVec W K ω)) ∧
        ∀ i, (x i).2 =ᵐ[P] cylinderGrad W K (g i) := by
  have := Fintype.ofFinite ι
  choose n k f hf h₁ h₂ using fun i ↦ mem_smoothGraph_iff.1 (hx i)
  let e := Fintype.equivFin (Σ i, Fin (n i))
  let K : Fin (Fintype.card (Σ i, Fin (n i))) → H := fun j ↦ Sigma.uncurry k (e.symm j)
  -- the coordinates of the `i`-th family among all coordinates
  let A (i : ι) : EuclideanSpace ℝ (Fin (Fintype.card (Σ i, Fin (n i)))) →L[ℝ]
      EuclideanSpace ℝ (Fin (n i)) :=
    (EuclideanSpace.equiv (Fin (n i)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (e ⟨i, j⟩))
  have hA (i : ι) (v : EuclideanSpace ℝ (Fin (Fintype.card (Σ i, Fin (n i))))) (j : Fin (n i)) :
      A i v j = v (e ⟨i, j⟩) := rfl
  have hK (i : ι) (j : Fin (n i)) : K (e ⟨i, j⟩) = k i j := by
    simp only [K]
    rw [Equiv.symm_apply_apply]
    rfl
  have hw (i : ι) (ω : Ω) : A i (wVec W K ω) = wVec W (k i) ω := by
    ext j
    rw [hA, wVec_apply, wVec_apply, hK]
  refine ⟨_, K, fun i ↦ f i ∘ A i, fun i ↦ (hf i).comp (A i).hasTemperateGrowth,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · filter_upwards [h₁ i] with ω hω
    rw [hω, Function.comp_apply, hw]
  · filter_upwards [h₂ i] with ω hω
    rw [hω, cylinderGrad_comp_continuousLinearMap W (k i) K (A i)
      (fun g ↦ by ext j; rw [hA]; simp [hK]) (hw i ω) (((hf i).1.differentiable (by simp)) _)]

/-- **The chain rule on the smooth graph.** If `(Fᵢ, Dᵢ)`, `i < m`, lie in the smooth graph and
`φ : ℝᵐ → ℝ` is smooth with derivatives of polynomial growth, then `(φ(F), ∑ᵢ ∂ᵢφ(F) Dᵢ)` lies in
the smooth graph: in common coordinates it is the cylinder functional of the profile `φ ∘ (fᵢ)ᵢ`,
and its gradient is computed by the chain rule. -/
theorem mk_mem_smoothGraph_comp {m : ℕ} {x : Fin m → Lp ℝ 2 P × Lp H 2 P}
    (hx : ∀ i, x i ∈ smoothGraph W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : φ.HasTemperateGrowth) {G : Lp ℝ 2 P} {D : Lp H 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
    (hD : D =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)
      (EuclideanSpace.single i 1) • (x i).2 ω) :
    (G, D) ∈ smoothGraph W P := by
  obtain ⟨N, K, g, hg, h₁, h₂⟩ := exists_common_cylinder_of_mem_smoothGraph hx
  -- the vector of the profiles of the `x i` in the common coordinates
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ ∑ i, g i y • EuclideanSpace.single i 1
  have hV (y : EuclideanSpace ℝ (Fin N)) : V y = WithLp.toLp 2 fun i ↦ g i y := by
    ext i
    simp [V, Pi.single_apply]
  have hVt : V.HasTemperateGrowth :=
    Function.HasTemperateGrowth.sum fun i _ ↦ (hg i).smul (.const _)
  have hVd (y : EuclideanSpace ℝ (Fin N)) : HasFDerivAt V
      (∑ i, (fderiv ℝ (g i) y).smulRight (EuclideanSpace.single i (1 : ℝ))) y :=
    HasFDerivAt.fun_sum fun i _ ↦
      (((hg i).1.differentiable (by simp)) y).hasFDerivAt.smul_const _
  have hv : ∀ᵐ ω ∂P, (WithLp.toLp 2 fun i ↦ (x i).1 ω) = V (wVec W K ω) := by
    filter_upwards [ae_all_iff.2 h₁] with ω hω
    rw [hV]
    exact congrArg _ (funext hω)
  refine mem_smoothGraph_iff.2 ⟨N, K, φ ∘ V, hφ.comp hVt, ?_, ?_⟩
  · filter_upwards [hG, hv] with ω hω h
    rw [hω, h, Function.comp_apply]
  · filter_upwards [hD, hv, ae_all_iff.2 h₂] with ω hω h h2
    rw [hω, h]
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_cylinderGrad_eq_fderiv, fderiv_comp _ ((hφ.1.differentiable (by simp)) _)
      (hVd _).differentiableAt, (hVd _).fderiv]
    simp [sum_inner, real_inner_smul_left, h2, inner_cylinderGrad_eq_fderiv, map_sum, mul_comm]

/-- The zero pair lies in the smooth graph. -/
theorem zero_mem_smoothGraph : (0 : Lp ℝ 2 P × Lp H 2 P) ∈ smoothGraph W P :=
  mem_smoothGraph_iff.2 ⟨0, Fin.elim0, fun _ ↦ 0, .const 0,
    by rw [Prod.fst_zero]; exact Lp.coeFn_zero ℝ 2 P, by
    rw [Prod.snd_zero]
    filter_upwards [Lp.coeFn_zero H 2 P] with ω hω
    rw [hω]
    simp [cylinderGrad_def]⟩

/-- The smooth graph is closed under addition. -/
theorem add_mem_smoothGraph {x y : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ smoothGraph W P)
    (hy : y ∈ smoothGraph W P) : x + y ∈ smoothGraph W P := by
  let φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  refine mk_mem_smoothGraph_comp (x := ![x, y]) (φ := φ) (Fin.forall_fin_two.2 ⟨hx, hy⟩)
    φ.hasTemperateGrowth ?_ ?_
  · filter_upwards [Lp.coeFn_add x.1 y.1] with ω hω
    rw [hω]
    simp [φ]
  · filter_upwards [Lp.coeFn_add x.2 y.2] with ω hω
    rw [hω]
    simp only [ContinuousLinearMap.fderiv]
    simp [φ, Fin.sum_univ_two]

/-- The smooth graph is closed under scalar multiplication. -/
theorem smul_mem_smoothGraph (c : ℝ) {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ smoothGraph W P) :
    c • x ∈ smoothGraph W P := by
  let φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := c • EuclideanSpace.proj 0
  refine mk_mem_smoothGraph_comp (x := ![x]) (φ := φ) (Fin.forall_fin_one.2 hx)
    φ.hasTemperateGrowth ?_ ?_
  · filter_upwards [Lp.coeFn_smul c x.1] with ω hω
    rw [hω]
    simp [φ]
  · filter_upwards [Lp.coeFn_smul c x.2] with ω hω
    rw [hω]
    simp only [ContinuousLinearMap.fderiv]
    simp [φ]

/-- The graph of the Malliavin derivative is the closure of the smooth graph: the span in its
definition adds nothing, since the smooth graph is already a subspace. -/
theorem coe_malliavinGraph :
    (malliavinGraph W P : Set (Lp ℝ 2 P × Lp H 2 P)) = closure (smoothGraph W P) := by
  let S : Submodule ℝ (Lp ℝ 2 P × Lp H 2 P) :=
    { carrier := smoothGraph W P
      add_mem' := add_mem_smoothGraph
      zero_mem' := zero_mem_smoothGraph
      smul_mem' := smul_mem_smoothGraph }
  refine subset_antisymm ?_ (closure_minimal smoothGraph_subset_malliavinGraph
    isClosed_malliavinGraph)
  have hS : (S : Set (Lp ℝ 2 P × Lp H 2 P)) = smoothGraph W P := rfl
  rw [← hS, ← S.topologicalClosure_coe]
  exact malliavinGraph_le (S.le_topologicalClosure) S.isClosed_topologicalClosure

/-! ### Square integrability -/

section MemLp

variable {m : ℕ}

private theorem aestronglyMeasurable_toLp {F : Fin m → Ω → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) P) :
    AEStronglyMeasurable (fun ω ↦ (WithLp.toLp 2 fun i ↦ F i ω : EuclideanSpace ℝ (Fin m))) P :=
  ((WithLp.measurable_toLp 2 _).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun i ↦ (hF i).aemeasurable)).aestronglyMeasurable

/-- On a finite measure space, a function `φ` with bounded derivative of finitely many functions
in `Lᵖ` lies in `Lᵖ`. -/
theorem memLp_comp_toLp_of_norm_fderiv_le [IsFiniteMeasure P] {p : ℝ≥0∞} (F : Fin m → Lp ℝ p P)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Differentiable ℝ φ) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) :
    MemLp (fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) p P := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ((memLp_const ‖φ 0‖).add ((memLp_finsetSum Finset.univ fun i _ ↦
    (Lp.memLp (F i)).norm).const_mul C)).of_le (hφ.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_toLp fun i ↦ (Lp.aestronglyMeasurable (F i)))) (.of_forall fun ω ↦ ?_)
  have hmv := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun v _ ↦ hφ v)
    (fun v _ ↦ hC v) (Set.mem_univ 0) (Set.mem_univ (WithLp.toLp 2 fun i ↦ F i ω))
  rw [sub_zero] at hmv
  refine le_trans ?_ (Real.le_norm_self _)
  simp only [Pi.add_apply]
  nlinarith [norm_sub_norm_le (φ (WithLp.toLp 2 fun i ↦ F i ω)) (φ 0),
    PiLp.norm_le_sum_norm (WithLp.toLp 2 fun i ↦ F i ω)]

/-- For a function `φ` with bounded derivative, measurable `F i` and `D i ∈ Lᵖ`, the combination
`∑ᵢ ∂ᵢφ(F) Dᵢ` lies in `Lᵖ`. -/
theorem memLp_sum_fderiv_smul {p : ℝ≥0∞} {F : Fin m → Ω → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) P) (D : Fin m → Lp H p P)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) :
    MemLp (fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ F i ω) (EuclideanSpace.single i 1) •
      D i ω) p P := by
  refine memLp_finsetSum Finset.univ fun i _ ↦
    (Lp.memLp (D i)).of_le_mul (c := C) ?_ (.of_forall fun ω ↦ ?_)
  · exact ((measurable_fderiv_apply_const ℝ φ _).comp_aemeasurable
      (aestronglyMeasurable_toLp hF).aemeasurable).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (D i))
  · rw [norm_smul]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hC _)

end MemLp

/-! ### Passing to the limit -/

section Limits

variable {m : ℕ}

/-- If bounded random linear forms `M n` converge almost everywhere to `M₀`, then
`∑ᵢ M n (eᵢ) • Dᵢ → ∑ᵢ M₀ (eᵢ) • Dᵢ` in `L²`, by dominated convergence. -/
private theorem tendsto_eLpNorm_sum_smul_sub_of_ae_tendsto
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {M₀ : Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hM : ∀ n, AEStronglyMeasurable (M n) P) {C₁ C₂ : ℝ} (hM₁ : ∀ n ω, ‖M n ω‖ ≤ C₁)
    (hM₂ : ∀ ω, ‖M₀ ω‖ ≤ C₂) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M₀ ω)))
    (D : Fin m → Lp H 2 P) :
    Tendsto (fun n ↦ eLpNorm ((fun ω ↦ ∑ i, M n ω (EuclideanSpace.single i 1) • D i ω) -
      fun ω ↦ ∑ i, M₀ ω (EuclideanSpace.single i 1) • D i ω) 2 P) atTop (𝓝 0) := by
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (q := 2) (by simp)
    (f := fun n ω ↦ ∑ i, M n ω (EuclideanSpace.single i 1) • D i ω)
    (g := fun ω ↦ ∑ i, M₀ ω (EuclideanSpace.single i 1) • D i ω)
    (.of_forall fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp_aestronglyMeasurable (hM n)).smul
        (Lp.aestronglyMeasurable _))
    (memLp_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (D i)).norm) (C := (C₁ + C₂).toNNReal)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) ?_
  · have hCC : 0 ≤ C₁ + C₂ := by
      linarith [(norm_nonneg _).trans (hM₂ ω), (norm_nonneg _).trans (hM₁ n ω)]
    rw [← Finset.sum_sub_distrib, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
    rw [Real.coe_toNNReal _ hCC, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sub_smul, norm_smul, ← sub_apply]
    exact mul_le_mul_of_nonneg_right (((M n ω - M₀ ω).le_opNorm _).trans
      (by simpa using (norm_sub_le _ _).trans (add_le_add (hM₁ n ω) (hM₂ ω)))) (norm_nonneg _)
  · filter_upwards [hlim] with ω hω
    exact tendsto_finsetSum _ fun i _ ↦
      (((ContinuousLinearMap.apply ℝ ℝ _).continuous.tendsto _).comp hω).smul_const _

/-- If bounded random linear forms `M n` converge almost everywhere to `M₀` and `D n i → D₀ i` in
`L²`, then `∑ᵢ M n (eᵢ) • D n i → ∑ᵢ M₀ (eᵢ) • D₀ i` in `L²`. -/
private theorem tendsto_eLpNorm_sum_smul_sub
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {M₀ : Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hM : ∀ n, AEStronglyMeasurable (M n) P) {C₁ C₂ : ℝ} (hM₁ : ∀ n ω, ‖M n ω‖ ≤ C₁)
    (hM₂ : ∀ ω, ‖M₀ ω‖ ≤ C₂) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M₀ ω)))
    {D : ℕ → Fin m → Lp H 2 P} {D₀ : Fin m → Lp H 2 P}
    (hD : ∀ i, Tendsto (fun n ↦ eLpNorm (⇑(D n i) - ⇑(D₀ i)) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun ω ↦ ∑ i, M n ω (EuclideanSpace.single i 1) • D n i ω) -
      fun ω ↦ ∑ i, M₀ ω (EuclideanSpace.single i 1) • D₀ i ω) 2 P) atTop (𝓝 0) := by
  have hsplit (n : ℕ) : ((fun ω ↦ ∑ i, M n ω (EuclideanSpace.single i 1) • D n i ω) -
      fun ω ↦ ∑ i, M₀ ω (EuclideanSpace.single i 1) • D₀ i ω) =
      ∑ i, (fun ω ↦ M n ω (EuclideanSpace.single i 1) • (D n i ω - D₀ i ω)) +
        ((fun ω ↦ ∑ i, M n ω (EuclideanSpace.single i 1) • D₀ i ω) -
          fun ω ↦ ∑ i, M₀ ω (EuclideanSpace.single i 1) • D₀ i ω) := by
    funext ω
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  -- the first part is bounded by `C₁ ∑ᵢ ‖D n i - D₀ i‖₂`
  have h₁ : Tendsto (fun n ↦ eLpNorm (∑ i, fun ω ↦ M n ω (EuclideanSpace.single i 1) •
      (D n i ω - D₀ i ω)) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      (fun n ↦ (eLpNorm_sum_le one_le_two).trans
      (Finset.sum_le_sum fun i _ ↦ eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := ⇑(D n i) - ⇑(D₀ i))
        (c := C₁) (((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp_aestronglyMeasurable
          (hM n)).smul ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)))
        (.of_forall fun ω ↦ ?_) 2))
    · simpa using tendsto_finsetSum (s := Finset.univ) fun i _ ↦
        ENNReal.Tendsto.const_mul (hD i) (Or.inr ENNReal.ofReal_ne_top)
    · rw [Pi.smul_apply', norm_smul]
      exact mul_le_mul_of_nonneg_right (((M n ω).le_opNorm _).trans
        (by simpa using hM₁ n ω)) (norm_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h₁.add (tendsto_eLpNorm_sum_smul_sub_of_ae_tendsto hM hM₁ hM₂ hlim D₀))
    (fun _ ↦ zero_le) fun n ↦ ?_
  rw [hsplit n]
  exact eLpNorm_add_le one_le_two

/-- The `L²` norm of `∑ᵢ |F'ᵢ - Fᵢ|` is at most `∑ᵢ ‖F'ᵢ - Fᵢ‖₂`. -/
private theorem eLpNorm_sum_norm_sub_le (F F' : Fin m → Lp ℝ 2 P) :
    eLpNorm (fun ω ↦ ∑ i, ‖F' i ω - F i ω‖) 2 P ≤ ∑ i, eLpNorm (⇑(F' i) - ⇑(F i)) 2 P := by
  have hsum : (fun ω ↦ ∑ i, ‖F' i ω - F i ω‖) = ∑ i, fun ω ↦ ‖F' i ω - F i ω‖ := by
    funext ω
    simp
  rw [hsum]
  refine (eLpNorm_sum_le (μ := P) one_le_two).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm (⇑(F' i) - ⇑(F i))
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))

/-- A function `φ` with `‖φ′‖ ≤ C` moves functions in `L²` by at most `C ∑ᵢ ‖F'ᵢ - Fᵢ‖₂`. -/
private theorem eLpNorm_comp_toLp_sub_le {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Differentiable ℝ φ) {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) (F F' : Fin m → Lp ℝ 2 P) :
    eLpNorm ((fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F' i ω)) -
      fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) 2 P ≤
      ENNReal.ofReal C * ∑ i, eLpNorm (⇑(F' i) - ⇑(F i)) 2 P := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hφ.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_toLp fun i ↦ Lp.aestronglyMeasurable _)).sub
      (hφ.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_toLp fun i ↦ Lp.aestronglyMeasurable _)))
    (g := fun ω ↦ ∑ i, ‖F' i ω - F i ω‖) (.of_forall fun ω ↦ ?_) 2).trans
    (mul_le_mul_right (eLpNorm_sum_norm_sub_le F F') _)
  have hmv := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun v _ ↦ hφ v)
    (fun v _ ↦ hC v) (Set.mem_univ (WithLp.toLp 2 fun i ↦ F i ω))
    (Set.mem_univ (WithLp.toLp 2 fun i ↦ F' i ω))
  refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← WithLp.toLp_sub]
  exact (PiLp.norm_le_sum_norm _).trans ((le_of_eq (by simp)).trans (Real.le_norm_self _))

/-- Pairs in the graph of the Malliavin derivative are limits of pairs in the smooth graph whose
first components converge almost everywhere. -/
private theorem exists_seq_mem_smoothGraph_tendsto_ae {x : Fin m → Lp ℝ 2 P × Lp H 2 P}
    (hx : ∀ i, x i ∈ malliavinGraph W P) :
    ∃ y : Fin m → ℕ → Lp ℝ 2 P × Lp H 2 P, (∀ i k, y i k ∈ smoothGraph W P) ∧
      (∀ i, Tendsto (y i) atTop (𝓝 (x i))) ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k ↦ (y i k).1 ω) atTop (𝓝 ((x i).1 ω)) := by
  have hx' (i : Fin m) : x i ∈ closure (smoothGraph W P) := by
    rw [← coe_malliavinGraph]
    exact hx i
  choose y hy hlim using fun i ↦ mem_closure_iff_seq_limit.1 (hx' i)
  -- the total error `∑ᵢ |(y i n).1 - (x i).1|` tends to `0` in `L²`
  have he : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∑ i, ‖(y i n).1 ω - (x i).1 ω‖) 2 P) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum (s := Finset.univ) fun i _ ↦
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto _).comp (hlim i)))
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_sum_norm_sub_le (fun i ↦ (x i).1) (fun i ↦ (y i n).1)
  -- along a subsequence it tends to `0` almost everywhere
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (g := 0)
    (f := fun n ω ↦ ∑ i, ‖(y i n).1 ω - (x i).1 ω‖) two_ne_zero
    (by simpa only [sub_zero] using he)).exists_seq_tendsto_ae
  refine ⟨fun i k ↦ y i (ns k), fun i k ↦ hy i _, fun i ↦ (hlim i).comp hns.tendsto_atTop, ?_⟩
  filter_upwards [hae] with ω hω i
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by simpa using hω))
  exact Finset.single_le_sum (f := fun j ↦ ‖(y j (ns k)).1 ω - (x j).1 ω‖)
    (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- The chain rule on the graph of the Malliavin derivative for a smooth `φ` of temperate growth
with bounded derivative: approximate each `x i` by pairs in the smooth graph and pass to an almost
everywhere convergent subsequence. -/
private theorem mk_mem_malliavinGraph_comp_of_hasTemperateGrowth [IsFiniteMeasure P]
    {x : Fin m → Lp ℝ 2 P × Lp H 2 P} (hx : ∀ i, x i ∈ malliavinGraph W P)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : φ.HasTemperateGrowth) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P} {D : Lp H 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
    (hD : D =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)
      (EuclideanSpace.single i 1) • (x i).2 ω) :
    (G, D) ∈ malliavinGraph W P := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hφd : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  obtain ⟨y, hy, hlim, hae⟩ := exists_seq_mem_smoothGraph_tendsto_ae hx
  have hG' (k : ℕ) := memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ (y i k).1) hφd hC
  have hD' (k : ℕ) := memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (y i k).1)
    (fun i ↦ (y i k).2) hC
  refine isClosed_malliavinGraph.mem_of_tendsto (f := fun k ↦ ((hG' k).toLp, (hD' k).toLp))
    (b := atTop) (Tendsto.prodMk_nhds ?_ ?_) (.of_forall fun k ↦ smoothGraph_subset_malliavinGraph
      (mk_mem_smoothGraph_comp (fun i ↦ hy i k) hφ (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)))
  · -- the values converge in `L²` since `φ` is Lipschitz
    have h₁ (i : Fin m) : Tendsto (fun k ↦ eLpNorm (⇑(y i k).1 - ⇑(x i).1) 2 P) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto _).comp (hlim i))
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun i _ ↦ h₁ i)
        (Or.inr ENNReal.ofReal_ne_top) : Tendsto _ _ (𝓝 (ENNReal.ofReal C * ∑ i : Fin m, 0))))
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hG)]
    exact eLpNorm_comp_toLp_sub_le hφd hC _ _
  · -- the derivatives converge in `L²` by dominated convergence
    have hvec : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (WithLp.toLp 2 fun i ↦ (y i k).1 ω :
        EuclideanSpace ℝ (Fin m))) atTop (𝓝 (WithLp.toLp 2 fun i ↦ (x i).1 ω)) := by
      filter_upwards [hae] with ω hω
      exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 hω)
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sum_smul_sub (D := fun k i ↦ (y i k).2) (D₀ := fun i ↦ (x i).2)
      (M := fun k ω ↦ fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (y i k).1 ω))
      (M₀ := fun ω ↦ fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (fun k ↦ (hφ1.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
        (aestronglyMeasurable_toLp fun i ↦ Lp.aestronglyMeasurable _)) (fun _ _ ↦ hC _)
      (fun _ ↦ hC _) ?_ fun i ↦ (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
        ((continuous_snd.tendsto _).comp (hlim i))).congr' ?_
    · filter_upwards [hvec] with ω hω
      exact ((hφ1.continuous_fderiv one_ne_zero).tendsto _).comp hω
    · exact .of_forall fun k ↦ eLpNorm_congr_ae (((MemLp.coeFn_toLp _).sub hD).symm)

/-- **The chain rule on the graph of the Malliavin derivative.** On a finite measure space, let
`(Fᵢ, Dᵢ)`, `i < m`, lie in the graph of the Malliavin derivative and let `φ : ℝᵐ → ℝ` be `C¹` with
bounded derivative. Then `(φ(F), ∑ᵢ ∂ᵢφ(F) Dᵢ)` lies in the graph. -/
theorem mk_mem_malliavinGraph_comp [IsFiniteMeasure P] {x : Fin m → Lp ℝ 2 P × Lp H 2 P}
    (hx : ∀ i, x i ∈ malliavinGraph W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P}
    {D : Lp H 2 P} (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
    (hD : D =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω)
      (EuclideanSpace.single i 1) • (x i).2 ω) :
    (G, D) ∈ malliavinGraph W P := by
  obtain ⟨ψ, C', hψ, hψle, hψC, hψlim⟩ :=
    hφ.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv hC
  have hψ1 (n : ℕ) : ContDiff ℝ 1 (ψ n) := (hψ n).1.of_le (by simp)
  have hmeas : AEStronglyMeasurable (fun ω ↦ (WithLp.toLp 2 fun i ↦ (x i).1 ω :
      EuclideanSpace ℝ (Fin m))) P := aestronglyMeasurable_toLp fun i ↦ Lp.aestronglyMeasurable _
  have hG' (n : ℕ) := memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ (x i).1)
    ((hψ1 n).differentiable one_ne_zero) (hψC n)
  have hD' (n : ℕ) := memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (x i).1)
    (fun i ↦ (x i).2) (hψC n)
  refine isClosed_malliavinGraph.mem_of_tendsto (f := fun n ↦ ((hG' n).toLp, (hD' n).toLp))
    (b := atTop) (Tendsto.prodMk_nhds ?_ ?_) (.of_forall fun n ↦
      mk_mem_malliavinGraph_comp_of_hasTemperateGrowth hx ((hψ n).2.hasTemperateGrowth (hψ n).1)
        (hψC n) (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _))
  · -- the values converge by dominated convergence, with the bound `2 (‖φ(F)‖ + 1)`
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (q := 2) (by simp)
      (f := fun n ω ↦ ψ n (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (g := fun ω ↦ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (.of_forall fun n ↦ (hψ1 n).continuous.comp_aestronglyMeasurable hmeas)
      (((memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ (x i).1) (hφ.differentiable one_ne_zero)
        hC).norm.add (memLp_const 1))) (C := 2) (.of_forall fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ (hψlim _).1)).congr'
        (.of_forall fun n ↦ eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hG).symm)
    set v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ (x i).1 ω
    have h : ‖ψ n v - φ v‖ ≤ 2 * ‖‖φ v‖ + 1‖ := by
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) zero_le_one)]
      linarith [norm_sub_le (ψ n v) (φ v), hψle n v]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h)
  · -- the derivatives converge by dominated convergence
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sum_smul_sub (D := fun _ i ↦ (x i).2) (D₀ := fun i ↦ (x i).2)
      (M := fun n ω ↦ fderiv ℝ (ψ n) (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (M₀ := fun ω ↦ fderiv ℝ φ (WithLp.toLp 2 fun i ↦ (x i).1 ω))
      (fun n ↦ ((hψ1 n).continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hmeas)
      (fun _ _ ↦ hψC _ _) (fun _ ↦ hC _) (.of_forall fun ω ↦ (hψlim _).2) fun i ↦ by
        simp).congr' (.of_forall fun n ↦ eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hD).symm)

end Limits

/-! ### The chain rule -/

variable {m : ℕ}

/-- **The chain rule, membership.** On a finite measure space, for `F₁, …, Fₘ ∈ 𝔻^{1,2}` and
`φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative, `φ(F₁, …, Fₘ) ∈ 𝔻^{1,2}`. -/
theorem mem_sobolev12_comp [IsFiniteMeasure P] {F : Fin m → Lp ℝ 2 P}
    (hF : ∀ i, F i ∈ sobolev12 W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) : G ∈ sobolev12 W P :=
  mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨_, mk_mem_malliavinGraph_comp
    (x := fun i ↦ (F i, malliavinDeriv W P (F i)))
    (fun i ↦ mk_malliavinDeriv_mem_malliavinGraph (hF i)) hφ hC hG
    (memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (F i))
      (fun i ↦ malliavinDeriv W P (F i)) hC (p := 2)).coeFn_toLp⟩

/-- **The chain rule for the Malliavin derivative.** For an isonormal process on a complete `H`,
`F₁, …, Fₘ ∈ 𝔻^{1,2}` and `φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative,
`D φ(F₁, …, Fₘ) = ∑ᵢ ∂ᵢφ(F₁, …, Fₘ) DFᵢ`. -/
theorem IsIsonormal.malliavinDeriv_comp [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Fin m → Lp ℝ 2 P} (hF : ∀ i, F i ∈ sobolev12 W P) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : ∀ v, ‖fderiv ℝ φ v‖ ≤ C) {G : Lp ℝ 2 P}
    (hG : G =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) :
    malliavinDeriv W P G =ᵐ[P] fun ω ↦ ∑ i, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ F i ω)
      (EuclideanSpace.single i 1) • malliavinDeriv W P (F i) ω := by
  have := hW.isProbabilityMeasure
  have hD := memLp_sum_fderiv_smul (fun i ↦ Lp.aestronglyMeasurable (F i))
    (fun i ↦ malliavinDeriv W P (F i)) hC (p := 2)
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph (mk_mem_malliavinGraph_comp
    (x := fun i ↦ (F i, malliavinDeriv W P (F i)))
    (fun i ↦ mk_malliavinDeriv_mem_malliavinGraph (hF i)) hφ hC hG hD.coeFn_toLp)]
  exact hD.coeFn_toLp

end TauCeti
