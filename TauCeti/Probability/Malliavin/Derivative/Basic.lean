/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import TauCeti.Probability.Malliavin.Cylinder
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.ToL2
import TauCeti.Probability.Malliavin.Exponential

/-!
# The Malliavin derivative and the Sobolev space `𝔻^{1,2}`

Let `W : H → Ω → ℝ` be an isonormal Gaussian process. On a smooth cylinder functional
`F = f (W h₁, …, W hₙ)`, with `f` smooth with derivatives of polynomial growth, the Malliavin
derivative is the gradient `DF = ∑ᵢ ∂ᵢ f (W h₁, …, W hₙ) hᵢ` (`TauCeti.cylinderGrad`). This file
closes that operator: for complete `H`, the closure in `L²(P) × L²(P; H)` of the span of the
pairs `(F, DF)` is the graph of a function, its domain is the Sobolev space `𝔻^{1,2}`, and the
function is the Malliavin derivative `D : 𝔻^{1,2} → L²(P; H)`. Gaussian integration by parts
passes to the closure, so `E⟪DF, h⟫ = E[F W h]` on all of `𝔻^{1,2}`.

## Main definitions

* `TauCeti.smoothGraph W P`: the pairs `(F, DF)` of `L²` classes of smooth cylinder functionals
  and their gradients.
* `TauCeti.malliavinGraph W P`: the closure of the span of `TauCeti.smoothGraph W P`.
* `TauCeti.sobolev12 W P`: the Sobolev space `𝔻^{1,2}`, the first projection of the graph.
* `TauCeti.malliavinDeriv W P F`: the Malliavin derivative of `F ∈ 𝔻^{1,2}`, and `0` outside
  `𝔻^{1,2}`.

## Main results

The closability results and everything derived from them (uniqueness of the derivative, the
derivative of a cylinder functional, linearity, measurability of `DF`) assume `[CompleteSpace H]`.

* `TauCeti.exists_common_cylinder_of_mem_smoothGraph`: finitely many pairs of the smooth graph
  share one family of coordinates.
* `TauCeti.mk_mem_smoothGraph_comp`: the chain rule on the smooth graph, for `φ` smooth with
  derivatives of polynomial growth.
* `TauCeti.coe_malliavinGraph`: the smooth graph is a subspace
  (`TauCeti.zero_mem_smoothGraph`, `TauCeti.add_mem_smoothGraph`, `TauCeti.smul_mem_smoothGraph`),
  so the graph of the Malliavin derivative is its closure.
* `TauCeti.IsIsonormal.malliavinGraph_closable`: if `(0, G)` lies in the closed graph then
  `G = 0`, so the closed graph is the graph of a function.
* `TauCeti.IsIsonormal.mem_malliavinGraph_iff`: `(F, G)` lies in the closed graph exactly when
  `F ∈ 𝔻^{1,2}` and `DF = G`.
* `TauCeti.IsIsonormal.mem_sobolev12_of_ae_eq` and
  `TauCeti.IsIsonormal.malliavinDeriv_ae_eq_cylinderGrad`: a smooth cylinder functional lies in
  `𝔻^{1,2}`, and its derivative is the gradient formula, whatever profile represents it.
* `TauCeti.IsIsonormal.integral_mul_inner_malliavinDeriv`: product integration by parts,
  `E[G ⟪DF, h⟫] = E[-F ⟪DG, h⟫ + FG W h]` for `F ∈ 𝔻^{1,2}` and a smooth cylinder functional `G`.
* `TauCeti.IsIsonormal.integral_inner_malliavinDeriv`: `E⟪DF, h⟫ = E[F W h]` for `F ∈ 𝔻^{1,2}`.
* `TauCeti.IsIsonormal.malliavinDeriv_add`, `TauCeti.IsIsonormal.malliavinDeriv_smul` and
  `TauCeti.IsIsonormal.malliavinDeriv_sum`: the derivative is linear on `𝔻^{1,2}`.
* `TauCeti.IsIsonormal.sobolev12_le_gaussianL2` and `TauCeti.IsIsonormal.malliavinDeriv_mem_lpMeas`:
  `F` and `DF` are functionals of `W`; `TauCeti.IsIsonormal.topologicalClosure_sobolev12`:
  `𝔻^{1,2}` is dense in the square-integrable functionals of `W`.

## Implementation notes

The product integration-by-parts formula for smooth cylinder functionals
(`TauCeti.IsIsonormal.integral_mul_inner_cylinderGrad`) says that, for each smooth cylinder `G`
and each `h`, a continuous linear functional on `L²(P) × L²(P; H)` vanishes on the smooth graph;
it then vanishes on the closed graph. At `(0, G')` this gives `E[G ⟪G', h⟫] = 0` for every smooth
cylinder `G`, in particular for every power `(W k) ^ n`. Since the closed graph consists of
functionals of `W`, polynomials are total
(`TauCeti.IsIsonormal.ae_eq_zero_of_forall_integral_mul_pow_eq_zero`), so every coordinate
`⟪G', h⟫` vanishes, and so does `G'`, being almost surely separably valued. Completeness of `H` is
used for the measurability of the limits in `L²(P; H)` and to represent dual vectors by inner
products. Nualart argues through the density of bounded smooth cylinder functionals instead.

Closability says that the closed graph satisfies the hypothesis of Mathlib's
`Submodule.toLinearPMap`, which would make it a partially defined linear map. The derivative is
instead a total function on `L²(P)` with value `0` outside `𝔻^{1,2}`, so that statements about it
need no domain coercions; its linearity on `𝔻^{1,2}` is `TauCeti.IsIsonormal.malliavinDeriv_add`,
`TauCeti.IsIsonormal.malliavinDeriv_smul` and their consequences for `0`, negation, subtraction
and finite sums.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Proposition 1.2.1, p. 26, and the definition of `𝔻^{1,2}`, p. 27.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.3.4, p. 29, and Remark 2.3.6, p. 30.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- The **smooth graph**: the pairs `(F, DF)` in `L²(P) × L²(P; H)` where `F` is the class of a
smooth cylinder functional `f (W k₁, …, W kₙ)`, with `f` smooth with derivatives of polynomial
growth, and `DF` is the class of its gradient `∑ᵢ ∂ᵢ f (W k₁, …, W kₙ) kᵢ`. -/
def smoothGraph (W : H → Ω → ℝ) (P : Measure Ω) : Set (Lp ℝ 2 P × Lp H 2 P) :=
  {x | ∃ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ), f.HasTemperateGrowth ∧
    x.1 =ᵐ[P] (fun ω ↦ f (wVec W k ω)) ∧ x.2 =ᵐ[P] cylinderGrad W k f}

/-- Membership in the smooth graph. -/
theorem mem_smoothGraph_iff {x : Lp ℝ 2 P × Lp H 2 P} :
    x ∈ smoothGraph W P ↔ ∃ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      f.HasTemperateGrowth ∧ x.1 =ᵐ[P] (fun ω ↦ f (wVec W k ω)) ∧
        x.2 =ᵐ[P] cylinderGrad W k f :=
  Iff.rfl

/-- The **graph of the Malliavin derivative**: the closure in `L²(P) × L²(P; H)` of the span of
the smooth graph. For an isonormal process on a complete `H` it is the graph of a function
(`TauCeti.IsIsonormal.malliavinGraph_closable`). -/
noncomputable def malliavinGraph (W : H → Ω → ℝ) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 P × Lp H 2 P) :=
  (Submodule.span ℝ (smoothGraph W P)).topologicalClosure

/-- The **Sobolev space** `𝔻^{1,2}`: the classes `F` such that `(F, G)` lies in the graph of the
Malliavin derivative for some `G`. -/
noncomputable def sobolev12 (W : H → Ω → ℝ) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) :=
  (malliavinGraph W P).map (LinearMap.fst ℝ _ _)

open Classical in
/-- The **Malliavin derivative** `DF ∈ L²(P; H)` of `F ∈ 𝔻^{1,2}`, read off the graph
`TauCeti.malliavinGraph W P`, and `0` outside `𝔻^{1,2}`. -/
noncomputable def malliavinDeriv (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) : Lp H 2 P :=
  if h : ∃ G, (F, G) ∈ malliavinGraph W P then h.choose else 0

/-- The smooth graph lies in the graph of the Malliavin derivative. -/
theorem smoothGraph_subset_malliavinGraph : smoothGraph W P ⊆ malliavinGraph W P :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

/-- The graph of the Malliavin derivative is closed. -/
theorem isClosed_malliavinGraph : IsClosed (malliavinGraph W P : Set (Lp ℝ 2 P × Lp H 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- The graph of the Malliavin derivative is contained in every closed submodule containing the
smooth graph. -/
theorem malliavinGraph_le {S : Submodule ℝ (Lp ℝ 2 P × Lp H 2 P)} (hS : smoothGraph W P ⊆ S)
    (hSc : IsClosed (S : Set (Lp ℝ 2 P × Lp H 2 P))) : malliavinGraph W P ≤ S :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hS) hSc

/-- `F ∈ 𝔻^{1,2}` exactly when `(F, G)` lies in the graph of the Malliavin derivative for
some `G`. -/
theorem mem_sobolev12_iff_exists_mem_malliavinGraph {F : Lp ℝ 2 P} :
    F ∈ sobolev12 W P ↔ ∃ G, (F, G) ∈ malliavinGraph W P := by
  simp [sobolev12]

/-- For `F ∈ 𝔻^{1,2}`, the pair `(F, DF)` lies in the graph of the Malliavin derivative. -/
theorem mk_malliavinDeriv_mem_malliavinGraph {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) :
    (F, malliavinDeriv W P F) ∈ malliavinGraph W P := by
  have h := mem_sobolev12_iff_exists_mem_malliavinGraph.1 hF
  simpa only [malliavinDeriv, h, dite_true] using h.choose_spec

/-- Outside `𝔻^{1,2}` the Malliavin derivative is `0`. -/
theorem malliavinDeriv_of_notMem {F : Lp ℝ 2 P} (hF : F ∉ sobolev12 W P) :
    malliavinDeriv W P F = 0 := by
  simp only [malliavinDeriv, mem_sobolev12_iff_exists_mem_malliavinGraph.not.1 hF, dite_false]

/-- A constant, with the derivative `0`, lies in the graph of the Malliavin derivative. -/
theorem mk_zero_mem_malliavinGraph_of_ae_eq_const {c : ℝ} {F : Lp ℝ 2 P}
    (hF : F =ᵐ[P] fun _ ↦ c) : (F, (0 : Lp H 2 P)) ∈ malliavinGraph W P := by
  refine smoothGraph_subset_malliavinGraph ⟨0, Fin.elim0, fun _ ↦ c, .const c, hF, ?_⟩
  exact (Lp.coeFn_zero H 2 P).trans (.of_forall fun ω ↦ by simp [cylinderGrad_def])

/-- A constant lies in `𝔻^{1,2}`. -/
theorem mem_sobolev12_of_ae_eq_const {c : ℝ} {F : Lp ℝ 2 P} (hF : F =ᵐ[P] fun _ ↦ c) :
    F ∈ sobolev12 W P :=
  mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨0, mk_zero_mem_malliavinGraph_of_ae_eq_const hF⟩

/-! ### The smooth graph is a subspace -/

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
      A i v j = v (e ⟨i, j⟩) := by
    simp [A]
  have hK (i : ι) (j : Fin (n i)) : K (e ⟨i, j⟩) = k i j := by
    simp only [K, Sigma.uncurry]
    rw [Equiv.symm_apply_apply]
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

/-- The product of two pairs of the smooth graph lies in the smooth graph, with the product rule
for the gradients. -/
theorem mk_mem_smoothGraph_mul {x y : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ smoothGraph W P)
    (hy : y ∈ smoothGraph W P) {FG : Lp ℝ 2 P} {D : Lp H 2 P}
    (hFG : FG =ᵐ[P] fun ω ↦ x.1 ω * y.1 ω)
    (hD : D =ᵐ[P] fun ω ↦ x.1 ω • y.2 ω + y.1 ω • x.2 ω) :
    (FG, D) ∈ smoothGraph W P := by
  have hxy : ∀ i : Fin 2, ![x, y] i ∈ smoothGraph W P := by
    intro i
    fin_cases i <;> simp [hx, hy]
  obtain ⟨N, K, g, hg, h₁, h₂⟩ :=
    exists_common_cylinder_of_mem_smoothGraph (W := W) hxy
  refine mem_smoothGraph_iff.2 ⟨N, K, fun v ↦ g 0 v * g 1 v, (hg 0).mul (hg 1), ?_, ?_⟩
  · filter_upwards [hFG, h₁ 0, h₁ 1] with ω hω hxω hyω
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxω hyω
    rw [hω, hxω, hyω]
  · filter_upwards [hD, h₁ 0, h₁ 1, h₂ 0, h₂ 1] with ω hω hxω hyω hDx hDy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxω hyω hDx hDy
    have hf : DifferentiableAt ℝ (g 0) (wVec W K ω) :=
      ((hg 0).1.differentiable (by simp)).differentiableAt
    have hg' : DifferentiableAt ℝ (g 1) (wVec W K ω) :=
      ((hg 1).1.differentiable (by simp)).differentiableAt
    rw [hω, cylinderGrad_mul W K hf hg', hxω, hyω, hDx, hDy]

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

namespace IsIsonormal

/-- A smooth cylinder functional and its gradient lie in the smooth graph. -/
theorem mk_mem_smoothGraph (hW : IsIsonormal W P) {n : ℕ} (k : Fin n → H)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f.HasTemperateGrowth) {F : Lp ℝ 2 P}
    (hF : F =ᵐ[P] fun ω ↦ f (wVec W k ω)) :
    (F, (hW.memLp_cylinderGrad k hf (p := 2) ENNReal.ofNat_ne_top).toLp (cylinderGrad W k f)) ∈
      smoothGraph W P :=
  ⟨n, k, f, hf, hF, (hW.memLp_cylinderGrad k hf (p := 2) ENNReal.ofNat_ne_top).coeFn_toLp⟩

/-- A smooth cylinder functional lies in `𝔻^{1,2}`. -/
theorem mem_sobolev12_of_ae_eq (hW : IsIsonormal W P) {n : ℕ} (k : Fin n → H)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f.HasTemperateGrowth) {F : Lp ℝ 2 P}
    (hF : F =ᵐ[P] fun ω ↦ f (wVec W k ω)) : F ∈ sobolev12 W P :=
  mem_sobolev12_iff_exists_mem_malliavinGraph.2
    ⟨_, smoothGraph_subset_malliavinGraph (hW.mk_mem_smoothGraph k hf hF)⟩

/-- **Product integration by parts on the closed graph.** For `(F, G)` in the graph of the
Malliavin derivative and a smooth cylinder functional `g (W l₁, …, W lₘ)`,
`E[g ⟪G, h⟫] = E[-F ⟪Dg, h⟫ + F g W h]`. -/
private theorem integral_mul_inner_of_mem_malliavinGraph {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hW : IsIsonormal W P) (l : κ → H) {g : EuclideanSpace ℝ κ → ℝ}
    (hg : g.HasTemperateGrowth) (h : H) {x : Lp ℝ 2 P × Lp H 2 P}
    (hx : x ∈ malliavinGraph W P) :
    ∫ ω, g (wVec W l ω) * ⟪x.2 ω, h⟫ ∂P =
      ∫ ω, -(x.1 ω * ⟪cylinderGrad W l g ω, h⟫) + x.1 ω * g (wVec W l ω) * W h ω ∂P := by
  have hg4 := hW.memLp_comp_wVec_of_hasTemperateGrowth l hg (p := 4) (by norm_num)
  have hW4 : MemLp (W h) 4 P :=
    (hW.hasLaw h).memLp_comp (memLp_id_gaussianReal' (4 : ℝ≥0∞) (by norm_num))
  have hA : MemLp (fun ω ↦ g (wVec W l ω) • h) 2 P :=
    (hW.memLp_comp_wVec_of_hasTemperateGrowth l hg (p := 2) ENNReal.ofNat_ne_top).smul
      (memLp_top_const h)
  have hB : MemLp (fun ω ↦ g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) 2 P :=
    (hg4.mul hW4).sub (hW.memLp_inner_cylinderGrad l hg h ENNReal.ofNat_ne_top)
  -- The functional `x ↦ E[g ⟪x.2, h⟫] - E[x.1 (g W h - ⟪Dg, h⟫)]`.
  let Λ : Lp ℝ 2 P × Lp H 2 P →L[ℝ] ℝ :=
    (innerSL ℝ (hA.toLp _)).comp (ContinuousLinearMap.snd ℝ _ _) -
      (innerSL ℝ (hB.toLp _)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hΛ (y : Lp ℝ 2 P × Lp H 2 P) : Λ y =
      ∫ ω, g (wVec W l ω) * ⟪y.2 ω, h⟫ ∂P - ∫ ω, -(y.1 ω * ⟪cylinderGrad W l g ω, h⟫) +
        y.1 ω * g (wVec W l ω) * W h ω ∂P := by
    simp only [Λ, sub_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hA.coeFn_toLp] with ω hω
      rw [hω, real_inner_smul_left, real_inner_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hB.coeFn_toLp] with ω hω
      rw [hω, Real.inner_apply]
      ring
  -- `Λ` vanishes on the smooth graph by product integration by parts, hence on its closure.
  have hker : malliavinGraph W P ≤ LinearMap.ker (Λ : Lp ℝ 2 P × Lp H 2 P →ₗ[ℝ] ℝ) := by
    refine malliavinGraph_le (fun y hy ↦ ?_) (ContinuousLinearMap.isClosed_ker Λ)
    obtain ⟨n, k, f, hf, h₁, h₂⟩ := hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΛ, sub_eq_zero]
    calc ∫ ω, g (wVec W l ω) * ⟪y.2 ω, h⟫ ∂P
        = ∫ ω, g (wVec W l ω) * ⟪cylinderGrad W k f ω, h⟫ ∂P :=
          integral_congr_ae (by filter_upwards [h₂] with ω hω; rw [hω])
      _ = ∫ ω, -(f (wVec W k ω) * ⟪cylinderGrad W l g ω, h⟫) +
          f (wVec W k ω) * g (wVec W l ω) * W h ω ∂P :=
          hW.integral_mul_inner_cylinderGrad k l hf hg h
      _ = _ := integral_congr_ae (by filter_upwards [h₁] with ω hω; rw [hω])
  exact sub_eq_zero.1 ((hΛ x).symm.trans (hker hx))

/-- **Product integration by parts on `𝔻^{1,2}`.** For `F ∈ 𝔻^{1,2}` and a smooth cylinder
functional `G = g (W l₁, …, W lₘ)` with profile of temperate growth,
`E[G ⟪DF, h⟫] = E[-F ⟪DG, h⟫ + FG W h]`. -/
theorem integral_mul_inner_malliavinDeriv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hW : IsIsonormal W P) (l : κ → H) {g : EuclideanSpace ℝ κ → ℝ} (hg : g.HasTemperateGrowth)
    (h : H) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) :
    ∫ ω, g (wVec W l ω) * ⟪malliavinDeriv W P F ω, h⟫ ∂P =
      ∫ ω, -(F ω * ⟪cylinderGrad W l g ω, h⟫) + F ω * g (wVec W l ω) * W h ω ∂P :=
  hW.integral_mul_inner_of_mem_malliavinGraph l hg h (mk_malliavinDeriv_mem_malliavinGraph hF)

/-- **Gaussian integration by parts on `𝔻^{1,2}`.** For `F ∈ 𝔻^{1,2}` and every `h`,
`E⟪DF, h⟫ = E[F W h]`. -/
theorem integral_inner_malliavinDeriv (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (h : H) :
    ∫ ω, ⟪malliavinDeriv W P F ω, h⟫ ∂P = ∫ ω, F ω * W h ω ∂P := by
  simpa [cylinderGrad_def] using hW.integral_mul_inner_malliavinDeriv (κ := Fin 0) Fin.elim0
    (g := fun _ ↦ 1) (Function.HasTemperateGrowth.const 1) h hF

/-- The first component of a pair in the graph of the Malliavin derivative is a functional
of `W`. -/
private theorem fst_mem_gaussianL2_of_mem_malliavinGraph (hW : IsIsonormal W P)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) : x.1 ∈ gaussianL2 W P := by
  refine malliavinGraph_le (S := (gaussianL2 W P).comap (LinearMap.fst ℝ _ _)) (fun y hy ↦ ?_)
    ((isClosed_gaussianL2 hW.isonormalSigma_le).preimage continuous_fst) hx
  obtain ⟨n, k, f, hf, h₁, -⟩ := hy
  exact mem_gaussianL2_iff.2 <| AEStronglyMeasurable.congr
    (hf.1.continuous.measurable.comp (measurable_isonormalSigma_wVec W k)).aestronglyMeasurable
    h₁.symm

/-- For complete `H`, the second component of a pair in the graph of the Malliavin derivative
is a functional of `W`. -/
private theorem snd_mem_lpMeas_of_mem_malliavinGraph [CompleteSpace H] (hW : IsIsonormal W P)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) :
    x.2 ∈ lpMeas H ℝ (isonormalSigma W) 2 P := by
  refine malliavinGraph_le (S := (lpMeas H ℝ (isonormalSigma W) 2 P).comap (LinearMap.snd ℝ _ _))
    (fun y hy ↦ ?_) ((isClosed_lpMeas hW.isonormalSigma_le).preimage continuous_snd) hx
  obtain ⟨n, k, f, hf, -, h₂⟩ := hy
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
      ∑ i, fderiv ℝ f v (EuclideanSpace.single i 1) • k i := by
    have := hf.1.continuous_fderiv (by simp)
    fun_prop
  rw [funext (cylinderGrad_def W k f)] at h₂
  exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).2 <| AEStronglyMeasurable.congr
    (hcont.comp_stronglyMeasurable
      (measurable_isonormalSigma_wVec W k).stronglyMeasurable).aestronglyMeasurable h₂.symm

/-- `𝔻^{1,2}` consists of functionals of `W`. -/
theorem sobolev12_le_gaussianL2 (hW : IsIsonormal W P) : sobolev12 W P ≤ gaussianL2 W P := by
  rintro _ ⟨x, hx, rfl⟩
  exact hW.fst_mem_gaussianL2_of_mem_malliavinGraph hx

/-- **Density of `𝔻^{1,2}`.** The closure of `𝔻^{1,2}` in `L²(P)` is the space of
square-integrable functionals of `W`. -/
theorem topologicalClosure_sobolev12 (hW : IsIsonormal W P) :
    (sobolev12 W P).topologicalClosure = gaussianL2 W P := by
  set K := (sobolev12 W P).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hK : K ≤ gaussianL2 W P := Submodule.topologicalClosure_minimal _ hW.sobolev12_le_gaussianL2
    (isClosed_gaussianL2 hW.isonormalSigma_le)
  suffices K.orthogonal ⊓ gaussianL2 W P = ⊥ by
    simpa only [this, sup_bot_eq] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hK
  -- A functional orthogonal to `𝔻^{1,2}` is orthogonal to every power `(W h) ^ n`.
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  refine Lp.eq_zero_iff_ae_eq_zero.2 <| hW.ae_eq_zero_of_forall_integral_mul_pow_eq_zero
    (mem_gaussianL2_iff.1 hv.2) (Lp.memLp v) fun h n ↦ ?_
  have hf := (EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasTemperateGrowth.pow n
  have hmem := hW.memLp_comp_wVec_of_hasTemperateGrowth ![h] hf (p := 2) ENNReal.ofNat_ne_top
  have horth := (Submodule.mem_orthogonal' K v).1 hv.1 _
    (Submodule.le_topologicalClosure _ (hW.mem_sobolev12_of_ae_eq ![h] hf hmem.coeFn_toL2))
  rw [← horth, hmem.toL2_eq_toLp, L2.inner_toLp]
  simp only [Real.inner_apply, EuclideanSpace.coe_proj, Pi.pow_apply, wVec_apply,
    Matrix.cons_val_fin_one]

/-- For complete `H`, the Malliavin derivative is a functional of `W`. -/
theorem malliavinDeriv_mem_lpMeas [CompleteSpace H] (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    malliavinDeriv W P F ∈ lpMeas H ℝ (isonormalSigma W) 2 P := by
  by_cases hF : F ∈ sobolev12 W P
  · exact hW.snd_mem_lpMeas_of_mem_malliavinGraph (mk_malliavinDeriv_mem_malliavinGraph hF)
  · rw [malliavinDeriv_of_notMem hF]
    exact zero_mem _

/-- **Closability of the Malliavin derivative.** For an isonormal process on a complete `H`, if
`(0, G)` lies in the closure of the span of the smooth graph, `TauCeti.malliavinGraph W P`, then
`G = 0`: this closure is the graph of a function. -/
theorem malliavinGraph_closable [CompleteSpace H] (hW : IsIsonormal W P) {G : Lp H 2 P}
    (hG : (0, G) ∈ malliavinGraph W P) : G = 0 := by
  have := hW.isProbabilityMeasure
  have hGσ : AEStronglyMeasurable[isonormalSigma W] G P :=
    mem_lpMeas_iff_aestronglyMeasurable.1 (hW.snd_mem_lpMeas_of_mem_malliavinGraph hG)
  -- Each coordinate `⟪h, G⟫` is orthogonal to every power `(W k) ^ n`, hence vanishes.
  have hcoord (h : H) : (fun ω ↦ ⟪h, G ω⟫) =ᵐ[P] 0 := by
    refine hW.ae_eq_zero_of_forall_integral_mul_pow_eq_zero
      (AEStronglyMeasurable.inner (m := isonormalSigma W) aestronglyMeasurable_const hGσ)
      ((Lp.memLp G).const_inner h) fun k n ↦ ?_
    have hibp := hW.integral_mul_inner_of_mem_malliavinGraph ![k]
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasTemperateGrowth.pow
        n) h hG
    -- The right-hand side vanishes: the representative of the class `0` is the zero function
    -- (`MeasureTheory.AEEqFun.coeFn_zero_eq`), so the integrand is `0` at every point.
    have hzero := hibp.trans <| integral_eq_zero_of_ae <| .of_forall fun ω ↦ by simp
    simpa [mul_comm, real_inner_comm] using hzero
  -- An almost surely separably valued random variable with vanishing coordinates vanishes.
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  obtain ⟨t, ht, hGt⟩ := (Lp.aestronglyMeasurable G).isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht (fun c ↦ ?_) hGt
  simpa only [InnerProductSpace.toDual_symm_apply] using
    hcoord ((InnerProductSpace.toDual ℝ H).symm c)

/-- For an isonormal process on a complete `H`, the Malliavin derivative of `F` is the unique
`G` with `(F, G)` in the closed graph. -/
theorem malliavinDeriv_eq_of_mem_malliavinGraph [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} {G : Lp H 2 P} (hFG : (F, G) ∈ malliavinGraph W P) :
    malliavinDeriv W P F = G := by
  have h := (malliavinGraph W P).sub_mem
    (mk_malliavinDeriv_mem_malliavinGraph
      (mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨G, hFG⟩)) hFG
  rw [Prod.mk_sub_mk, sub_self] at h
  exact sub_eq_zero.1 (hW.malliavinGraph_closable h)

/-- For an isonormal process on a complete `H`, `(F, G)` lies in the graph of the Malliavin
derivative exactly when `F ∈ 𝔻^{1,2}` and `DF = G`. -/
theorem mem_malliavinGraph_iff [CompleteSpace H] (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    {G : Lp H 2 P} :
    (F, G) ∈ malliavinGraph W P ↔ F ∈ sobolev12 W P ∧ malliavinDeriv W P F = G :=
  ⟨fun h ↦ ⟨mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨G, h⟩,
      hW.malliavinDeriv_eq_of_mem_malliavinGraph h⟩,
    fun ⟨hF, hG⟩ ↦ hG ▸ mk_malliavinDeriv_mem_malliavinGraph hF⟩

/-- **The derivative of a smooth cylinder functional.** For an isonormal process on a complete
`H`, the Malliavin derivative of the class of `f (W k₁, …, W kₙ)` is its gradient
`∑ᵢ ∂ᵢ f (W k₁, …, W kₙ) kᵢ`, whatever profile `f` represents the class. -/
theorem malliavinDeriv_ae_eq_cylinderGrad [CompleteSpace H] (hW : IsIsonormal W P) {n : ℕ}
    (k : Fin n → H) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f.HasTemperateGrowth)
    {F : Lp ℝ 2 P} (hF : F =ᵐ[P] fun ω ↦ f (wVec W k ω)) :
    malliavinDeriv W P F =ᵐ[P] cylinderGrad W k f := by
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph
    (smoothGraph_subset_malliavinGraph (hW.mk_mem_smoothGraph k hf hF))]
  exact MemLp.coeFn_toLp _

/-- The Malliavin derivative of a constant is `0`. -/
theorem malliavinDeriv_of_ae_eq_const [CompleteSpace H] (hW : IsIsonormal W P) {c : ℝ}
    {F : Lp ℝ 2 P} (hF : F =ᵐ[P] fun _ ↦ c) : malliavinDeriv W P F = 0 :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (mk_zero_mem_malliavinGraph_of_ae_eq_const hF)

/-- The Malliavin derivative is additive on `𝔻^{1,2}`. -/
theorem malliavinDeriv_add [CompleteSpace H] (hW : IsIsonormal W P) {F G : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (hG : G ∈ sobolev12 W P) :
    malliavinDeriv W P (F + G) = malliavinDeriv W P F + malliavinDeriv W P G :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (by
    simpa using add_mem (mk_malliavinDeriv_mem_malliavinGraph hF)
      (mk_malliavinDeriv_mem_malliavinGraph hG))

/-- The Malliavin derivative commutes with scalar multiplication on `𝔻^{1,2}`. -/
theorem malliavinDeriv_smul [CompleteSpace H] (hW : IsIsonormal W P) (c : ℝ) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) : malliavinDeriv W P (c • F) = c • malliavinDeriv W P F :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (by
    simpa using (malliavinGraph W P).smul_mem c (mk_malliavinDeriv_mem_malliavinGraph hF))

/-- The Malliavin derivative of `0` is `0`. -/
@[simp]
theorem malliavinDeriv_zero [CompleteSpace H] (hW : IsIsonormal W P) :
    malliavinDeriv W P 0 = 0 :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (zero_mem _)

/-- The Malliavin derivative commutes with negation on `𝔻^{1,2}`. -/
theorem malliavinDeriv_neg [CompleteSpace H] (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) : malliavinDeriv W P (-F) = -malliavinDeriv W P F :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (by
    simpa using neg_mem (mk_malliavinDeriv_mem_malliavinGraph hF))

/-- The Malliavin derivative commutes with subtraction on `𝔻^{1,2}`. -/
theorem malliavinDeriv_sub [CompleteSpace H] (hW : IsIsonormal W P) {F G : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (hG : G ∈ sobolev12 W P) :
    malliavinDeriv W P (F - G) = malliavinDeriv W P F - malliavinDeriv W P G :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (by
    simpa using sub_mem (mk_malliavinDeriv_mem_malliavinGraph hF)
      (mk_malliavinDeriv_mem_malliavinGraph hG))

/-- The Malliavin derivative of a finite sum of elements of `𝔻^{1,2}` is the sum of their
derivatives. -/
theorem malliavinDeriv_sum [CompleteSpace H] (hW : IsIsonormal W P) {ι : Type*} (s : Finset ι)
    {F : ι → Lp ℝ 2 P} (hF : ∀ i ∈ s, F i ∈ sobolev12 W P) :
    malliavinDeriv W P (∑ i ∈ s, F i) = ∑ i ∈ s, malliavinDeriv W P (F i) := by
  refine hW.malliavinDeriv_eq_of_mem_malliavinGraph ?_
  have h := sum_mem fun i hi ↦ mk_malliavinDeriv_mem_malliavinGraph (hF i hi)
  rwa [← prod_mk_sum] at h

end IsIsonormal

end TauCeti
