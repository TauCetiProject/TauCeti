/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Cylinder
public import TauCeti.MeasureTheory.Function.L2Space.ToL2
import Mathlib.LinearAlgebra.LinearPMap
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# The closed Malliavin derivative and the Sobolev space `𝔻^{1,2}`

Let `W : H → Ω → ℝ` be an isonormal Gaussian process. The pairs `(F, DF)` in
`L²(Ω) × L²(Ω; H)` of a smooth cylinder functional `F = f (W h₁, …, W hₙ)` and its gradient
`DF = ∑ᵢ ∂ᵢ f (W h₁, …, W hₙ) hᵢ`, with `f` of temperate growth, form the *smooth graph*. The
closure of its span is the graph of the closed Malliavin derivative: it contains no pair `(0, G)`
with `G ≠ 0` (closability), so it is the graph of a linear map `D` defined on its first
projection, the Sobolev space `𝔻^{1,2}`.

## Main definitions

* `TauCeti.smoothGraph W P`: the pairs `(F, DF)` of smooth cylinder functionals.
* `TauCeti.malliavinGraph W P`: the closure of the span of the smooth graph.
* `TauCeti.sobolev12 W P`: the Sobolev space `𝔻^{1,2}`, the first projection of the graph.
* `TauCeti.malliavinDeriv W P F`: the Malliavin derivative of `F ∈ 𝔻^{1,2}`, and `0` outside.

## Main results

* `TauCeti.IsIsonormal.integral_mul_inner_eq_of_mem_malliavinGraph`: the product integration by
  parts `E[G ⟪DF, h⟫] = E[F (G W h - ⟪DG, h⟫)]` for `(F, DF)` in the graph and `G` a smooth
  cylinder functional.
* `TauCeti.IsIsonormal.malliavinGraph_closable`: closability, `(0, G)` in the graph forces
  `G = 0`.
* `TauCeti.IsIsonormal.mem_malliavinGraph_iff`: the graph is the graph of `malliavinDeriv` on
  `𝔻^{1,2}`.
* `TauCeti.IsIsonormal.malliavinDeriv_add`, `TauCeti.IsIsonormal.malliavinDeriv_smul`: the
  derivative is linear on `𝔻^{1,2}`; `TauCeti.malliavinDeriv_of_notMem`: it is `0` outside.
* `TauCeti.IsIsonormal.malliavinDeriv_cylinder`: a smooth cylinder functional lies in `𝔻^{1,2}`
  and its derivative is the gradient formula, whatever representation is chosen.
* `TauCeti.IsIsonormal.integral_inner_malliavinDeriv`: integration by parts
  `E⟪DF, h⟫ = E[F W h]` on `𝔻^{1,2}`.

## Implementation notes

For a fixed smooth cylinder functional `G` and `h ∈ H`, both sides of the product integration
by parts are continuous linear functionals of `(F, DF)`, namely inner products with fixed elements
of `L²`; they agree on the smooth graph (`TauCeti.IsIsonormal.integral_mul_inner_cylinderGrad`),
hence on its closed span (`ContinuousLinearMap.eqOn_closure_span`). For `(0, G)` in the graph
this gives `E[∂ᵢ f (W k) ⟪G, kᵢ⟫] = 0` for every smooth cylinder profile `f`, so the continuous
linear functional `(F, DF) ↦ ⟪G, DF⟫` of `L²(Ω) × L²(Ω; H)` vanishes on the smooth graph, hence on
the whole graph, and at `(0, G)` it gives `‖G‖² = 0`. No density theorem in `L²(Ω)` is needed,
and neither completeness of `H` nor finiteness of `P` is used.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, Proposition
  1.2.1, p. 26, and pp. 25-27.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, Proposition 2.3.4, p. 29, and Remark 2.3.6, p. 30.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The smooth graph: the pairs `(F, DF)` in `L²(Ω) × L²(Ω; H)` of a smooth cylinder functional
`F = f (W h₁, …, W hₙ)`, `f` of temperate growth, and its gradient `DF`. -/
def smoothGraph (W : H → Ω → ℝ) (P : Measure Ω) : Set (Lp ℝ 2 P × Lp H 2 P) :=
  {x | ∃ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ), f.HasTemperateGrowth ∧
    x.1 = toL2 P (fun ω ↦ f (wVec W k ω)) ∧ x.2 = toL2 P (cylinderGrad W k f)}

theorem smoothGraph_def (W : H → Ω → ℝ) (P : Measure Ω) :
    smoothGraph W P = {x | ∃ (n : ℕ) (k : Fin n → H) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      f.HasTemperateGrowth ∧ x.1 = toL2 P (fun ω ↦ f (wVec W k ω)) ∧
        x.2 = toL2 P (cylinderGrad W k f)} :=
  (rfl)

/-- The graph of the closed Malliavin derivative: the closure of the span of the smooth graph. -/
def malliavinGraph (W : H → Ω → ℝ) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P × Lp H 2 P) :=
  (Submodule.span ℝ (smoothGraph W P)).topologicalClosure

theorem malliavinGraph_def (W : H → Ω → ℝ) (P : Measure Ω) :
    malliavinGraph W P = (Submodule.span ℝ (smoothGraph W P)).topologicalClosure :=
  (rfl)

/-- The Sobolev space `𝔻^{1,2}`: the first projection of the graph of the Malliavin
derivative. -/
def sobolev12 (W : H → Ω → ℝ) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) :=
  (malliavinGraph W P).map (LinearMap.fst ℝ _ _)

theorem sobolev12_def (W : H → Ω → ℝ) (P : Measure Ω) :
    sobolev12 W P = (malliavinGraph W P).map (LinearMap.fst ℝ _ _) :=
  (rfl)

/-- `F` lies in `𝔻^{1,2}` exactly when some `(F, G)` lies in the graph. -/
theorem mem_sobolev12_iff_exists {W : H → Ω → ℝ} {F : Lp ℝ 2 P} :
    F ∈ sobolev12 W P ↔ ∃ G, (F, G) ∈ malliavinGraph W P := by
  simp [sobolev12_def]

open Classical in
/-- The Malliavin derivative `DF ∈ L²(Ω; H)` of `F ∈ 𝔻^{1,2}`, a second component of `F` in the
graph, and `0` outside `𝔻^{1,2}`. -/
def malliavinDeriv (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) : Lp H 2 P :=
  if h : ∃ G, (F, G) ∈ malliavinGraph W P then h.choose else 0

open Classical in
theorem malliavinDeriv_def (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) :
    malliavinDeriv W P F = if h : ∃ G, (F, G) ∈ malliavinGraph W P then h.choose else 0 :=
  (rfl)

/-- The pair `(F, DF)` of a smooth cylinder functional lies in the graph. -/
theorem mem_malliavinGraph_of_hasTemperateGrowth (W : H → Ω → ℝ) (P : Measure Ω) {n : ℕ}
    (k : Fin n → H) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f.HasTemperateGrowth) :
    (toL2 P (fun ω ↦ f (wVec W k ω)), toL2 P (cylinderGrad W k f)) ∈ malliavinGraph W P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, k, f, hf, rfl, rfl⟩)

/-- For `F ∈ 𝔻^{1,2}`, the pair `(F, malliavinDeriv W P F)` lies in the graph. -/
theorem mem_malliavinGraph_malliavinDeriv {W : H → Ω → ℝ} {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) : (F, malliavinDeriv W P F) ∈ malliavinGraph W P := by
  have hex := mem_sobolev12_iff_exists.1 hF
  rw [malliavinDeriv_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Outside `𝔻^{1,2}` the value of `malliavinDeriv` is `0`. -/
theorem malliavinDeriv_of_notMem {W : H → Ω → ℝ} {F : Lp ℝ 2 P} (hF : F ∉ sobolev12 W P) :
    malliavinDeriv W P F = 0 := by
  rw [malliavinDeriv_def, dite_eq_right (mt mem_sobolev12_iff_exists.2 hF)]

namespace IsIsonormal

variable {W : H → Ω → ℝ}

/-- **Product integration by parts on the graph.** For `(F, DF)` in the graph of the Malliavin
derivative and a smooth cylinder functional `G = g (W l₁, …, W lₘ)`,
`E[G ⟪DF, h⟫] = E[F (G W h - ⟪DG, h⟫)]`. -/
theorem integral_mul_inner_eq_of_mem_malliavinGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hW : IsIsonormal W P) (l : ι → H) {g : EuclideanSpace ℝ ι → ℝ} (hg : g.HasTemperateGrowth)
    (h : H) {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) :
    ∫ ω, g (wVec W l ω) * ⟪x.2 ω, h⟫ ∂P =
      ∫ ω, x.1 ω * (g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) ∂P := by
  let A : Ω → H := fun ω ↦ g (wVec W l ω) • h
  let B : Ω → ℝ := fun ω ↦ g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫
  have hA : MemLp A 2 P :=
    hW.memLp_comp_wVec_of_hasTemperateGrowth l (f := fun y ↦ g y • h)
      (hg.smul (Function.HasTemperateGrowth.const h)) ENNReal.ofNat_ne_top
  have hB : MemLp B 2 P :=
    (hW.memLp_comp_wVec_mul l hg h ENNReal.ofNat_ne_top).sub
      (hW.memLp_inner_cylinderGrad l hg h ENNReal.ofNat_ne_top)
  have hAi (ω : Ω) (v : H) : ⟪A ω, v⟫ = g (wVec W l ω) * ⟪v, h⟫ := by
    rw [real_inner_smul_left, real_inner_comm]
  have hBi (ω : Ω) (r : ℝ) :
      ⟪B ω, r⟫ = r * (g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) := by
    rw [RCLike.inner_apply, conj_trivial]
  -- The two sides are the inner products of the components of `x` with the classes of `A`, `B`.
  let Λ : (Lp ℝ 2 P × Lp H 2 P) →L[ℝ] ℝ :=
    (innerSL ℝ (toL2 P A)).comp (ContinuousLinearMap.snd ℝ _ _) -
      (innerSL ℝ (toL2 P B)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hΛ (y : Lp ℝ 2 P × Lp H 2 P) : Λ y = ⟪toL2 P A, y.2⟫ - ⟪toL2 P B, y.1⟫ := by
    simp [Λ]
  have h0 : Set.EqOn Λ (0 : (Lp ℝ 2 P × Lp H 2 P) →L[ℝ] ℝ) (smoothGraph W P) := by
    rintro y ⟨n, k, f, hf, h₁, h₂⟩
    have hF := hW.memLp_comp_wVec_of_hasTemperateGrowth k hf (p := 2) ENNReal.ofNat_ne_top
    have hD := hW.memLp_cylinderGrad k hf (p := 2) ENNReal.ofNat_ne_top
    rw [hΛ, h₁, h₂, hA.inner_toL2 hD, hB.inner_toL2 hF, _root_.zero_apply,
      sub_eq_zero]
    simp only [hAi, hBi]
    rw [hW.integral_mul_inner_cylinderGrad k l hf hg h]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [malliavinGraph_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  have hx0 := ContinuousLinearMap.eqOn_closure_span h0 hx
  rw [hΛ, _root_.zero_apply, sub_eq_zero, hA.inner_toL2_left,
    hB.inner_toL2_left] at hx0
  simpa only [hAi, hBi] using hx0

/-- **Closability** (Nualart, Proposition 1.2.1, p. 26): if `(0, G)` lies in the graph of the
Malliavin derivative, then `G = 0`. -/
theorem malliavinGraph_closable (hW : IsIsonormal W P) {G : Lp H 2 P}
    (hG : (0, G) ∈ malliavinGraph W P) : G = 0 := by
  -- `G` is orthogonal to the gradient of every smooth cylinder functional.
  have h0 : Set.EqOn ((innerSL ℝ G).comp (ContinuousLinearMap.snd ℝ (Lp ℝ 2 P) _))
      (0 : (Lp ℝ 2 P × Lp H 2 P) →L[ℝ] ℝ) (smoothGraph W P) := by
    rintro x ⟨n, k, f, hf, -, h₂⟩
    have hD := hW.memLp_cylinderGrad k hf (p := 2) ENNReal.ofNat_ne_top
    have hGk (i : Fin n) : MemLp (fun ω ↦ ⟪G ω, k i⟫) 2 P := (Lp.memLp G).inner_const (k i)
    have hf' (i : Fin n) := hW.memLp_comp_wVec_of_hasTemperateGrowth k
      (hf.fderiv_apply (EuclideanSpace.single i 1)) (p := 2) ENNReal.ofNat_ne_top
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply, h₂,
      real_inner_comm, hD.inner_toL2_left, _root_.zero_apply]
    have hi (i : Fin n) : Integrable (fun ω ↦
        fderiv ℝ f (wVec W k ω) (EuclideanSpace.single i 1) * ⟪G ω, k i⟫) P :=
      (hf' i).integrable_mul (hGk i)
    simp only [inner_cylinderGrad]
    simp only [real_inner_comm (G _)]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hW.integral_mul_inner_eq_of_mem_malliavinGraph k
      (hf.fderiv_apply (EuclideanSpace.single i 1)) (k i) hG]
    refine integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 P).mono fun ω hω ↦ ?_)
    simp only [hω, Pi.zero_apply, zero_mul]
  rw [malliavinGraph_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hG
  simpa using ContinuousLinearMap.eqOn_closure_span h0 hG

/-- The graph of the Malliavin derivative is the graph of `malliavinDeriv`: if `(F, G)` lies in
it, then `malliavinDeriv W P F = G`. -/
theorem malliavinDeriv_eq_of_mem_malliavinGraph (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    {G : Lp H 2 P} (h : (F, G) ∈ malliavinGraph W P) : malliavinDeriv W P F = G := by
  have hF : F ∈ sobolev12 W P := mem_sobolev12_iff_exists.2 ⟨G, h⟩
  have hD := mem_malliavinGraph_malliavinDeriv hF
  rw [sobolev12_def] at hF
  refine (Submodule.existsUnique_from_graph ?_ hF).unique hD h
  rintro ⟨F', G'⟩ hx rfl
  exact hW.malliavinGraph_closable hx

/-- Membership in the graph of the Malliavin derivative: `(F, G)` lies in it exactly when
`F ∈ 𝔻^{1,2}` and `malliavinDeriv W P F = G`. -/
theorem mem_malliavinGraph_iff (hW : IsIsonormal W P) {F : Lp ℝ 2 P} {G : Lp H 2 P} :
    (F, G) ∈ malliavinGraph W P ↔ F ∈ sobolev12 W P ∧ malliavinDeriv W P F = G :=
  ⟨fun h ↦ ⟨mem_sobolev12_iff_exists.2 ⟨G, h⟩, hW.malliavinDeriv_eq_of_mem_malliavinGraph h⟩,
    fun ⟨hF, hG⟩ ↦ hG ▸ mem_malliavinGraph_malliavinDeriv hF⟩

/-- The Malliavin derivative of `0` is `0`. -/
theorem malliavinDeriv_zero (hW : IsIsonormal W P) : malliavinDeriv W P 0 = 0 :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph (malliavinGraph W P).zero_mem

/-- The Malliavin derivative is additive on `𝔻^{1,2}`. -/
theorem malliavinDeriv_add (hW : IsIsonormal W P) {F F' : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P)
    (hF' : F' ∈ sobolev12 W P) :
    malliavinDeriv W P (F + F') = malliavinDeriv W P F + malliavinDeriv W P F' :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph <| (malliavinGraph W P).add_mem
    (mem_malliavinGraph_malliavinDeriv hF) (mem_malliavinGraph_malliavinDeriv hF')

/-- The Malliavin derivative preserves differences on `𝔻^{1,2}`. -/
theorem malliavinDeriv_sub (hW : IsIsonormal W P) {F F' : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P)
    (hF' : F' ∈ sobolev12 W P) :
    malliavinDeriv W P (F - F') = malliavinDeriv W P F - malliavinDeriv W P F' :=
  hW.malliavinDeriv_eq_of_mem_malliavinGraph <| (malliavinGraph W P).sub_mem
    (mem_malliavinGraph_malliavinDeriv hF) (mem_malliavinGraph_malliavinDeriv hF')

/-- The Malliavin derivative commutes with real scalar multiplication, also outside `𝔻^{1,2}`,
where both sides are `0`. -/
theorem malliavinDeriv_smul (hW : IsIsonormal W P) (c : ℝ) (F : Lp ℝ 2 P) :
    malliavinDeriv W P (c • F) = c • malliavinDeriv W P F := by
  by_cases hF : F ∈ sobolev12 W P
  · exact hW.malliavinDeriv_eq_of_mem_malliavinGraph
      ((malliavinGraph W P).smul_mem c (mem_malliavinGraph_malliavinDeriv hF))
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul, hW.malliavinDeriv_zero]
  · rw [malliavinDeriv_of_notMem hF, smul_zero,
      malliavinDeriv_of_notMem (mt ((sobolev12 W P).smul_mem_iff hc).1 hF)]

/-- **The derivative of a smooth cylinder functional** (Nualart, p. 25): `f (W k₁, …, W kₙ)` lies
in `𝔻^{1,2}` and its Malliavin derivative is the gradient `∑ᵢ ∂ᵢ f (W k) kᵢ`, whatever
representation of the functional is chosen. -/
theorem malliavinDeriv_cylinder (hW : IsIsonormal W P) {n : ℕ} (k : Fin n → H)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f.HasTemperateGrowth) :
    toL2 P (fun ω ↦ f (wVec W k ω)) ∈ sobolev12 W P ∧
      malliavinDeriv W P (toL2 P fun ω ↦ f (wVec W k ω)) = toL2 P (cylinderGrad W k f) :=
  ⟨mem_sobolev12_iff_exists.2 ⟨_, mem_malliavinGraph_of_hasTemperateGrowth W P k hf⟩,
    hW.malliavinDeriv_eq_of_mem_malliavinGraph (mem_malliavinGraph_of_hasTemperateGrowth W P k hf)⟩

end IsIsonormal

/-- **Integration by parts on `𝔻^{1,2}`** (Nualart, Lemma 1.2.1, p. 25, extended by closure):
`E⟪DF, h⟫ = E[F W h]` for `F ∈ 𝔻^{1,2}`. -/
theorem IsIsonormal.integral_inner_malliavinDeriv {W : H → Ω → ℝ} (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    ∫ ω, ⟪malliavinDeriv W P F ω, h⟫ ∂P = ∫ ω, F ω * W h ω ∂P := by
  have := hW.integral_mul_inner_eq_of_mem_malliavinGraph (ι := Fin 0) Fin.elim0
    (Function.HasTemperateGrowth.const (1 : ℝ)) h (mem_malliavinGraph_malliavinDeriv hF)
  simpa [cylinderGrad_def] using this

end TauCeti
