/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Cylinder
public import TauCeti.MeasureTheory.Function.L2Space.ToL2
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
* `TauCeti.IsIsonormal.malliavinDeriv_eq_of_mem_malliavinGraph`: the graph is the graph of
  `malliavinDeriv`.
* `TauCeti.IsIsonormal.malliavinDeriv_cylinder`: a smooth cylinder functional lies in `𝔻^{1,2}`
  and its derivative is the gradient formula, whatever representation is chosen.
* `TauCeti.IsIsonormal.integral_inner_malliavinDeriv`: integration by parts
  `E⟪DF, h⟫ = E[F W h]` on `𝔻^{1,2}`.

## Implementation notes

For a fixed smooth cylinder functional `G` and `h ∈ H`, both sides of the product integration
by parts are continuous linear functionals of `(F, DF)`, namely inner products with fixed elements
of `L²`; they agree on the smooth graph (`TauCeti.IsIsonormal.integral_mul_inner_cylinderGrad`),
hence on its closed span (`TauCeti.map_eq_zero_of_mem_malliavinGraph`). For `(0, G)` in the graph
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

/-- A continuous linear functional vanishing on the smooth graph vanishes on its closed span. -/
theorem map_eq_zero_of_mem_malliavinGraph {W : H → Ω → ℝ}
    (Λ : (Lp ℝ 2 P × Lp H 2 P) →L[ℝ] ℝ) (hΛ : ∀ x ∈ smoothGraph W P, Λ x = 0)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) : Λ x = 0 := by
  have hle : malliavinGraph W P ≤ LinearMap.ker (Λ : (Lp ℝ 2 P × Lp H 2 P) →ₗ[ℝ] ℝ) :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hΛ) Λ.isClosed_ker
  exact hle hx

namespace IsIsonormal

variable {W : H → Ω → ℝ}

/-- `G W h` is square integrable for a smooth cylinder functional `G`. -/
theorem memLp_comp_wVec_mul {ι : Type*} [Fintype ι] (hW : IsIsonormal W P) (l : ι → H)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : g.HasTemperateGrowth) (h : H) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω ↦ g (wVec W l ω) * W h ω) p P := by
  classical
  let s : Option ι → H := fun o ↦ o.elim h l
  let e : EuclideanSpace ℝ (Option ι) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (some i)).comp
        (EuclideanSpace.equiv (Option ι) ℝ).toContinuousLinearMap)
  let π : EuclideanSpace ℝ (Option ι) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj none).comp (EuclideanSpace.equiv (Option ι) ℝ).toContinuousLinearMap
  have hq : (fun x ↦ g (e x) * π x).HasTemperateGrowth :=
    (hg.comp e.hasTemperateGrowth).mul π.hasTemperateGrowth
  have he (ω : Ω) : e (wVec W s ω) = wVec W l ω := by
    ext i; simp [e, s, wVec_apply]
  have hπ (ω : Ω) : π (wVec W s ω) = W h ω := by
    simp [π, s, wVec_apply]
  simpa only [he, hπ] using hW.memLp_comp_wVec_of_hasTemperateGrowth s hq hp

/-- The gradient of a smooth cylinder functional has moments of every finite order. -/
theorem memLp_cylinderGrad {ι : Type*} [Fintype ι] [DecidableEq ι] (hW : IsIsonormal W P)
    (k : ι → H) {f : EuclideanSpace ℝ ι → ℝ} (hf : f.HasTemperateGrowth) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (cylinderGrad W k f) p P := by
  rw [show cylinderGrad W k f = fun ω ↦
    ∑ i, fderiv ℝ f (wVec W k ω) (EuclideanSpace.single i 1) • k i from
    funext (cylinderGrad_def W k f)]
  exact memLp_finsetSum _ fun i _ ↦ hW.memLp_comp_wVec_of_hasTemperateGrowth k
    (f := fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) • k i)
    ((hf.fderiv_apply _).smul (Function.HasTemperateGrowth.const (k i))) hp

/-- **Product integration by parts on the graph.** For `(F, DF)` in the graph of the Malliavin
derivative and a smooth cylinder functional `G = g (W l₁, …, W lₘ)`,
`E[G ⟪DF, h⟫] = E[F (G W h - ⟪DG, h⟫)]`. -/
theorem integral_mul_inner_eq_of_mem_malliavinGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hW : IsIsonormal W P) (l : ι → H) {g : EuclideanSpace ℝ ι → ℝ} (hg : g.HasTemperateGrowth)
    (h : H) {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) :
    ∫ ω, g (wVec W l ω) * ⟪x.2 ω, h⟫ ∂P =
      ∫ ω, x.1 ω * (g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) ∂P := by
  have hA : MemLp (fun ω ↦ g (wVec W l ω) • h) 2 P :=
    hW.memLp_comp_wVec_of_hasTemperateGrowth l (f := fun y ↦ g y • h)
      (hg.smul (Function.HasTemperateGrowth.const h)) ENNReal.ofNat_ne_top
  have hB : MemLp (fun ω ↦ g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) 2 P :=
    (hW.memLp_comp_wVec_mul l hg h ENNReal.ofNat_ne_top).sub
      (hW.memLp_inner_cylinderGrad l hg h ENNReal.ofNat_ne_top)
  -- The two sides are the inner products of `x` with fixed elements of `L²`.
  have hA' (y : Lp H 2 P) : ⟪toL2 P (fun ω ↦ g (wVec W l ω) • h), y⟫ =
      ∫ ω, g (wVec W l ω) * ⟪y ω, h⟫ ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae (hA.coeFn_toL2.mono fun ω hω ↦ ?_)
    simp only [hω, real_inner_smul_left, real_inner_comm]
  have hB' (y : Lp ℝ 2 P) : ⟪toL2 P (fun ω ↦ g (wVec W l ω) * W h ω -
      ⟪cylinderGrad W l g ω, h⟫), y⟫ =
      ∫ ω, y ω * (g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae (hB.coeFn_toL2.mono fun ω hω ↦ ?_)
    simp only [hω, RCLike.inner_apply, conj_trivial]
  let Λ : (Lp ℝ 2 P × Lp H 2 P) →L[ℝ] ℝ :=
    (innerSL ℝ (toL2 P (fun ω ↦ g (wVec W l ω) • h))).comp (ContinuousLinearMap.snd ℝ _ _) -
      (innerSL ℝ (toL2 P (fun ω ↦ g (wVec W l ω) * W h ω -
        ⟪cylinderGrad W l g ω, h⟫))).comp (ContinuousLinearMap.fst ℝ _ _)
  have hΛ (y : Lp ℝ 2 P × Lp H 2 P) : Λ y = ∫ ω, g (wVec W l ω) * ⟪y.2 ω, h⟫ ∂P -
      ∫ ω, y.1 ω * (g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) ∂P := by
    simp [Λ, hA', hB']
  refine sub_eq_zero.1 ((hΛ x).symm.trans (map_eq_zero_of_mem_malliavinGraph Λ ?_ hx))
  rintro y ⟨n, k, f, hf, h₁, h₂⟩
  rw [hΛ, h₁, h₂]
  have hF := hW.memLp_comp_wVec_of_hasTemperateGrowth k hf (p := 2) ENNReal.ofNat_ne_top
  have hD := hW.memLp_cylinderGrad k hf (p := 2) ENNReal.ofNat_ne_top
  rw [sub_eq_zero]
  calc ∫ ω, g (wVec W l ω) * ⟪toL2 P (cylinderGrad W k f) ω, h⟫ ∂P
      = ∫ ω, g (wVec W l ω) * ⟪cylinderGrad W k f ω, h⟫ ∂P :=
        integral_congr_ae (hD.coeFn_toL2.mono fun ω hω ↦ by simp only [hω])
    _ = ∫ ω, -(f (wVec W k ω) * ⟪cylinderGrad W l g ω, h⟫) +
          f (wVec W k ω) * g (wVec W l ω) * W h ω ∂P :=
        hW.integral_mul_inner_cylinderGrad k l hf hg h
    _ = ∫ ω, toL2 P (fun ω ↦ f (wVec W k ω)) ω *
          (g (wVec W l ω) * W h ω - ⟪cylinderGrad W l g ω, h⟫) ∂P :=
        integral_congr_ae (hF.coeFn_toL2.mono fun ω hω ↦ by simp only [hω]; ring)

/-- **Closability** (Nualart, Proposition 1.2.1, p. 26): if `(0, G)` lies in the graph of the
Malliavin derivative, then `G = 0`. -/
theorem malliavinGraph_closable (hW : IsIsonormal W P) {G : Lp H 2 P}
    (hG : (0, G) ∈ malliavinGraph W P) : G = 0 := by
  -- `G` is orthogonal to the gradient of every smooth cylinder functional.
  have h0 : ∀ x ∈ smoothGraph W P, (innerSL ℝ G).comp (ContinuousLinearMap.snd ℝ _ _) x = 0 := by
    rintro x ⟨n, k, f, hf, -, h₂⟩
    have hD := hW.memLp_cylinderGrad k hf (p := 2) ENNReal.ofNat_ne_top
    have hGk (i : Fin n) : MemLp (fun ω ↦ ⟪G ω, k i⟫) 2 P := (Lp.memLp G).inner_const (k i)
    have hf' (i : Fin n) := hW.memLp_comp_wVec_of_hasTemperateGrowth k
      (hf.fderiv_apply (EuclideanSpace.single i 1)) (p := 2) ENNReal.ofNat_ne_top
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      h₂, L2.inner_def]
    calc ∫ ω, ⟪G ω, toL2 P (cylinderGrad W k f) ω⟫ ∂P
        = ∫ ω, ∑ i, fderiv ℝ f (wVec W k ω) (EuclideanSpace.single i 1) * ⟪G ω, k i⟫ ∂P :=
          integral_congr_ae (hD.coeFn_toL2.mono fun ω hω ↦ by
            simp only [hω, cylinderGrad_def, inner_sum, real_inner_smul_right])
      _ = ∑ i, ∫ ω, fderiv ℝ f (wVec W k ω) (EuclideanSpace.single i 1) * ⟪G ω, k i⟫ ∂P :=
          integral_finsetSum _ fun i _ ↦ (hf' i).integrable_mul (hGk i)
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have := hW.integral_mul_inner_eq_of_mem_malliavinGraph k
            (hf.fderiv_apply (EuclideanSpace.single i 1)) (k i) hG
          refine this.trans (integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 P).mono fun ω hω ↦ ?_))
          simp only [hω, Pi.zero_apply, zero_mul]
  have := map_eq_zero_of_mem_malliavinGraph _ h0 hG
  simpa using this

/-- The graph of the Malliavin derivative is the graph of `malliavinDeriv`: if `(F, G)` lies in
it, then `malliavinDeriv W P F = G`. -/
theorem malliavinDeriv_eq_of_mem_malliavinGraph (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    {G : Lp H 2 P} (h : (F, G) ∈ malliavinGraph W P) : malliavinDeriv W P F = G := by
  have hex : ∃ G, (F, G) ∈ malliavinGraph W P := ⟨G, h⟩
  rw [malliavinDeriv_def, dite_eq_left_of_eq_true (eq_true hex)]
  have := (malliavinGraph W P).sub_mem hex.choose_spec h
  rw [Prod.mk_sub_mk, sub_self] at this
  exact sub_eq_zero.1 (hW.malliavinGraph_closable this)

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

/-- For `F ∈ 𝔻^{1,2}`, the pair `(F, malliavinDeriv W P F)` lies in the graph. -/
theorem mem_malliavinGraph_malliavinDeriv {W : H → Ω → ℝ} {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) : (F, malliavinDeriv W P F) ∈ malliavinGraph W P := by
  have hex := mem_sobolev12_iff_exists.1 hF
  rw [malliavinDeriv_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- **Integration by parts on `𝔻^{1,2}`** (Nualart, Lemma 1.2.1, p. 25, extended by closure):
`E⟪DF, h⟫ = E[F W h]` for `F ∈ 𝔻^{1,2}`. -/
theorem IsIsonormal.integral_inner_malliavinDeriv {W : H → Ω → ℝ} (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    ∫ ω, ⟪malliavinDeriv W P F ω, h⟫ ∂P = ∫ ω, F ω * W h ω ∂P := by
  have := hW.integral_mul_inner_eq_of_mem_malliavinGraph (ι := Fin 0) Fin.elim0
    (Function.HasTemperateGrowth.const (1 : ℝ)) h (mem_malliavinGraph_malliavinDeriv hF)
  simpa [cylinderGrad_def] using this

end TauCeti
