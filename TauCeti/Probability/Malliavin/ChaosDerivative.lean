/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos
public import TauCeti.Probability.Malliavin.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Malliavin.Decomposition

/-!
# The chaos description of `𝔻^{1,2}` and the Gaussian Poincaré inequality

For an isonormal process `W` on a complete real inner product space `H`, the Malliavin
derivative acts on the Wiener chaos of order `n` as `√n` times an isometry: it maps the Wick power
`:W(h)ⁿ:` to `n :W(h)ⁿ⁻¹: h`, and `⟪DF, DX⟫ = n ⟪F, X⟫` for `F ∈ 𝔻^{1,2}` and `X` in the chaos of
order `n`. Summing over the chaos expansion `F = ∑ₙ Jₙ F` gives the description of `𝔻^{1,2}` in
chaos coordinates: `F ∈ 𝔻^{1,2}` exactly when `F` is a functional of `W` with
`∑ₙ n ‖Jₙ F‖² < ∞`, and then `E‖DF‖² = ∑ₙ n ‖Jₙ F‖²`. Comparing with
`Var F = ∑_{n ≥ 1} ‖Jₙ F‖²` gives the Gaussian Poincaré inequality `Var F ≤ E‖DF‖²`.

The identity `⟪DF, D:W(h)ⁿ:⟫ = n ⟪F, :W(h)ⁿ:⟫` is integration by parts against the cylinder
functional `:W(h)ⁿ⁻¹:` together with the Hermite recursion. It passes to the closed chaos because
on the pairs `(X, DX)` with `X` in the chaos of order `n` the first projection is bounded below,
`‖DX‖² = n ‖X‖²`, so that its range is closed.

## Main results

* `TauCeti.IsIsonormal.mk_toL2_wickPower_mem_malliavinGraph`: `(:W(h)ⁿ:, n :W(h)ⁿ⁻¹: h)` lies in
  the graph of the Malliavin derivative.
* `TauCeti.IsIsonormal.integral_wickPower_mul_inner_malliavinDeriv` and
  `TauCeti.IsIsonormal.inner_malliavinDeriv_toL2_wickPower`: `E[:W(h)ᵐ: ⟪DF, h⟫] = E[F :W(h)ᵐ⁺¹:]`
  for `F ∈ 𝔻^{1,2}`, and its `L²` form.
* `TauCeti.IsIsonormal.wienerChaos_le_sobolev12`: every chaos lies in `𝔻^{1,2}`.
* `TauCeti.IsIsonormal.inner_malliavinDeriv_of_mem_wienerChaos` and
  `TauCeti.IsIsonormal.norm_malliavinDeriv_sq_of_mem_wienerChaos`: `⟪DF, DX⟫ = n ⟪F, X⟫` and
  `E‖DX‖² = n E[X²]` for `X` in the chaos of order `n`.
* `TauCeti.IsIsonormal.mem_sobolev12_iff`: the chaos description of `𝔻^{1,2}` and
  `E‖DF‖² = ∑ₙ n ‖Jₙ F‖²`.
* `TauCeti.IsIsonormal.variance_le`: the Gaussian Poincaré inequality `Var F ≤ E‖DF‖²`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer (2006),
  Proposition 1.2.2.
* V. I. Bogachev, *Gaussian Measures*, American Mathematical Society (1998), Theorem 5.5.1.
* I. Nourdin, G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press (2012), Proposition 1.3.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Polynomial
open scoped RealInnerProductSpace

namespace TauCeti

/-- A polynomial of a continuous linear form has temperate growth. -/
private theorem hasTemperateGrowth_eval_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : ℝ[X]) (L : E →L[ℝ] ℝ) : (fun x ↦ p.eval (L x)).HasTemperateGrowth := by
  simp_rw [eval_eq_sum_range]
  exact .sum fun i _ ↦ (Function.HasTemperateGrowth.const _).mul (L.hasTemperateGrowth.pow i)

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- The gradient of the cylinder functional `p (W h)` is `p' (W h) h`. -/
private theorem cylinderGrad_eval (W : H → Ω → ℝ) (p : ℝ[X]) (h : H) (ω : Ω) :
    cylinderGrad W ![h] (fun v ↦ p.eval (EuclideanSpace.proj (0 : Fin 1) v)) ω =
      p.derivative.eval (W h ω) • h := by
  set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd (v : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (fun v ↦ p.eval (π v)) v = p.derivative.eval (π v) • π :=
    ((p.hasDerivAt (π v)).comp_hasFDerivAt v π.hasFDerivAt).fderiv
  rw [cylinderGrad_def, Fin.sum_univ_one, hfd]
  simp [π, wVec_apply]

namespace IsIsonormal

/-- **The derivative of a Wick power.** For an isonormal process, `(:W(h)ⁿ:, n :W(h)ⁿ⁻¹: h)` lies
in the graph of the Malliavin derivative. -/
theorem mk_toL2_wickPower_mem_malliavinGraph (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    (toL2 P (wickPower W n h), toL2 P fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) ∈
      malliavinGraph W P := by
  have := hW.isProbabilityMeasure
  set p := hermiteHeat n (‖h‖ ^ 2)
  have hf := hasTemperateGrowth_eval_comp p (EuclideanSpace.proj (0 : Fin 1))
  have hF : toL2 P (wickPower W n h) =ᵐ[P]
      fun ω ↦ p.eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) :=
    (hW.memLp_wickPower n h (p := 2) (by simp)).coeFn_toL2.trans
      ((hW.wickPower_ae_eq_eval_hermiteHeat n h).mono fun ω hω ↦ by simp [hω, wVec_apply, p])
  have hD : MemLp (fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) 2 P :=
    ((hW.memLp_wickPower (n - 1) h (p := 2) (by simp)).const_mul _).smul (memLp_top_const h)
  have heq : toL2 P (fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) =
      (hW.memLp_cylinderGrad ![h] hf (p := 2) ENNReal.ofNat_ne_top).toLp _ := by
    rw [hD.toL2_eq_toLp, MemLp.toLp_eq_toLp_iff]
    filter_upwards [hW.wickPower_ae_eq_eval_hermiteHeat (n - 1) h] with ω hω
    rw [cylinderGrad_eval, hω, derivative_hermiteHeat]
    simp
  rw [heq]
  exact smoothGraph_subset_malliavinGraph (hW.mk_mem_smoothGraph ![h] hf hF)

/-- **Integration by parts against a Wick power.** For `F ∈ 𝔻^{1,2}`,
`E[:W(h)ᵐ: ⟪DF, h⟫] = E[F :W(h)ᵐ⁺¹:]`. -/
theorem integral_wickPower_mul_inner_malliavinDeriv (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (m : ℕ) (h : H) :
    ∫ ω, wickPower W m h ω * ⟪malliavinDeriv W P F ω, h⟫ ∂P =
      ∫ ω, F ω * wickPower W (m + 1) h ω ∂P := by
  set q := hermiteHeat m (‖h‖ ^ 2)
  have hq := hasTemperateGrowth_eval_comp q (EuclideanSpace.proj (0 : Fin 1))
  calc ∫ ω, wickPower W m h ω * ⟪malliavinDeriv W P F ω, h⟫ ∂P
      = ∫ ω, q.eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) *
          ⟪malliavinDeriv W P F ω, h⟫ ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hW.wickPower_ae_eq_eval_hermiteHeat m h] with ω hω
        simp [hω, wVec_apply, q]
    _ = ∫ ω, -(F ω * ⟪cylinderGrad W ![h] (fun v ↦ q.eval (EuclideanSpace.proj 0 v)) ω, h⟫) +
          F ω * q.eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) * W h ω ∂P :=
        hW.integral_mul_inner_malliavinDeriv ![h] hq h hF
    _ = ∫ ω, F ω * wickPower W (m + 1) h ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hW.wickPower_ae_eq_eval_hermiteHeat (m + 1) h] with ω hω
        rw [hω, cylinderGrad_eval, hermiteHeat_succ, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        simp [wVec_apply, q]
        ring

/-- **The derivative of a Wick power against `D F`.** For `F ∈ 𝔻^{1,2}`,
`⟪DF, n :W(h)ⁿ⁻¹: h⟫ = n ⟪F, :W(h)ⁿ:⟫` in `L²`. -/
theorem inner_malliavinDeriv_toL2_wickPower (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (n : ℕ) (h : H) :
    ⟪malliavinDeriv W P F, toL2 P fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h⟫ =
      n * ⟪F, toL2 P (wickPower W n h)⟫ := by
  have := hW.isProbabilityMeasure
  have hD : MemLp (fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) 2 P :=
    ((hW.memLp_wickPower (n - 1) h (p := 2) (by simp)).const_mul _).smul (memLp_top_const h)
  have h₁ : ∫ ω, ⟪malliavinDeriv W P F ω,
      toL2 P (fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) ω⟫ ∂P =
        n * ∫ ω, wickPower W (n - 1) h ω * ⟪malliavinDeriv W P F ω, h⟫ ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hD.coeFn_toL2.mono fun ω hω ↦ by
      simp only [hω, real_inner_smul_right, mul_assoc])
  have h₂ : ∫ ω, ⟪F ω, toL2 P (wickPower W n h) ω⟫ ∂P = ∫ ω, F ω * wickPower W n h ω ∂P :=
    integral_congr_ae ((hW.memLp_wickPower n h (p := 2) (by simp)).coeFn_toL2.mono fun ω hω ↦ by
      simp only [hω, Real.inner_apply, mul_comm])
  rw [L2.inner_def, L2.inner_def, h₁, h₂]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, hW.integral_wickPower_mul_inner_malliavinDeriv hF m h]

/-! ### The derivative on a Wiener chaos -/

/-- The functional `(X, Y) ↦ ⟪DF, Y⟫ - n ⟪F, X⟫` on `L²(P) × L²(P; H)`. -/
private noncomputable def chaosFunctional (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ)
    (F : Lp ℝ 2 P) : Lp ℝ 2 P × Lp H 2 P →L[ℝ] ℝ :=
  (innerSL ℝ (malliavinDeriv W P F)).comp (ContinuousLinearMap.snd ℝ _ _) -
    (n : ℝ) • (innerSL ℝ F).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The pairs `(X, Y)` in the graph of the Malliavin derivative with `X` in the chaos of order
`n` and `⟪DF, Y⟫ = n ⟪F, X⟫` for every `F ∈ 𝔻^{1,2}`. -/
private noncomputable def chaosGraph (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    Submodule ℝ (Lp ℝ 2 P × Lp H 2 P) :=
  malliavinGraph W P ⊓ (wienerChaos W P n).comap (LinearMap.fst ℝ _ _) ⊓
    ⨅ F : sobolev12 W P, LinearMap.ker (chaosFunctional W P n F : _ →ₗ[ℝ] ℝ)

private theorem mem_chaosGraph {n : ℕ} {x : Lp ℝ 2 P × Lp H 2 P} :
    x ∈ chaosGraph W P n ↔ x ∈ malliavinGraph W P ∧ x.1 ∈ wienerChaos W P n ∧
      ∀ F ∈ sobolev12 W P, ⟪malliavinDeriv W P F, x.2⟫ = n * ⟪F, x.1⟫ := by
  simp [chaosGraph, chaosFunctional, Submodule.mem_iInf, sub_eq_zero, and_assoc]

private theorem isClosed_chaosGraph (n : ℕ) :
    IsClosed (chaosGraph W P n : Set (Lp ℝ 2 P × Lp H 2 P)) := by
  rw [chaosGraph, Submodule.coe_inf, Submodule.coe_inf, Submodule.coe_iInf]
  exact (isClosed_malliavinGraph.inter ((isClosed_wienerChaos W P n).preimage continuous_fst)).inter
    (isClosed_iInter fun F ↦ (chaosFunctional W P n F).isClosed_ker)

section Complete

variable [CompleteSpace H]

/-- On the pairs of `chaosGraph`, `‖Y‖² = n ‖X‖²`. -/
private theorem norm_snd_sq_of_mem_chaosGraph (hW : IsIsonormal W P) {n : ℕ}
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ chaosGraph W P n) : ‖x.2‖ ^ 2 = n * ‖x.1‖ ^ 2 := by
  obtain ⟨hg, -, hF⟩ := mem_chaosGraph.1 hx
  obtain ⟨h₁, h₂⟩ := hW.mem_malliavinGraph_iff.1 hg
  have h := hF x.1 h₁
  rwa [h₂, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h

/-- The chaos of order `n` consists of first components of `chaosGraph`: the projection of
`chaosGraph` to its first component is bounded below, so its range is closed, and it contains
the Wick powers. -/
private theorem wienerChaos_le_map_chaosGraph (hW : IsIsonormal W P) (n : ℕ) :
    wienerChaos W P n ≤ (chaosGraph W P n).map (LinearMap.fst ℝ _ _) := by
  have := (isClosed_chaosGraph (W := W) (P := P) n).completeSpace_coe
  set f : chaosGraph W P n →L[ℝ] Lp ℝ 2 P :=
    (ContinuousLinearMap.fst ℝ _ _).comp (chaosGraph W P n).subtypeL
  have hf : AntilipschitzWith ((n : NNReal) + 1) f := f.antilipschitz_of_bound fun x ↦ by
    have h₂ := norm_snd_sq_of_mem_chaosGraph hW x.property
    have hle : ‖(x : Lp ℝ 2 P × Lp H 2 P).2‖ ≤ (n + 1) * ‖(x : Lp ℝ 2 P × Lp H 2 P).1‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [h₂, mul_pow]
      gcongr
      nlinarith
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, f,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.coe_fst']
    rw [← Submodule.norm_coe, Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) hle
  have hrange : ((chaosGraph W P n).map (LinearMap.fst ℝ _ _) : Set (Lp ℝ 2 P)) = Set.range f := by
    ext X
    simp [f]
  refine wienerChaos_le ?_ fun h ↦ ⟨_, mem_chaosGraph.2 ⟨hW.mk_toL2_wickPower_mem_malliavinGraph
    n h, toL2_wickPower_mem_wienerChaos W P n h,
      fun F hF ↦ hW.inner_malliavinDeriv_toL2_wickPower hF n h⟩, rfl⟩
  rw [hrange]
  exact hf.isClosed_range f.uniformContinuous

/-- **The chaoses lie in `𝔻^{1,2}`.** For an isonormal process on a complete `H`, every Wiener
chaos is contained in `𝔻^{1,2}`. -/
theorem wienerChaos_le_sobolev12 (hW : IsIsonormal W P) (n : ℕ) :
    wienerChaos W P n ≤ sobolev12 W P := fun X hX ↦ by
  obtain ⟨x, hx, rfl⟩ := hW.wienerChaos_le_map_chaosGraph n hX
  exact mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨x.2, (mem_chaosGraph.1 hx).1⟩

/-- **The derivative on a chaos.** For an isonormal process on a complete `H`, `X` in the Wiener
chaos of order `n` and `F ∈ 𝔻^{1,2}`, `⟪DF, DX⟫ = n ⟪F, X⟫`. -/
theorem inner_malliavinDeriv_of_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ} {X : Lp ℝ 2 P}
    (hX : X ∈ wienerChaos W P n) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) :
    ⟪malliavinDeriv W P F, malliavinDeriv W P X⟫ = n * ⟪F, X⟫ := by
  obtain ⟨x, hx, rfl⟩ := hW.wienerChaos_le_map_chaosGraph n hX
  obtain ⟨hg, -, hF'⟩ := mem_chaosGraph.1 hx
  rw [LinearMap.fst_apply, hW.malliavinDeriv_eq_of_mem_malliavinGraph hg]
  exact hF' F hF

/-- For an isonormal process on a complete `H` and `X` in the Wiener chaos of order `n`,
`E‖DX‖² = n E[X²]`. -/
theorem norm_malliavinDeriv_sq_of_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ}
    {X : Lp ℝ 2 P} (hX : X ∈ wienerChaos W P n) :
    ‖malliavinDeriv W P X‖ ^ 2 = n * ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hW.inner_malliavinDeriv_of_mem_wienerChaos hX (hW.wienerChaos_le_sobolev12 n hX)]

/-! ### The chaos description of `𝔻^{1,2}` -/

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- `⟪F, Jₙ F⟫ = ‖Jₙ F‖²`. -/
private theorem inner_chaosProj_self (n : ℕ) (F : Lp ℝ 2 P) :
    ⟪F, chaosProj W P n F⟫ = ‖chaosProj W P n F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [chaosProj_def, Submodule.inner_starProjection_left_eq_right, ← chaosProj_def,
    chaosProj_eq_self_iff.2 (chaosProj_apply_mem W P n F)]

/-- On a finite sum `X = ∑_{n ∈ s} Jₙ F` of chaos components, `E‖DX‖² = ∑_{n ∈ s} n ‖Jₙ F‖²`. -/
private theorem norm_malliavinDeriv_sum_chaosProj_sq (hW : IsIsonormal W P) (s : Finset ℕ)
    (F : Lp ℝ 2 P) :
    ‖malliavinDeriv W P (∑ n ∈ s, chaosProj W P n F)‖ ^ 2 =
      ∑ n ∈ s, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2 := by
  have hmem (n : ℕ) := chaosProj_apply_mem W P n F
  have hX : ∑ n ∈ s, chaosProj W P n F ∈ sobolev12 W P :=
    sum_mem fun n _ ↦ hW.wienerChaos_le_sobolev12 n (hmem n)
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [hW.malliavinDeriv_sum s fun n _ ↦ hW.wienerChaos_le_sobolev12 n (hmem n)]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hW.inner_malliavinDeriv_of_mem_wienerChaos (hmem m) hX, sum_inner,
    Finset.sum_eq_single m (fun n _ hnm ↦ (hW.isOrtho_wienerChaos hnm).inner_eq (hmem n) (hmem m))
      (fun h ↦ (h hm).elim), real_inner_self_eq_norm_sq]

/-- For `F ∈ 𝔻^{1,2}`, `⟪DF, D(∑_{n ∈ s} Jₙ F)⟫ = ∑_{n ∈ s} n ‖Jₙ F‖²`. -/
private theorem inner_malliavinDeriv_sum_chaosProj (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (s : Finset ℕ) :
    ⟪malliavinDeriv W P F, malliavinDeriv W P (∑ n ∈ s, chaosProj W P n F)⟫ =
      ∑ n ∈ s, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2 := by
  have hmem (n : ℕ) := chaosProj_apply_mem W P n F
  rw [hW.malliavinDeriv_sum s fun n _ ↦ hW.wienerChaos_le_sobolev12 n (hmem n), inner_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [hW.inner_malliavinDeriv_of_mem_wienerChaos (hmem n) hF, inner_chaosProj_self]

/-- For a functional `F` of `W` with `∑ₙ n ‖Jₙ F‖² < ∞`, the derivatives `D Jₙ F` are summable,
`(F, ∑ₙ D Jₙ F)` lies in the graph and `‖∑ₙ D Jₙ F‖² = ∑ₙ n ‖Jₙ F‖²`. -/
private theorem exists_mem_malliavinGraph_of_summable (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) (hs : Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProj W P n F‖ ^ 2) :
    ∃ G, (F, G) ∈ malliavinGraph W P ∧ ‖G‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2 := by
  have hmem (n : ℕ) := hW.wienerChaos_le_sobolev12 n (chaosProj_apply_mem W P n F)
  have hv (t : Finset ℕ) : ‖∑ n ∈ t, malliavinDeriv W P (chaosProj W P n F)‖ ^ 2 =
      ∑ n ∈ t, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2 := by
    rw [← hW.malliavinDeriv_sum t fun n _ ↦ hmem n, norm_malliavinDeriv_sum_chaosProj_sq hW]
  -- the derivatives satisfy the Cauchy criterion, by orthogonality
  obtain ⟨G, hG⟩ : Summable fun n ↦ malliavinDeriv W P (chaosProj W P n F) := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.1 hs (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht ↦ ?_⟩
    have h := hs' t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ by positivity), ← hv t] at h
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h
  refine ⟨G, isClosed_malliavinGraph.mem_of_tendsto
    ((hW.hasSum_chaosProj hF).prodMk hG).tendsto_sum_nat
    (.of_forall fun N ↦ sum_mem fun n _ ↦ mk_malliavinDeriv_mem_malliavinGraph (hmem n)), ?_⟩
  refine tendsto_nhds_unique (hG.tendsto_sum_nat.norm.pow 2) ?_
  simpa only [hv] using hs.hasSum.tendsto_sum_nat

/-- For an isonormal process on a complete `H` and `F ∈ 𝔻^{1,2}`, `∑ₙ n ‖Jₙ F‖²` converges:
its partial sums are `‖D(∑_{n ∈ s} Jₙ F)‖² ≤ E‖DF‖²`. -/
theorem summable_of_mem_sobolev12 (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) : Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProj W P n F‖ ^ 2 := by
  refine summable_of_sum_le (c := ‖malliavinDeriv W P F‖ ^ 2) (fun n ↦ by positivity) fun s ↦ ?_
  set X := ∑ n ∈ s, chaosProj W P n F
  have h₁ := norm_malliavinDeriv_sum_chaosProj_sq hW s F
  have h₂ := inner_malliavinDeriv_sum_chaosProj hW hF s
  have key : ‖malliavinDeriv W P X‖ ^ 2 ≤ ‖malliavinDeriv W P F‖ * ‖malliavinDeriv W P X‖ := by
    rw [h₁, ← h₂]
    exact real_inner_le_norm _ _
  rw [← h₁]
  nlinarith [norm_nonneg (malliavinDeriv W P X), norm_nonneg (malliavinDeriv W P F)]

/-- **The chaos description of `𝔻^{1,2}`.** For an isonormal process on a complete `H`, `F` lies
in `𝔻^{1,2}` exactly when it is a functional of `W` with `∑ₙ n ‖Jₙ F‖² < ∞`, and then
`E‖DF‖² = ∑ₙ n ‖Jₙ F‖²`. -/
theorem mem_sobolev12_iff (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    (F ∈ sobolev12 W P ↔ F ∈ gaussianL2 W P ∧
      Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProj W P n F‖ ^ 2) ∧
    (F ∈ sobolev12 W P →
      ‖malliavinDeriv W P F‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2) := by
  refine ⟨⟨fun hF ↦ ⟨hW.sobolev12_le_gaussianL2 hF, hW.summable_of_mem_sobolev12 hF⟩,
    fun ⟨hF, hs⟩ ↦ ?_⟩, fun hF ↦ ?_⟩
  · obtain ⟨G, hG, -⟩ := hW.exists_mem_malliavinGraph_of_summable hF hs
    exact mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨G, hG⟩
  · obtain ⟨G, hG, hnorm⟩ := hW.exists_mem_malliavinGraph_of_summable
      (hW.sobolev12_le_gaussianL2 hF) (hW.summable_of_mem_sobolev12 hF)
    rwa [hW.malliavinDeriv_eq_of_mem_malliavinGraph hG]

/-- **The Gaussian Poincaré inequality on Wiener space.** For an isonormal process on a complete
`H` and `F ∈ 𝔻^{1,2}`, `Var F ≤ E‖DF‖²`: in chaos coordinates,
`Var F = ∑_{n ≥ 1} ‖Jₙ F‖² ≤ ∑ₙ n ‖Jₙ F‖²`. -/
theorem variance_le (hW : IsIsonormal W P) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) :
    variance (⇑F) P ≤ ‖malliavinDeriv W P F‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  set a : ℕ → ℝ := fun n ↦ ‖chaosProj W P n F‖ ^ 2 with ha
  -- `E[F²] = ∑ₙ ‖Jₙ F‖²` and `‖J₀ F‖² = (E F)²`
  have hsum : HasSum a (‖F‖ ^ 2) := by
    have h := (hW.hasSum_chaosProj (hW.sobolev12_le_gaussianL2 hF)).mapL (innerSL ℝ F)
    simpa only [innerSL_apply_apply, inner_chaosProj_self, real_inner_self_eq_norm_sq] using h
  have hF2 : ‖F‖ ^ 2 = ∫ ω, (F ^ 2 : Ω → ℝ) ω ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  have ha0 : a 0 = (∫ ω, F ω ∂P) ^ 2 := by
    rw [ha]
    dsimp only
    rw [chaosProj_zero, ← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae (g := fun _ ↦ (∫ ω, F ω ∂P) * ∫ ω, F ω ∂P)
        ((memLp_const (∫ ω, F ω ∂P)).coeFn_toL2.mono fun ω hω ↦ by
          simp only [hω, Real.inner_apply])]
    simp [sq]
  have hs := hW.summable_of_mem_sobolev12 hF
  rw [variance_eq_sub (Lp.memLp F), ← hF2, ← ha0, (hW.mem_sobolev12_iff F).2 hF, ← hsum.tsum_eq,
    hsum.summable.tsum_eq_zero_add, hs.tsum_eq_zero_add, add_sub_cancel_left]
  simp only [CharP.cast_eq_zero, zero_mul, zero_add]
  exact Summable.tsum_le_tsum (fun n ↦ le_mul_of_one_le_left (by positivity) (by simp))
    ((summable_nat_add_iff 1).2 hsum.summable) ((summable_nat_add_iff 1).2 hs)

end Complete

end IsIsonormal

end TauCeti
