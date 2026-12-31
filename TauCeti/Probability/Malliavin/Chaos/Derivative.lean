/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Basic
public import TauCeti.Probability.Malliavin.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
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
* `TauCeti.IsIsonormal.hasSum_malliavinDeriv_chaosProj`: `DF = ∑ₙ D Jₙ F` for `F ∈ 𝔻^{1,2}`.
* `TauCeti.IsIsonormal.chaosProj_toL2_inner_malliavinDeriv`: `Jₙ ⟪DF, h⟫ = ⟪D Jₙ₊₁ F, h⟫`.
* `TauCeti.IsIsonormal.mem_sobolev12_iff`: the chaos description of `𝔻^{1,2}` and
  `E‖DF‖² = ∑ₙ n ‖Jₙ F‖²`.
* `TauCeti.IsIsonormal.hasSum_inner_malliavinDeriv`: its polarized form,
  `⟪DF, DG⟫ = ∑ₙ n ⟪Jₙ F, Jₙ G⟫` for `F, G ∈ 𝔻^{1,2}`.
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
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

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

/-- A Wick power is almost surely the cylinder functional of `![h]` whose profile is the Hermite
polynomial of the coordinate. -/
private theorem wickPower_ae_eq_eval_proj_wVec (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    wickPower W n h =ᵐ[P] fun ω ↦
      (hermiteHeat n (‖h‖ ^ 2)).eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) :=
  (hW.wickPower_ae_eq_eval_hermiteHeat n h).mono fun ω hω ↦ by simp [hω, wVec_apply]

/-- The `H`-valued functional `n :W(h)ⁿ⁻¹: h` belongs to every finite `Lᵖ` space. -/
theorem memLp_smul_wickPower (hW : IsIsonormal W P) (n : ℕ) (h : H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) p P :=
  have := hW.isProbabilityMeasure
  ((hW.memLp_wickPower (n - 1) h hp).const_mul _).smul (memLp_top_const h)

/-- **The derivative of a Wick power.** For an isonormal process, `(:W(h)ⁿ:, n :W(h)ⁿ⁻¹: h)` lies
in the graph of the Malliavin derivative. -/
theorem mk_toL2_wickPower_mem_malliavinGraph (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    (toL2 P (wickPower W n h), toL2 P fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) ∈
      malliavinGraph W P := by
  have := hW.isProbabilityMeasure
  set p := hermiteHeat n (‖h‖ ^ 2)
  have hf := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasTemperateGrowth.polynomial_eval p
  have hF : toL2 P (wickPower W n h) =ᵐ[P]
      fun ω ↦ p.eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) :=
    (hW.memLp_wickPower n h (by simp)).coeFn_toL2.trans (hW.wickPower_ae_eq_eval_proj_wVec n h)
  have heq : toL2 P (fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h) =
      (hW.memLp_cylinderGrad ![h] hf (p := 2) ENNReal.ofNat_ne_top).toLp _ := by
    rw [(hW.memLp_smul_wickPower n h ENNReal.ofNat_ne_top).toL2_eq_toLp, MemLp.toLp_eq_toLp_iff]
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
  have hq := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasTemperateGrowth.polynomial_eval q
  calc ∫ ω, wickPower W m h ω * ⟪malliavinDeriv W P F ω, h⟫ ∂P
      = ∫ ω, q.eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) *
          ⟪malliavinDeriv W P F ω, h⟫ ∂P := by
        exact integral_congr_ae ((hW.wickPower_ae_eq_eval_proj_wVec m h).mono fun ω hω ↦ by
          simp only [hω, q])
    _ = ∫ ω, -(F ω * ⟪cylinderGrad W ![h] (fun v ↦ q.eval (EuclideanSpace.proj 0 v)) ω, h⟫) +
          F ω * q.eval (EuclideanSpace.proj (0 : Fin 1) (wVec W ![h] ω)) * W h ω ∂P :=
        hW.integral_mul_inner_malliavinDeriv ![h] hq h hF
    _ = ∫ ω, F ω * wickPower W (m + 1) h ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hW.wickPower_ae_eq_eval_hermiteHeat (m + 1) h] with ω hω
        rw [hω, cylinderGrad_eval, hermiteHeat_succ, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        simp only [derivative_hermiteHeat, map_natCast, eval_mul, eval_natCast, PiLp.proj_apply,
          wVec_apply, Matrix.cons_val_fin_one, map_pow, eval_sub, eval_X, eval_pow, eval_C, q]
        ring

/-- **The derivative of a Wick power against `D F`.** For `F ∈ 𝔻^{1,2}`,
`⟪DF, n :W(h)ⁿ⁻¹: h⟫ = n ⟪F, :W(h)ⁿ:⟫` in `L²`. -/
theorem inner_malliavinDeriv_toL2_wickPower (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (n : ℕ) (h : H) :
    ⟪malliavinDeriv W P F, toL2 P fun ω ↦ ((n : ℝ) * wickPower W (n - 1) h ω) • h⟫ =
      n * ⟪F, toL2 P (wickPower W n h)⟫ := by
  have h₁ := (Lp.memLp (malliavinDeriv W P F)).inner_toL2 (𝕜 := ℝ)
    (hW.memLp_smul_wickPower n h ENNReal.ofNat_ne_top)
  have h₂ := (Lp.memLp F).inner_toL2 (𝕜 := ℝ) (hW.memLp_wickPower n h (by simp))
  rw [Lp.toL2_coeFn] at h₁ h₂
  rw [h₁, h₂]
  simp only [real_inner_smul_right, mul_assoc, integral_const_mul, Real.inner_apply]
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

/-- Derivatives of distinct chaos components are orthogonal. -/
private theorem pairwise_inner_malliavinDeriv_chaosProj (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    Pairwise fun m n ↦
      ⟪malliavinDeriv W P (chaosProj W P m F), malliavinDeriv W P (chaosProj W P n F)⟫ = 0 := by
  intro m n hmn
  rw [hW.inner_malliavinDeriv_of_mem_wienerChaos (chaosProj_apply_mem W P n F)
    (hW.wienerChaos_le_sobolev12 m (chaosProj_apply_mem W P m F)),
    hW.pairwise_inner_chaosProj F hmn, mul_zero]

/-- On a finite sum `X = ∑_{n ∈ s} Jₙ F` of chaos components, `E‖DX‖² = ∑_{n ∈ s} n ‖Jₙ F‖²`. -/
private theorem norm_malliavinDeriv_sum_chaosProj_sq (hW : IsIsonormal W P) (s : Finset ℕ)
    (F : Lp ℝ 2 P) :
    ‖malliavinDeriv W P (∑ n ∈ s, chaosProj W P n F)‖ ^ 2 =
      ∑ n ∈ s, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2 := by
  have hmem (n : ℕ) := chaosProj_apply_mem W P n F
  rw [hW.malliavinDeriv_sum s fun n _ ↦ hW.wienerChaos_le_sobolev12 n (hmem n),
    norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      ((hW.pairwise_inner_malliavinDeriv_chaosProj F).set_pairwise _)]
  exact Finset.sum_congr rfl fun n _ ↦ hW.norm_malliavinDeriv_sq_of_mem_wienerChaos (hmem n)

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
and `(F, ∑ₙ D Jₙ F)` lies in the graph. -/
private theorem exists_mem_malliavinGraph_of_summable (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) (hs : Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProj W P n F‖ ^ 2) :
    ∃ G, (F, G) ∈ malliavinGraph W P ∧
      HasSum (fun n ↦ malliavinDeriv W P (chaosProj W P n F)) G := by
  have hmem (n : ℕ) := hW.wienerChaos_le_sobolev12 n (chaosProj_apply_mem W P n F)
  have hnorm (n : ℕ) := hW.norm_malliavinDeriv_sq_of_mem_wienerChaos (chaosProj_apply_mem W P n F)
  obtain ⟨G, hG⟩ := (summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero
    (hW.pairwise_inner_malliavinDeriv_chaosProj F)).2 (by simpa only [hnorm] using hs)
  exact ⟨G, isClosed_malliavinGraph.mem_of_tendsto
    ((hW.hasSum_chaosProj hF).prodMk hG).tendsto_sum_nat
    (.of_forall fun N ↦ sum_mem fun n _ ↦ mk_malliavinDeriv_mem_malliavinGraph (hmem n)), hG⟩

/-- For an isonormal process on a complete `H` and `F ∈ 𝔻^{1,2}`, `∑ₙ n ‖Jₙ F‖²` converges:
its partial sums are `‖D(∑_{n ∈ s} Jₙ F)‖² ≤ E‖DF‖²`. -/
theorem summable_natCast_mul_norm_sq_chaosProj (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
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

/-- **The chaos expansion of the derivative.** For an isonormal process on a complete `H` and
`F ∈ 𝔻^{1,2}`, `DF = ∑ₙ D Jₙ F` in `L²(P; H)`. -/
theorem hasSum_malliavinDeriv_chaosProj (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) :
    HasSum (fun n ↦ malliavinDeriv W P (chaosProj W P n F)) (malliavinDeriv W P F) := by
  obtain ⟨G, hG, hs⟩ := hW.exists_mem_malliavinGraph_of_summable
    (hW.sobolev12_le_gaussianL2 hF) (hW.summable_natCast_mul_norm_sq_chaosProj hF)
  rwa [hW.malliavinDeriv_eq_of_mem_malliavinGraph hG]

/-- The directional derivative of an element of the Wiener chaos of order `n` lies in the chaos
of order `n - 1`. -/
theorem toL2_inner_malliavinDeriv_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ}
    {X : Lp ℝ 2 P} (hX : X ∈ wienerChaos W P n) (h : H) :
    toL2 P (fun ω ↦ ⟪malliavinDeriv W P X ω, h⟫) ∈ wienerChaos W P (n - 1) := by
  have hmem := hW.wienerChaos_le_sobolev12 n
  -- On the chaos of order `n` the derivative is a bounded linear map.
  let D : wienerChaos W P n →L[ℝ] Lp H 2 P := LinearMap.mkContinuous
    { toFun X := malliavinDeriv W P X
      map_add' X Y := hW.malliavinDeriv_add (hmem X.property) (hmem Y.property)
      map_smul' c X := hW.malliavinDeriv_smul c (hmem X.property) } √n fun X ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
    exact (hW.norm_malliavinDeriv_sq_of_mem_wienerChaos X.property).le
  let T := ((innerSL ℝ h).compLpL 2 P).comp D
  have hT (X : wienerChaos W P n) : T X = toL2 P (fun ω ↦ ⟪malliavinDeriv W P X ω, h⟫) :=
    (toL2_inner_const_eq _ h).symm
  let K := ((wienerChaos W P (n - 1)).comap T.toLinearMap).map (wienerChaos W P n).subtype
  have hK : IsClosed (K : Set (Lp ℝ 2 P)) := by
    rw [Submodule.map_coe]
    exact (isClosed_wienerChaos W P n).isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_wienerChaos W P (n - 1)).preimage T.continuous)
  have hle : wienerChaos W P n ≤ K := wienerChaos_le hK fun u ↦ by
    refine ⟨⟨_, toL2_wickPower_mem_wienerChaos W P n u⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hT,
      hW.malliavinDeriv_eq_of_mem_malliavinGraph (hW.mk_toL2_wickPower_mem_malliavinGraph n u)]
    have heq : toL2 P (fun ω ↦ ⟪(toL2 P fun ω ↦ ((n : ℝ) * wickPower W (n - 1) u ω) • u) ω, h⟫) =
        ((n : ℝ) * ⟪u, h⟫) • toL2 P (wickPower W (n - 1) u) := by
      rw [← toL2_smul]
      refine toL2_congr_ae ?_
      filter_upwards [(hW.memLp_smul_wickPower n u ENNReal.ofNat_ne_top).coeFn_toL2] with ω hω
      rw [hω, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P _ u)
  obtain ⟨Y, hY, rfl⟩ := hle hX
  rw [Submodule.subtype_apply, ← hT]
  exact hY

/-- **The derivative lowers the chaos order.** For `F ∈ 𝔻^{1,2}`, the component of order `n` of
`⟪DF, h⟫` is `⟪D Jₙ₊₁ F, h⟫`. -/
@[simp] theorem chaosProj_toL2_inner_malliavinDeriv (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (n : ℕ) (h : H) :
    chaosProj W P n (toL2 P fun ω ↦ ⟪malliavinDeriv W P F ω, h⟫) =
      toL2 P fun ω ↦ ⟪malliavinDeriv W P (chaosProj W P (n + 1) F) ω, h⟫ := by
  have hmem (m : ℕ) : toL2 P (fun ω ↦ ⟪malliavinDeriv W P (chaosProj W P m F) ω, h⟫) ∈
      wienerChaos W P (m - 1) :=
    hW.toL2_inner_malliavinDeriv_mem_wienerChaos (chaosProj_apply_mem W P m F) h
  have hs := ((hW.hasSum_malliavinDeriv_chaosProj hF).mapL ((innerSL ℝ h).compLpL 2 P)).mapL
    (chaosProj W P n)
  simp only [← toL2_inner_const_eq] at hs
  rw [← chaosProj_eq_self_iff.2 (hmem (n + 1)), Nat.add_sub_cancel]
  refine hs.unique (hasSum_single (n + 1) fun m hm ↦ ?_)
  rcases m with _ | m
  · have h0 : malliavinDeriv W P (chaosProj W P 0 F) = 0 := by
      simpa using hW.norm_malliavinDeriv_sq_of_mem_wienerChaos (chaosProj_apply_mem W P 0 F)
    rw [h0, toL2_inner_const_eq, map_zero, map_zero]
  · exact hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos (by lia) (hmem (m + 1))

/-- **The chaos description of `𝔻^{1,2}`.** For an isonormal process on a complete `H`, `F` lies
in `𝔻^{1,2}` exactly when it is a functional of `W` with `∑ₙ n ‖Jₙ F‖² < ∞`, and then
`E‖DF‖² = ∑ₙ n ‖Jₙ F‖²`. -/
theorem mem_sobolev12_iff (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    (F ∈ sobolev12 W P ↔ F ∈ gaussianL2 W P ∧
      Summable fun n : ℕ ↦ (n : ℝ) * ‖chaosProj W P n F‖ ^ 2) ∧
    (F ∈ sobolev12 W P →
      ‖malliavinDeriv W P F‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖chaosProj W P n F‖ ^ 2) := by
  refine ⟨⟨fun hF ↦ ⟨hW.sobolev12_le_gaussianL2 hF,
      hW.summable_natCast_mul_norm_sq_chaosProj hF⟩,
    fun ⟨hF, hs⟩ ↦ ?_⟩, fun hF ↦ ?_⟩
  · obtain ⟨G, hG, -⟩ := hW.exists_mem_malliavinGraph_of_summable hF hs
    exact mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨G, hG⟩
  · have h := hasSum_norm_sq_of_pairwise_inner_eq_zero
      (hW.pairwise_inner_malliavinDeriv_chaosProj F) (hW.hasSum_malliavinDeriv_chaosProj hF)
    simpa only [hW.norm_malliavinDeriv_sq_of_mem_wienerChaos (chaosProj_apply_mem W P _ F)]
      using h.tsum_eq.symm

/-- **The polarized chaos description of `𝔻^{1,2}`.** For an isonormal process on a complete
`H` and `F, G ∈ 𝔻^{1,2}`, `⟪DF, DG⟫ = ∑ₙ n ⟪Jₙ F, Jₙ G⟫`. -/
theorem hasSum_inner_malliavinDeriv (hW : IsIsonormal W P) {F G : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (hG : G ∈ sobolev12 W P) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ⟪chaosProj W P n F, chaosProj W P n G⟫)
      ⟪malliavinDeriv W P F, malliavinDeriv W P G⟫ := by
  have h {X : Lp ℝ 2 P} (hX : X ∈ sobolev12 W P) :
      HasSum (fun n : ℕ ↦ (n : ℝ) * ‖chaosProj W P n X‖ ^ 2) (‖malliavinDeriv W P X‖ ^ 2) := by
    rw [(hW.mem_sobolev12_iff X).2 hX]
    exact (hW.summable_natCast_mul_norm_sq_chaosProj hX).hasSum
  -- Expand `‖D(F + G)‖² = ‖DF‖² + 2 ⟪DF, DG⟫ + ‖DG‖²` on both sides.
  have key := ((h (add_mem hF hG)).sub ((h hF).add (h hG))).div_const 2
  rw [hW.malliavinDeriv_add hF hG, norm_add_sq_real] at key
  convert key using 1
  · ext n
    rw [map_add, norm_add_sq_real]
    ring
  · ring

/-- **The Gaussian Poincaré inequality on Wiener space.** For an isonormal process on a complete
`H` and `F ∈ 𝔻^{1,2}`, `Var F ≤ E‖DF‖²`: in chaos coordinates,
`Var F = ∑_{n ≥ 1} ‖Jₙ F‖² ≤ ∑ₙ n ‖Jₙ F‖²`. -/
theorem variance_le (hW : IsIsonormal W P) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) :
    variance (⇑F) P ≤ ‖malliavinDeriv W P F‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  have hvar : variance (⇑F) P = ‖F‖ ^ 2 - ‖chaosProj W P 0 F‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp F), norm_sq_chaosProj_zero,
      L2.norm_sq_eq_integral_sq_of_ae_eq .rfl]
    simp only [Pi.pow_apply]
  -- Remove the term of order `0` from `‖F‖² = ∑ₙ ‖Jₙ F‖²`, and compare with `∑ₙ n ‖Jₙ F‖²`.
  have hsum := (hW.hasSum_norm_sq_chaosProj (hW.sobolev12_le_gaussianL2 hF)).sub
    (hasSum_ite_eq 0 (‖chaosProj W P 0 F‖ ^ 2))
  rw [hvar, (hW.mem_sobolev12_iff F).2 hF]
  refine hasSum_le (fun n ↦ ?_) hsum (hW.summable_natCast_mul_norm_sq_chaosProj hF).hasSum
  rcases n with _ | n
  · simp
  · simpa using le_mul_of_one_le_left (sq_nonneg ‖chaosProj W P (n + 1) F‖)
      (by simp : (1 : ℝ) ≤ (n + 1 : ℕ))

end Complete

end IsIsonormal

end TauCeti
