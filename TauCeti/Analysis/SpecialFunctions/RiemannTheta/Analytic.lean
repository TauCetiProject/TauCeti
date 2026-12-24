/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold
public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# Holomorphy of the Riemann theta function in `(z, Ω)`

This file shows that the theta function with characteristic `θ[a, b](z|Ω)`
(`TauCeti.riemannThetaChar`) is holomorphic in both variables together, on the set of pairs
`(z, Ω)` with `x ⬝ᵥ (Im Ω) x > 0` for all real `x ≠ 0`, which contains `ℂ^g × 𝔥_g`. In particular
it is entire in `z` for each fixed such `Ω`.

The point is that the Gaussian majorant of the theta series is uniform near each such pair: one
constant `c > 0` with `c ∑ᵢ xᵢ² ≤ x ⬝ᵥ (Im Ω) x` for all real `x` serves every `Ω` whose imaginary
part is entrywise close enough to that of `Ω₀`
(`Matrix.exists_pos_mul_sum_sq_le_dotProduct_mulVec_of_abs_sub_lt`). Hence the series converges
locally uniformly in `(z, Ω)`, and, its terms being entire, its sum is analytic by Osgood's lemma
(`TauCeti.analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional`).

Matrices carry no default norm, so analyticity is stated for compositions: for analytic maps
`y ↦ z y` and `y ↦ Ω y` out of a normed space, the latter analytic entrywise, `θ[a, b](z y|Ω y)` is
analytic at every point where the quadratic form of `Im Ω y` is positive. On the Siegel upper half
space, with its complex manifold structure, this says that `θ[a, b]` is holomorphic on `𝔥_g × ℂ^g`.

## Main results

* `TauCeti.hasSumLocallyUniformlyOn_riemannThetaChar`: the theta series converges locally
  uniformly in `(z, Ω)` on the set where the quadratic form of `Im Ω` is positive.
* `AnalyticAt.riemannThetaChar`: `θ[a, b](z y|Ω y)` is analytic in `y` wherever the
  quadratic form of `Im Ω y` is positive, for analytic `z` and entrywise analytic `Ω`.
* `TauCeti.differentiable_riemannThetaChar`, `TauCeti.continuous_riemannThetaChar`: the theta
  function is entire, hence continuous, in `z`.
* `TauCeti.contMDiff_riemannThetaChar`: `θ[a, b]` is holomorphic on `𝔥_g × ℂ^g`.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §1, Proposition 1.1, p. 118.
* J.-I. Igusa, *Theta Functions*, Springer, 1972, Ch. I §10, p. 49.
-/

public section

open Complex Matrix
open scoped Real Topology Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The open set of pairs `(z, Ω)` with `|Im zᵢ| < S` for all `i` and with the imaginary part of
`Ω` entrywise within `δ` of that of `Ω₀`, in the coordinates `(z, (Ω i j)ᵢⱼ)`. -/
private theorem isOpen_setOf_abs_im_lt_and_abs_im_sub_lt [Finite ι] (Ω₀ : Matrix ι ι ℂ) (S δ : ℝ) :
    IsOpen {p : (ι → ℂ) × (ι → ι → ℂ) |
      (∀ i, |(p.1 i).im| < S) ∧ ∀ i j, |(p.2 i j).im - (Ω₀ i j).im| < δ} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (by fun_prop) continuous_const)

/-- Near a pair `(z₀, Ω₀)` such that the quadratic form of `Im Ω₀` is positive, one summable
majorant bounds the theta terms at every `(z, Ω)` with `|Im zᵢ| < ‖z₀‖ + 1` and with `Im Ω`
entrywise within some `δ > 0` of `Im Ω₀`. -/
private theorem exists_summable_bound_riemannThetaCharTerm_of_abs_im_sub_lt (a : ι → ℝ)
    (z₀ : ι → ℂ) {Ω₀ : Matrix ι ι ℂ}
    (hΩ₀ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω₀.map Complex.im *ᵥ x)) :
    ∃ δ > 0, ∃ M : (ι → ℤ) → ℝ, Summable M ∧ ∀ (b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ),
      (∀ i, |(z i).im| < ‖z₀‖ + 1) → (∀ i j, |(Ω i j).im - (Ω₀ i j).im| < δ) →
      ∀ n, ‖riemannThetaCharTerm a b z Ω n‖ ≤ M n := by
  obtain ⟨c, hc, δ, hδ, hY⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec_of_abs_sub_lt hΩ₀
  obtain ⟨M, hM, hbound⟩ := exists_summable_bound_riemannThetaCharTerm a hc (‖z₀‖ + 1)
  exact ⟨δ, hδ, M, hM, fun b z Ω hz hΩ ↦ hbound b z Ω
    (hY _ fun i j ↦ by simpa only [map_apply] using hΩ i j) fun i ↦ (hz i).le⟩

/-- The pair `(z₀, Ω₀)` itself satisfies the two bounds `|Im zᵢ| < ‖z₀‖ + 1` and
`|Im Ωᵢⱼ - Im (Ω₀)ᵢⱼ| < δ` that cut out its neighbourhood above. -/
private theorem abs_im_lt_and_abs_im_sub_lt_self (z₀ : ι → ℂ) (Ω₀ : Matrix ι ι ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    (∀ i, |(z₀ i).im| < ‖z₀‖ + 1) ∧ ∀ i j, |(Ω₀ i j).im - (Ω₀ i j).im| < δ :=
  ⟨fun i ↦ ((abs_im_le_norm (z₀ i)).trans (norm_le_pi_norm z₀ i)).trans_lt (lt_add_one _),
    fun i j ↦ by simpa using hδ⟩

/-- **Locally uniform convergence in `(z, Ω)`.** The theta series converges to `θ[a, b](z|Ω)`
locally uniformly on the set of pairs `(z, Ω)` for which the quadratic form of `Im Ω` is positive,
in particular on `ℂ^g × 𝔥_g` (Mumford, Ch. II, Prop. 1.1). -/
theorem hasSumLocallyUniformlyOn_riemannThetaChar (a b : ι → ℝ) :
    HasSumLocallyUniformlyOn
      (fun n (p : (ι → ℂ) × Matrix ι ι ℂ) ↦ riemannThetaCharTerm a b p.1 p.2 n)
      (fun p ↦ riemannThetaChar a b p.1 p.2)
      {p | ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (p.2.map Complex.im *ᵥ x)} := by
  refine hasSumLocallyUniformlyOn_of_of_forall_exists_nhds fun p₀ hp₀ ↦ ?_
  obtain ⟨δ, hδ, M, hM, hbound⟩ :=
    exists_summable_bound_riemannThetaCharTerm_of_abs_im_sub_lt a p₀.1 hp₀
  -- The neighbourhood of `p₀` on which the majorant `M` bounds every term.
  have ht : {p : (ι → ℂ) × Matrix ι ι ℂ |
      (∀ i, |(p.1 i).im| < ‖p₀.1‖ + 1) ∧ ∀ i j, |(p.2 i j).im - (p₀.2 i j).im| < δ} ∈ 𝓝 p₀ :=
    (isOpen_setOf_abs_im_lt_and_abs_im_sub_lt p₀.2 _ δ).preimage
      (f := fun p : (ι → ℂ) × Matrix ι ι ℂ ↦ (p.1, fun i j ↦ p.2 i j)) (by fun_prop)
      |>.mem_nhds (abs_im_lt_and_abs_im_sub_lt_self p₀.1 p₀.2 hδ)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
  simp only [riemannThetaChar_def]
  exact .of_norm_le_summable hM fun n p hp ↦ hbound b p.1 p.2 hp.1 hp.2 n

/-- **Joint holomorphy.** For maps `z : E → ℂ^g` and `Ω : E → M_g(ℂ)` out of a complex normed
space, analytic at `y₀` (for `Ω`, entrywise), the theta function `θ[a, b](z y|Ω y)` is analytic at
`y₀` provided that the quadratic form of `Im (Ω y₀)` is positive, in particular when
`Ω y₀ ∈ 𝔥_g` (Mumford, Ch. II, Prop. 1.1). -/
theorem _root_.AnalyticAt.riemannThetaChar (a b : ι → ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z : E → ι → ℂ} {Ω : E → Matrix ι ι ℂ} {y₀ : E}
    (hz : AnalyticAt ℂ z y₀) (hΩ : ∀ i j, AnalyticAt ℂ (fun y ↦ Ω y i j) y₀)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((Ω y₀).map Complex.im *ᵥ x)) :
    AnalyticAt ℂ (fun y ↦ riemannThetaChar a b (z y) (Ω y)) y₀ := by
  obtain ⟨δ, hδ, M, hM, hbound⟩ :=
    exists_summable_bound_riemannThetaCharTerm_of_abs_im_sub_lt a (z y₀) hpos
  -- In the coordinates `(z, (Ω i j)ᵢⱼ)` the theta series is a series of entire functions
  -- dominated by `M` on an open neighbourhood of `(z y₀, Ω y₀)`, so its sum is analytic there.
  have hθ : AnalyticOnNhd ℂ
      (fun p : (ι → ℂ) × (ι → ι → ℂ) ↦ ∑' n, riemannThetaCharTerm a b p.1 (Matrix.of p.2) n)
      {p | (∀ i, |(p.1 i).im| < ‖z y₀‖ + 1) ∧ ∀ i j, |(p.2 i j).im - (Ω y₀ i j).im| < δ} :=
    analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional hM
      (fun n ↦ by
        simp only [riemannThetaCharTerm_def, dotProduct, mulVec, Matrix.of_apply]
        fun_prop)
      (isOpen_setOf_abs_im_lt_and_abs_im_sub_lt (Ω y₀) _ δ)
      fun n p hp ↦ hbound b p.1 (Matrix.of p.2) hp.1 (by simpa only [of_apply] using hp.2) n
  have hcoord : AnalyticAt ℂ (fun y ↦ (z y, fun i j ↦ Ω y i j)) y₀ :=
    hz.prod (analyticAt_pi_iff.2 fun i ↦ analyticAt_pi_iff.2 fun j ↦ hΩ i j)
  have hof (y : E) : Matrix.of (fun i j ↦ Ω y i j) = Ω y := Matrix.ext fun i j ↦ of_apply _ i j
  simpa only [riemannThetaChar_def, Function.comp_def, hof] using
    AnalyticAt.comp (f := fun y ↦ (z y, fun i j ↦ Ω y i j))
      (hθ _ (abs_im_lt_and_abs_im_sub_lt_self (z y₀) (Ω y₀) hδ)) hcoord

/-- The theta function with characteristic is **entire** in `z` when the quadratic form of
`Im Ω` is positive (Mumford, Ch. II, Prop. 1.1). -/
theorem differentiable_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Differentiable ℂ fun z ↦ riemannThetaChar a b z Ω := fun _ ↦
  (AnalyticAt.riemannThetaChar (z := fun z ↦ z) (Ω := fun _ ↦ Ω) a b analyticAt_id
    (fun _ _ ↦ analyticAt_const) hΩ).differentiableAt

/-- The theta function with characteristic is continuous in `z` when the quadratic form of
`Im Ω` is positive. -/
theorem continuous_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Continuous fun z ↦ riemannThetaChar a b z Ω :=
  (differentiable_riemannThetaChar a b hΩ).continuous

/-- **Holomorphy on the Siegel upper half space.** The theta function with characteristic,
`(Ω, z) ↦ θ[a, b](z|Ω)`, is holomorphic on `𝔥_g × ℂ^g`, for the complex manifold structure of
`𝔥_g` given by its upper-triangular coordinates. -/
theorem contMDiff_riemannThetaChar {g : ℕ} (a b : Fin g → ℝ) {n : ℕ∞ω} :
    ContMDiff (𝓘(ℂ, SiegelUpperHalfSpace.Coordinates g).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ) n
      fun p : SiegelUpperHalfSpace g × (Fin g → ℂ) ↦ riemannThetaChar a b p.2 p.1 := by
  refine SiegelUpperHalfSpace.contMDiff_prod_of_contDiffAt
    (fun q ↦ riemannThetaChar a b q.2 (ofUpperEntries q.1))
    (fun Ω z ↦ AnalyticAt.contDiffAt ?_) fun Ω z ↦ by
      rw [SiegelUpperHalfSpace.ofUpperEntries_upperEntries_coe]
  refine analyticAt_snd.riemannThetaChar a b
    (fun i j ↦ analyticAt_fst.matrix_ofUpperEntries_apply i j) fun x hx ↦ ?_
  rw [SiegelUpperHalfSpace.ofUpperEntries_upperEntries_coe]
  exact (SiegelUpperHalfSpace.posDef_im Ω.property).dotProduct_mulVec_pos hx

end TauCeti
