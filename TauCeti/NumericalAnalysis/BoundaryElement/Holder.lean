/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
public import TauCeti.Topology.ContinuousMap.ExtendZero
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.Kernel.Holder
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Hölder continuity of the layer potentials

Let `Γ` be the compact boundary of a domain `Ω ⊆ ℝ × E`, of dimension `m = dim E`, with surface
measure `σ`. The layer potentials of the Laplace equation gain almost one order of smoothness: for a
density `φ` that is only essentially bounded for `σ`, in particular for a continuous one,

* the single-layer potential `S φ` is `β`-Hölder on the whole space for every `0 < β < 1`, in the
  plane and in space, when `Ω` is a Lipschitz domain;
* the double-layer operator `K φ(x) = ∫ ∂Φ(x - y)/∂ν(y) φ(y) dσ(y)` and its adjoint
  `K' φ(x) = ∫ ∂Φ(x - y)/∂ν(x) φ(y) dσ(y)` are `β`-Hölder on `Γ` for every `β < 1`, when `Ω` is of
  class `C²`.

The `β`-Hölder constants of `S φ`, `K φ` and `K' φ` are at most a constant times the `L^∞` norm of
`φ`, hence at most a constant times the sup norm for a continuous `φ`. Only this Hölder seminorm is
bounded here, not the sup norm of the image: in the plane `S φ` can grow logarithmically at
infinity. In potential theory this is the first step of the regularity of the solutions of the
boundary integral equations. The `C^{1,α}` regularity of `S φ` for a Hölder density `φ`, which the
composition of the hypersingular operator with the single layer needs, is a further step and is not
proved here.

The exponent `β = 1` is excluded: on the unit circle `S` maps `cos nθ` to `cos nθ / (2n)`, so
`(S φ)'` is a multiple of the conjugate function of `φ`, which can be unbounded for a continuous
`φ`. On the unit sphere `K = K' = -S / 2`.

All the kernels `k(x, y)` satisfy, with `ρ = ‖x - x'‖`,

`|k(x, y) - k(x', y)| ≤ C ρ^β (‖x - y‖^(1 - β - m) + ‖x' - y‖^(1 - β - m))`,

and the powers on the right have integrals over `Γ` bounded uniformly in the pole, as `β < 1`; then
`TauCeti.holderOnWith_integral_of_eNorm_sub_le` applies. For the double layer the bound uses the
curvature of `Γ`: by the normal estimates the numerator `N(x) = ⟪ν(y), x - y⟫` satisfies
`|N(x)| ≤ L ‖x - y‖²` and `|N(x) - N(x')| ≤ L ρ (‖x - y‖ + ρ)`, and the same holds for `K'`.

## Main results

* `TauCeti.exists_holderWith_singleLayerPotential_of_measure_closedBall_le`: Hölder continuity of
  the single-layer potential of a bounded density against a finite measure with a growth bound.
* `Set.IsLipschitzDomainWith.exists_holderWith_singleLayerPotential_of_memLp`: the single-layer
  potential of a bounded density on a compact Lipschitz boundary, in particular on a `C²` boundary;
  `Set.IsLipschitzDomainWith.exists_holderWith_singleLayerPotential`: the same for a continuous
  density.
* `Set.IsC2Domain.exists_holderOnWith_doubleLayerPotential_of_memLp`,
  `Set.IsC2Domain.exists_holderOnWith_adjointDoubleLayer_of_memLp`: the operators `K` and `K'` for a
  bounded density on a compact `C²` boundary;
  `Set.IsC2Domain.exists_holderOnWith_doubleLayerPotential`,
  `Set.IsC2Domain.exists_holderOnWith_adjointDoubleLayer`: the same for a continuous density.

## References

* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, Wiley, 1983, Chapter 2.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 7, and Lemma 6.16 for
  the normal estimates.
-/

public section

open MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-- A bound on a real number by an increment `A ‖x - x'‖ ^ β (a + b)`, in extended distances. -/
private theorem eNorm_le_mul_edist_rpow_mul_add {G : Type*} [SeminormedAddCommGroup G] {x x' : G}
    {u A a b : ℝ} {β : ℝ≥0} (hA : 0 ≤ A) (h : |u| ≤ A * ‖x - x'‖ ^ (β : ℝ) * (a + b)) :
    ‖u‖ₑ ≤ A.toNNReal * edist x x' ^ (β : ℝ) * (ENNReal.ofReal a + ENNReal.ofReal b) :=
  calc ‖u‖ₑ ≤ ENNReal.ofReal (A * ‖x - x'‖ ^ (β : ℝ) * (a + b)) := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal h
    _ = A.toNNReal * edist x x' ^ (β : ℝ) * ENNReal.ofReal (a + b) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA, edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg, ENNReal.ofNNReal_toNNReal]
    _ ≤ _ := by gcongr; exact ENNReal.ofReal_add_le

/-! ### The single-layer potential -/

section SingleLayer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The increments of the fundamental solution in the target point, in extended distances. At
coincident points the right-hand side is infinite. -/
private theorem exists_eNorm_laplaceFundamentalSolution_sub_le
    (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ A : ℝ≥0, ∀ x x' y : F,
      ‖laplaceFundamentalSolution F (x - y) - laplaceFundamentalSolution F (x' - y)‖ₑ ≤
        A * edist x x' ^ (β : ℝ) * (edist x y ^ (-((finrank ℝ F : ℝ) - 2 + β)) +
          edist x' y ^ (-((finrank ℝ F : ℝ) - 2 + β))) := by
  obtain ⟨A, hA, h⟩ := exists_abs_laplaceFundamentalSolution_sub_le hF (NNReal.coe_pos.2 hβ)
    (NNReal.coe_le_one.2 hβ1)
  have hs : 0 < (finrank ℝ F : ℝ) - 2 + β := by
    have : (2 : ℝ) ≤ finrank ℝ F := by rcases hF with h | h <;> rw [h] <;> norm_num
    have := NNReal.coe_pos.2 hβ
    linarith
  set s := (finrank ℝ F : ℝ) - 2 + β
  refine ⟨A.toNNReal, fun x x' y ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hxx'
  · simp
  have hne : (A.toNNReal : ℝ≥0∞) * edist x x' ^ (β : ℝ) ≠ 0 := by
    simp [hA, hxx', edist_ne_top]
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs), ENNReal.mul_top hne]
  rcases eq_or_ne x' y with rfl | hx'y
  · simp [ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs), ENNReal.mul_top hne]
  have hx := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hx' := norm_pos_iff.2 (sub_ne_zero.2 hx'y)
  have hmin : min ‖x - y‖ ‖x' - y‖ ^ (-s) ≤ ‖x - y‖ ^ (-s) + ‖x' - y‖ ^ (-s) := by
    rcases min_choice ‖x - y‖ ‖x' - y‖ with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  have hle := (h _ _ (sub_ne_zero.2 hxy) (sub_ne_zero.2 hx'y)).trans
    (mul_le_mul_of_nonneg_left hmin (by positivity))
  rw [sub_sub_sub_cancel_right] at hle
  simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hx,
    ENNReal.ofReal_rpow_of_pos hx'] using eNorm_le_mul_edist_rpow_mul_add hA.le hle

variable [MeasurableSpace F] [BorelSpace F] {σ : Measure F} {K : Set F}

/-- **The single-layer potential is Hölder continuous on the whole space**, in the plane and in
space (`dim F = 2` or `3`): let the finite measure `σ` be carried by a set `K` such that the balls
centred in `K` of radius `0 < r ≤ R` have mass at most `C r^α`, and let `0 < β ≤ 1` with
`dim F - 2 + β < α`. There is a constant `A` such that for every bounded density `φ` the potential
`S φ` is `β`-Hölder with constant `A ‖φ‖_∞`. The surface measure of a compact Lipschitz boundary
satisfies the growth bound with `α = dim F - 1`, which allows every `β < 1`. -/
theorem exists_holderWith_singleLayerPotential_of_measure_closedBall_le
    [IsFiniteMeasure σ] (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (hσ : σ Kᶜ = 0) {C : ℝ≥0}
    {α R : ℝ} {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1) (hα : (finrank ℝ F : ℝ) - 2 + β < α)
    (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α)) :
    ∃ A : ℝ≥0, ∀ φ : F → ℝ, MemLp φ ∞ σ →
      HolderWith (A * (eLpNorm φ ∞ σ).toNNReal) β (singleLayerPotential σ φ) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  have hs : 0 ≤ (finrank ℝ F : ℝ) - 2 + β := by
    have : (2 : ℝ) ≤ finrank ℝ F := by rcases hF with h | h <;> rw [h] <;> norm_num
    linarith [β.coe_nonneg]
  obtain ⟨A, hA⟩ := exists_eNorm_laplaceFundamentalSolution_sub_le hF hβ hβ1
  obtain ⟨C', hC'⟩ := exists_measure_closedBall_le_of_forall_mem hσ ENNReal.coe_ne_top
    (hs.trans hα.le) hR hball
  set s := (finrank ℝ F : ℝ) - 2 + β
  -- The potentials of `‖x - y‖ ^ (-s)` are bounded uniformly in the pole.
  have hM (x : F) := lintegral_edist_rpow_neg_le (μ := σ) (x := x) (C := C') (s := α) hs
    fun r hr _ ↦ by simpa [ENNReal.ofReal_rpow_of_pos hr] using hC' x r hr
  set M : ℝ≥0∞ := σ univ + C' * 2 ^ s * (1 - 2 ^ (s - α))⁻¹
  have hMtop : M ≠ ∞ := measure_univ_add_mul_two_rpow_mul_inv_ne_top ENNReal.coe_ne_top hα
  refine ⟨2 * A * M.toNNReal, fun φ hφ ↦ ?_⟩
  have hφtop : eLpNorm φ ∞ σ ≠ ∞ := hφ.eLpNorm_ne_top
  have key := holderOnWith_integral_of_eNorm_sub_le (S := univ) (μ := σ) (β := β)
    (f := fun x y ↦ laplaceFundamentalSolution F (x - y) * φ y) (g := fun x y ↦ edist x y ^ (-s))
    (C := A * (eLpNorm φ ∞ σ).toNNReal) (M := M.toNNReal)
    (fun x _ ↦ (measurable_laplaceFundamentalSolution.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (fun x _ ↦ (by fun_prop : Measurable fun y ↦ edist x y ^ (-s)).aemeasurable)
    (fun x _ x' _ ↦ ?_) (fun x _ ↦ by rw [ENNReal.coe_toNNReal hMtop]; exact hM x)
  · rw [holderOnWith_univ] at key
    rw [funext (singleLayerPotential_def σ φ)]
    convert key using 1
    ring
  · filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := σ)] with y hy
    rw [← sub_mul, eNorm_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal hφtop, eLpNorm_exponent_top
      hφ.aestronglyMeasurable]
    refine (mul_le_mul' (hA x x' y) hy).trans_eq ?_
    ring

end SingleLayer

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- **Hölder continuity of the single layer for bounded densities** on a compact Lipschitz boundary
in the plane or in space: for `0 < β < 1` there is a constant `C` such that for every density `φ`
that is essentially bounded for the surface measure, the single-layer potential is `β`-Hölder on
the whole space, in particular on the boundary, with constant `C ‖φ‖_∞`. -/
theorem Set.IsLipschitzDomainWith.exists_holderWith_singleLayerPotential_of_memLp {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    [CompactSpace (frontier Ω)] {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : WithLp 2 (ℝ × E) → ℝ, MemLp φ ∞ (boundaryMeasure Ω) →
      HolderWith (C * (eLpNorm φ ∞ (boundaryMeasure Ω)).toNNReal) β
        (singleLayerPotential (boundaryMeasure Ω) φ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hK : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  have hdimF : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by simp [Nat.add_comm]
  obtain ⟨A, R, hR, hball⟩ := hΩ.exists_boundaryMeasure_closedBall_le hK
  have hα : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 + β < finrank ℝ E := by
    have := NNReal.coe_lt_one.2 hβ1
    rw [hdimF]
    push_cast
    linarith
  have := hK.isFiniteMeasure_of_measure_closedBall_le (boundaryMeasure_compl_frontier Ω)
    ENNReal.coe_ne_top hR hball
  exact exists_holderWith_singleLayerPotential_of_measure_closedBall_le (by omega)
    (boundaryMeasure_compl_frontier Ω) hβ hβ1.le hα hR hball

/-- **Hölder continuity of the single layer** on a compact Lipschitz boundary in the plane or in
space (Colton–Kress, Chapter 2): for `0 < β < 1` there is a constant `C` such that for every
continuous density `φ` on the boundary, extended by `0`, the single-layer potential is `β`-Hölder on
the whole space, in particular on the boundary, with constant `C ‖φ‖`. A domain of class `C²` is a
Lipschitz domain by `Set.IsC2Domain.isLipschitzDomainWith`. -/
theorem Set.IsLipschitzDomainWith.exists_holderWith_singleLayerPotential {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    [CompactSpace (frontier Ω)] {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : C(frontier Ω, ℝ),
      HolderWith (C * ‖φ‖₊) β (singleLayerPotential (boundaryMeasure Ω) φ.extendZero) := by
  obtain ⟨C, hC⟩ := hΩ.exists_holderWith_singleLayerPotential_of_memLp hdim hβ hβ1
  refine ⟨C, fun φ ↦ ?_⟩
  have hs : NullMeasurableSet (frontier Ω) (boundaryMeasure Ω) :=
    isClosed_frontier.nullMeasurableSet
  have hle := ENNReal.toNNReal_mono eNorm_ne_top (φ.eLpNorm_top_extendZero_le hs)
  exact (hC _ (φ.memLp_top_extendZero hs)).mono (mul_le_mul_right hle C)

/-! ### The double-layer operator and its adjoint -/

variable [FiniteDimensional ℝ E]

/-- **Kernels whose numerator vanishes to second order** on a compact Lipschitz boundary of
dimension `m`: if `|N x y| ≤ B ‖x - y‖²` and
`|N x y - N x' y| ≤ B ‖x - x'‖ (‖x - y‖ + ‖x - x'‖)` on the boundary, then the integral operator
with kernel `N x y / ‖x - y‖^(m + 1)` maps essentially bounded densities to `β`-Hölder functions,
for every `β < 1`. -/
private theorem exists_holderOnWith_integral_div_norm_pow {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) [CompactSpace (frontier Ω)]
    {N : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) → ℝ} {B : ℝ}
    (hNm : ∀ x ∈ frontier Ω, AEStronglyMeasurable (N x) (boundaryMeasure Ω))
    (hN : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |N x y| ≤ B * ‖x - y‖ ^ 2)
    (hN' : ∀ x ∈ frontier Ω, ∀ x' ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |N x y - N x' y| ≤ B * ‖x - x'‖ * (‖x - y‖ + ‖x - x'‖)) {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : WithLp 2 (ℝ × E) → ℝ, MemLp φ ∞ (boundaryMeasure Ω) →
      HolderOnWith (C * (eLpNorm φ ∞ (boundaryMeasure Ω)).toNNReal) β
        (fun x ↦ ∫ y, N x y / ‖x - y‖ ^ (finrank ℝ E + 1) * φ y ∂boundaryMeasure Ω)
        (frontier Ω) := by
  wlog hB : 0 ≤ B generalizing B
  · exact this (B := |B|) (fun x hx y hy ↦ (hN x hx y hy).trans (by gcongr; exact le_abs_self B))
      (fun x hx x' hx' y hy ↦ (hN' x hx x' hx' y hy).trans (by gcongr; exact le_abs_self B))
      (abs_nonneg B)
  have hc : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  have hae : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ frontier Ω := by
    simpa using measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)
  have hβ' : (β : ℝ) < 1 := NNReal.coe_lt_one.2 hβ
  -- The powers `‖x - y‖ ^ (1 - β - m)` have integrals bounded uniformly in the pole `x`.
  obtain ⟨M, hM⟩ := hΩ.exists_lintegral_ball_rpow_le hc (sub_pos.2 hβ')
  set r : ℝ := diam (frontier Ω) + 1
  set A : ℝ := (3 + 2 * (finrank ℝ E + 1 : ℕ) * 3 ^ (finrank ℝ E + 1)) * B
  have hA : 0 ≤ A := by positivity
  have hexp : (2 : ℝ) - (finrank ℝ E + 1 : ℕ) - β = 1 - β - finrank ℝ E := by push_cast; ring
  refine ⟨2 * A.toNNReal * (M * r ^ (1 - β : ℝ)).toNNReal, fun φ hφ ↦ ?_⟩
  have key := holderOnWith_integral_of_eNorm_sub_le (S := frontier Ω) (μ := boundaryMeasure Ω)
    (β := β) (f := fun x y ↦ N x y / ‖x - y‖ ^ (finrank ℝ E + 1) * φ y)
    (g := fun x y ↦ ENNReal.ofReal (‖x - y‖ ^ (1 - β - finrank ℝ E : ℝ)))
    (C := A.toNNReal * (eLpNorm φ ∞ (boundaryMeasure Ω)).toNNReal)
    (M := (M * r ^ (1 - β : ℝ)).toNNReal)
    (fun x hx ↦ ((hNm x hx).mul (by fun_prop : Measurable fun y ↦
      (‖x - y‖ ^ (finrank ℝ E + 1))⁻¹).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    (fun x _ ↦ by fun_prop) (fun x hx x' hx' ↦ ?_) (fun x hx ↦ ?_)
  · convert key using 1
    ring
  · filter_upwards [hae, ae_le_eLpNormEssSup (f := φ)] with y hy hφy
    have h := Real.abs_div_pow_sub_div_pow_le (finrank ℝ E + 1) hB (norm_nonneg _) (norm_nonneg _)
      (by simpa using abs_norm_sub_norm_le (x - y) (x' - y)) (hN x hx y hy)
      (hN x' hx' y hy) (hN' x hx x' hx' y hy) β.coe_nonneg hβ'.le
    rw [hexp] at h
    rw [← sub_mul, eNorm_mul]
    rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable] at hφy
    refine (mul_le_mul' (eNorm_le_mul_edist_rpow_mul_add hA h) hφy).trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hφ.eLpNorm_ne_top]
    ring
  · have hball : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ ball x r := hae.mono fun y hy ↦
      mem_ball.2 ((dist_le_diam_of_mem hc.isBounded hy hx).trans_lt (lt_add_one _))
    rw [← Measure.restrict_eq_self_of_ae_mem hball]
    exact hM x r

namespace Set.IsC2Domain

/-- The double-layer kernel with target point `x`, in terms of the dimension of the boundary. -/
private theorem doubleLayerKernel_eq (ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (x y : WithLp 2 (ℝ × E)) : doubleLayerKernel ν x y =
      (roundSphereVolume (finrank ℝ E))⁻¹ * ⟪ν y, x - y⟫ / ‖x - y‖ ^ (finrank ℝ E + 1) := by
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by simp [Nat.add_comm]
  rw [doubleLayerKernel_eq_inner_div, hdim, Nat.add_sub_cancel]
  field_simp

/-- The kernel of the adjoint double-layer operator with target point `x`, in terms of the dimension
of the boundary. -/
private theorem doubleLayerKernel_swap_eq (ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (x y : WithLp 2 (ℝ × E)) : doubleLayerKernel ν y x =
      (roundSphereVolume (finrank ℝ E))⁻¹ * ⟪ν x, y - x⟫ / ‖x - y‖ ^ (finrank ℝ E + 1) := by
  rw [doubleLayerKernel_eq, norm_sub_rev y x]

/-- **The double-layer operator maps bounded densities to Hölder functions** on a compact `C²`
boundary, of any dimension: for `β < 1` there is a constant `C` such that for every density `φ` that
is essentially bounded for the surface measure, the function
`K φ(x) = ∫ ∂Φ(x - y)/∂ν(y) φ(y) dσ(y)`, the value on the boundary of the integral defining the
double-layer potential, is `β`-Hölder on the boundary with constant `C ‖φ‖_∞`. -/
theorem exists_holderOnWith_doubleLayerPotential_of_memLp (hΩ : Ω.IsC2Domain)
    [CompactSpace (frontier Ω)] {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : WithLp 2 (ℝ × E) → ℝ, MemLp φ ∞ (boundaryMeasure Ω) →
      HolderOnWith (C * (eLpNorm φ ∞ (boundaryMeasure Ω)).toNNReal) β
        (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) (frontier Ω) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier
    (isCompact_iff_compactSpace.2 ‹_›)
  have hω := roundSphereVolume_pos (finrank ℝ E)
  have hν : AEStronglyMeasurable Ω.outerUnitNormal (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact hΩ.continuousOn_outerUnitNormal.aestronglyMeasurable isClosed_frontier.measurableSet
  simp_rw [funext (doubleLayerPotential_def _ _ _), doubleLayerKernel_eq]
  refine exists_holderOnWith_integral_div_norm_pow (hΩ.isLipschitzDomainWith one_pos)
    (B := (roundSphereVolume (finrank ℝ E))⁻¹ * L)
    (fun x _ ↦ (hν.inner
      (by fun_prop : Measurable fun y ↦ x - y).aestronglyMeasurable).const_mul _)
    (fun x hx y hy ↦ ?_) (fun x hx x' hx' y hy ↦ ?_) hβ
  · rw [abs_mul, abs_of_pos (inv_pos.2 hω), mul_assoc, ← neg_sub y x, inner_neg_right, abs_neg,
      norm_neg]
    gcongr
    exact (hL y hy x hx).1
  · -- `N x - N x' = ⟪ν y, x - x'⟫ = ⟪ν x, x - x'⟫ - ⟪ν x - ν y, x - x'⟫`.
    have hsplit : ⟪Ω.outerUnitNormal y, x - y⟫ - ⟪Ω.outerUnitNormal y, x' - y⟫ =
        ⟪Ω.outerUnitNormal x, x - x'⟫ - ⟪Ω.outerUnitNormal x - Ω.outerUnitNormal y, x - x'⟫ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right, inner_sub_left, sub_sub_cancel]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hω), mul_assoc, mul_assoc, hsplit]
    gcongr
    calc _ ≤ L * ‖x - x'‖ ^ 2 + L * ‖x - y‖ * ‖x - x'‖ :=
          (abs_sub _ _).trans (add_le_add (hL x hx x' hx').1
            ((abs_real_inner_le_norm _ _).trans (by gcongr; exact (hL x hx y hy).2)))
      _ = _ := by ring

/-- **The double-layer operator maps continuous densities to Hölder functions** on a compact `C²`
boundary, of any dimension: for `β < 1` there is a constant `C` such that for every continuous
density `φ` the function `K φ(x) = ∫ ∂Φ(x - y)/∂ν(y) φ(y) dσ(y)`, the value on the boundary of
the integral defining the double-layer potential, is `β`-Hölder on the boundary with constant
`C ‖φ‖` (Colton–Kress, Chapter 2). -/
theorem exists_holderOnWith_doubleLayerPotential (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)]
    {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : C(frontier Ω, ℝ), HolderOnWith (C * ‖φ‖₊) β
      (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ.extendZero) (frontier Ω) := by
  obtain ⟨C, hC⟩ := hΩ.exists_holderOnWith_doubleLayerPotential_of_memLp hβ
  refine ⟨C, fun φ ↦ ?_⟩
  have hs : NullMeasurableSet (frontier Ω) (boundaryMeasure Ω) :=
    isClosed_frontier.nullMeasurableSet
  have hle := ENNReal.toNNReal_mono eNorm_ne_top (φ.eLpNorm_top_extendZero_le hs)
  exact (hC _ (φ.memLp_top_extendZero hs)).mono_const (mul_le_mul_right hle C)

/-- **The adjoint double-layer operator maps bounded densities to Hölder functions** on a compact
`C²` boundary, of any dimension: for `β < 1` there is a constant `C` such that for every density `φ`
that is essentially bounded for the surface measure, the function
`K' φ(x) = ∫ ∂Φ(x - y)/∂ν(x) φ(y) dσ(y)` is `β`-Hölder on the boundary with constant
`C ‖φ‖_∞`. -/
theorem exists_holderOnWith_adjointDoubleLayer_of_memLp (hΩ : Ω.IsC2Domain)
    [CompactSpace (frontier Ω)] {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : WithLp 2 (ℝ × E) → ℝ, MemLp φ ∞ (boundaryMeasure Ω) →
      HolderOnWith (C * (eLpNorm φ ∞ (boundaryMeasure Ω)).toNNReal) β
        (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ) (frontier Ω) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier
    (isCompact_iff_compactSpace.2 ‹_›)
  have hω := roundSphereVolume_pos (finrank ℝ E)
  simp_rw [funext (adjointDoubleLayer_def _ _ _), doubleLayerKernel_swap_eq]
  refine exists_holderOnWith_integral_div_norm_pow (hΩ.isLipschitzDomainWith one_pos)
    (B := (roundSphereVolume (finrank ℝ E))⁻¹ * L)
    (fun x _ ↦ (by fun_prop : Measurable fun y ↦ (roundSphereVolume (finrank ℝ E))⁻¹ *
      ⟪Ω.outerUnitNormal x, y - x⟫).aestronglyMeasurable)
    (fun x hx y hy ↦ ?_) (fun x hx x' hx' y _ ↦ ?_) hβ
  · rw [abs_mul, abs_of_pos (inv_pos.2 hω), mul_assoc, ← neg_sub x y, inner_neg_right, abs_neg]
    gcongr
    exact (hL x hx y hy).1
  · -- `N x - N x' = ⟪ν x', x' - x⟫ - ⟪ν x - ν x', x - y⟫`.
    have hsplit : ⟪Ω.outerUnitNormal x, y - x⟫ - ⟪Ω.outerUnitNormal x', y - x'⟫ =
        ⟪Ω.outerUnitNormal x', x' - x⟫ -
          ⟪Ω.outerUnitNormal x - Ω.outerUnitNormal x', x - y⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hω), mul_assoc, mul_assoc, hsplit]
    gcongr
    calc _ ≤ L * ‖x' - x‖ ^ 2 + L * ‖x - x'‖ * ‖x - y‖ :=
          (abs_sub _ _).trans (add_le_add (hL x' hx' x hx).1
            ((abs_real_inner_le_norm _ _).trans (by gcongr; exact (hL x hx x' hx').2)))
      _ = _ := by rw [norm_sub_rev x' x]; ring

/-- **The adjoint double-layer operator maps continuous densities to Hölder functions** on a
compact `C²` boundary, of any dimension: for `β < 1` there is a constant `C` such that for every
continuous density `φ` the function `K' φ(x) = ∫ ∂Φ(x - y)/∂ν(x) φ(y) dσ(y)` is `β`-Hölder on the
boundary with constant `C ‖φ‖` (Colton–Kress, Chapter 2). -/
theorem exists_holderOnWith_adjointDoubleLayer (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)]
    {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : C(frontier Ω, ℝ), HolderOnWith (C * ‖φ‖₊) β
      (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ.extendZero) (frontier Ω) := by
  obtain ⟨C, hC⟩ := hΩ.exists_holderOnWith_adjointDoubleLayer_of_memLp hβ
  refine ⟨C, fun φ ↦ ?_⟩
  have hs : NullMeasurableSet (frontier Ω) (boundaryMeasure Ω) :=
    isClosed_frontier.nullMeasurableSet
  have hle := ENNReal.toNNReal_mono eNorm_ne_top (φ.eLpNorm_top_extendZero_le hs)
  exact (hC _ (φ.memLp_top_extendZero hs)).mono_const (mul_le_mul_right hle C)

end Set.IsC2Domain
