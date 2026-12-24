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
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.Kernel.Holder
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Hölder continuity of the layer potentials

Let `Γ` be the compact boundary of a domain `Ω ⊆ ℝ × E`, of dimension `m = dim E`, with surface
measure `σ`. The layer potentials of the Laplace equation gain almost one order of smoothness: for a
density `φ` that is only bounded, or continuous on `Γ`,

* the single-layer potential `S φ` is `β`-Hölder on the whole space for every `β < 1`, in the plane
  and in space, when `Ω` is a Lipschitz domain;
* the double-layer operator `K φ(x) = ∫ ∂Φ(x - y)/∂ν(y) φ(y) dσ(y)` and its adjoint
  `K' φ(x) = ∫ ∂Φ(x - y)/∂ν(x) φ(y) dσ(y)` are `β`-Hölder on `Γ` for every `β < 1`, when `Ω` is of
  class `C²`.

The Hölder constants are bounded by a constant times the sup norm of `φ`, so the operators are
bounded from the continuous functions to the `β`-Hölder functions. In potential theory this is the
first step of the regularity of the solutions of the boundary integral equations, and it makes the
composition of the hypersingular operator with the single layer meaningful.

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
* `Set.IsLipschitzDomainWith.exists_holderWith_singleLayerPotential`: the single-layer potential of
  a continuous density on a compact Lipschitz boundary, in particular on a `C²` boundary.
* `Set.IsC2Domain.exists_holderOnWith_doubleLayerPotential`,
  `Set.IsC2Domain.exists_holderOnWith_adjointDoubleLayer`: the operators `K` and `K'` on a compact
  `C²` boundary.

## References

* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, Wiley, 1983, Chapter 2.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 7, and Lemma 6.16 for
  the normal estimates.
-/

public section

open MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### The single-layer potential -/

namespace TauCeti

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
  rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA.le,
    ENNReal.ofReal_add (by positivity) (by positivity), edist_dist, edist_dist, edist_dist,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    β.coe_nonneg, ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos hx',
    ENNReal.ofNNReal_toNNReal]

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
  have hMtop : M ≠ ∞ := by
    have hlt : (2 : ℝ≥0∞) ^ (s - α) < 1 :=
      ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (by linarith)
    have h2 : (2 : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofNat_ne_top
    exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h2) (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt).ne')⟩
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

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
  obtain ⟨C, hC⟩ := exists_holderWith_singleLayerPotential_of_measure_closedBall_le (by omega)
    (boundaryMeasure_compl_frontier Ω) hβ hβ1.le hα hR hball
  refine ⟨C, fun φ ↦ ?_⟩
  have hm : AEStronglyMeasurable φ.extendZero (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact φ.continuousOn_extendZero.aestronglyMeasurable isClosed_frontier.measurableSet
  have hφ : ∀ᵐ y ∂boundaryMeasure Ω, ‖φ.extendZero y‖ ≤ ‖φ‖ := .of_forall φ.norm_extendZero_le
  refine (hC _ (memLp_top_of_bound hm ‖φ‖ hφ)).mono (mul_le_mul_right ?_ C)
  have h : eLpNorm φ.extendZero ∞ (boundaryMeasure Ω) ≤ ‖φ‖ₑ := by
    simpa using eLpNorm_le_of_ae_bound (p := ∞) hm hφ
  exact ENNReal.toNNReal_mono eNorm_ne_top h

/-! ### The double-layer operator and its adjoint -/

/-- `c² / cⁿ` as a real power. -/
private theorem rpow_mul_sq_div_pow {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    c ^ t * (c ^ 2 / c ^ n) = c ^ (2 - n + t) := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_natCast c n, ← Real.rpow_sub hc, ← Real.rpow_add hc]
  push_cast
  ring_nf

/-- A quotient `N / c ^ n` with `|N| ≤ L c²`, at distance `c ≤ 3 ρ` from the pole. -/
private theorem abs_div_pow_le_of_le_three_mul (n : ℕ) {L c ρ N β : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hcρ : c ≤ 3 * ρ) (hN : |N| ≤ L * c ^ 2) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    |N / c ^ n| ≤ 3 * L * ρ ^ β * c ^ (2 - n - β) := by
  have hρ : 0 ≤ ρ := by linarith
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : N = 0 := by simpa using hN
    simp only [zero_div, abs_zero]
    positivity
  have h3 : c ^ β ≤ 3 * ρ ^ β :=
    calc c ^ β ≤ (3 * ρ) ^ β := by gcongr
      _ = 3 ^ β * ρ ^ β := Real.mul_rpow (by norm_num) hρ
      _ ≤ 3 * ρ ^ β := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) hβ1
  calc |N / c ^ n| ≤ L * c ^ 2 / c ^ n := by
        rw [abs_div, abs_of_pos (pow_pos hc n)]
        gcongr
    _ = L * c ^ β * c ^ (2 - n - β) := by
        rw [sub_eq_add_neg _ β, ← rpow_mul_sq_div_pow hc, ← mul_assoc, mul_assoc L,
          ← Real.rpow_add hc]
        simp [mul_div_assoc]
    _ ≤ L * (3 * ρ ^ β) * c ^ (2 - n - β) := by gcongr
    _ = _ := by ring

/-- The increment of a quotient `N / a ^ n` far from the pole, where `2 ρ ≤ a`, is `O(ρ a / a ^ n)`
if `|N'| ≤ L b²` and `|N - N'| ≤ L ρ (a + ρ)`. -/
private theorem abs_div_pow_sub_div_pow_le_of_two_mul_le (n : ℕ) {L a b ρ N N' : ℝ}
    (hab : |a - b| ≤ ρ) (hfar : 2 * ρ ≤ a) (hN' : |N'| ≤ L * b ^ 2)
    (hd : |N - N'| ≤ L * ρ * (a + ρ)) :
    |N / a ^ n - N' / b ^ n| ≤ (3 / 2 + 3 / 2 * n * 3 ^ n) * L * (ρ * a / a ^ n) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hab
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  rcases (by linarith : 0 ≤ a).eq_or_lt with rfl | ha
  · -- `a = 0` forces `ρ = b = N' = N = 0`.
    obtain rfl : ρ = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    obtain rfl : N' = 0 := by simpa using hN'
    obtain rfl : N = 0 := by simpa using hd
    simp
  have hb : 0 < b := by linarith
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hN') (by positivity)
  have h1 : |(N - N') / a ^ n| ≤ L * (3 / 2) * (ρ * a / a ^ n) := by
    rw [abs_div, abs_of_pos (pow_pos ha n), ← mul_div_assoc]
    gcongr
    calc |N - N'| ≤ L * ρ * (a + ρ) := hd
      _ ≤ L * ρ * (3 / 2 * a) := by gcongr; linarith
      _ = _ := by ring
  have h2 : |b ^ n - a ^ n| ≤ ρ * n * (3 / 2 * a) ^ (n - 1) := by
    refine (abs_pow_sub_pow_le b a n).trans ?_
    rw [abs_sub_comm, abs_of_pos hb, abs_of_pos ha]
    gcongr
    exact max_le (by linarith) (by linarith)
  have h3 : |N' * (b ^ n - a ^ n) / (a ^ n * b ^ n)| ≤
      L * (3 / 2 * n * 3 ^ n) * (ρ * a / a ^ n) := by
    have hbn : (a / 2) ^ n ≤ b ^ n := by gcongr; linarith
    calc |N' * (b ^ n - a ^ n) / (a ^ n * b ^ n)|
        = |N'| * |b ^ n - a ^ n| / (a ^ n * b ^ n) := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < a ^ n * b ^ n)]
      _ ≤ L * (3 / 2 * a) ^ 2 * (ρ * n * (3 / 2 * a) ^ (n - 1)) / (a ^ n * (a / 2) ^ n) := by
          gcongr
          exact hN'.trans (by gcongr; linarith)
      _ = _ := by
          rcases n with - | k
          · simp
          have h32 : (3 : ℝ) ^ k = (3 / 2) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
          simp only [Nat.add_sub_cancel, mul_pow, div_pow, pow_succ] at h32 ⊢
          field_simp
  calc |N / a ^ n - N' / b ^ n|
      = |(N - N') / a ^ n + N' * (b ^ n - a ^ n) / (a ^ n * b ^ n)| := by
        congr 1
        field_simp
        ring
    _ ≤ L * (3 / 2) * (ρ * a / a ^ n) + L * (3 / 2 * n * 3 ^ n) * (ρ * a / a ^ n) :=
        (abs_add_le _ _).trans (add_le_add h1 h3)
    _ = _ := by ring

/-- The increments of a quotient `N / a ^ n` whose numerator vanishes to second order: if
`|N| ≤ L a²`, `|N'| ≤ L b²` and `|N - N'| ≤ L ρ (a + ρ)`, where `|a - b| ≤ ρ`, then
`|N / a ^ n - N' / b ^ n|` is at most a constant times `L ρ^β (a^(2 - n - β) + b^(2 - n - β))`. -/
private theorem abs_div_pow_sub_div_pow_le (n : ℕ) {L a b ρ N N' β : ℝ} (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : |a - b| ≤ ρ) (hN : |N| ≤ L * a ^ 2) (hN' : |N'| ≤ L * b ^ 2)
    (hd : |N - N'| ≤ L * ρ * (a + ρ)) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    |N / a ^ n - N' / b ^ n| ≤
      (3 + 2 * n * 3 ^ n) * L * ρ ^ β * (a ^ (2 - n - β) + b ^ (2 - n - β)) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hab
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  rcases lt_or_ge a (2 * ρ) with hnear | hfar
  · -- Near the pole each of the two quotients is bounded separately.
    calc |N / a ^ n - N' / b ^ n| ≤ |N / a ^ n| + |N' / b ^ n| := abs_sub _ _
      _ ≤ 3 * L * ρ ^ β * a ^ (2 - n - β) + 3 * L * ρ ^ β * b ^ (2 - n - β) :=
          add_le_add (abs_div_pow_le_of_le_three_mul n hL ha (by linarith) hN hβ hβ1)
            (abs_div_pow_le_of_le_three_mul n hL hb (by linarith) hN' hβ hβ1)
      _ = 3 * L * ρ ^ β * (a ^ (2 - n - β) + b ^ (2 - n - β)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  rcases ha.eq_or_lt with rfl | ha
  · -- `a = 0` forces `b = 0` and `N = N' = 0`.
    obtain rfl : b = 0 := by linarith
    obtain rfl : N = 0 := by simpa using hN
    obtain rfl : N' = 0 := by simpa using hN'
    simp only [zero_div, sub_zero, abs_zero]
    positivity
  have h : ρ * a / a ^ n ≤ ρ ^ β * a ^ (2 - n - β) :=
    calc ρ * a / a ^ n = ρ ^ β * ρ ^ (1 - β) * a / a ^ n := by
          rw [← Real.rpow_add_of_nonneg hρ hβ (sub_nonneg.2 hβ1), add_sub_cancel, Real.rpow_one]
      _ ≤ ρ ^ β * a ^ (1 - β) * a / a ^ n := by gcongr; linarith
      _ = ρ ^ β * (a ^ (-β) * (a ^ 2 / a ^ n)) := by
          rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
          ring
      _ = _ := by rw [rpow_mul_sq_div_pow ha, ← sub_eq_add_neg]
  calc |N / a ^ n - N' / b ^ n| ≤ (3 / 2 + 3 / 2 * n * 3 ^ n) * L * (ρ * a / a ^ n) :=
        abs_div_pow_sub_div_pow_le_of_two_mul_le n hab hfar hN' hd
    _ ≤ (3 + 2 * n * 3 ^ n) * L * (ρ ^ β * (a ^ (2 - n - β) + b ^ (2 - n - β))) := by
        gcongr
        · norm_num
        · norm_num
        · exact h.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    _ = _ := by ring

/-- **Kernels whose numerator vanishes to second order** on a compact Lipschitz boundary of
dimension `m`: if `|N x y| ≤ B ‖x - y‖²` and
`|N x y - N x' y| ≤ B ‖x - x'‖ (‖x - y‖ + ‖x - x'‖)` on the boundary, then the integral operator
with kernel `N x y / ‖x - y‖^(m + 1)` maps continuous densities to `β`-Hölder functions, for every
`β < 1`. -/
private theorem exists_holderOnWith_integral_div_norm_pow {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) [CompactSpace (frontier Ω)]
    {N : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) → ℝ} {B : ℝ}
    (hNm : ∀ x ∈ frontier Ω, AEStronglyMeasurable (N x) (boundaryMeasure Ω))
    (hN : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |N x y| ≤ B * ‖x - y‖ ^ 2)
    (hN' : ∀ x ∈ frontier Ω, ∀ x' ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |N x y - N x' y| ≤ B * ‖x - x'‖ * (‖x - y‖ + ‖x - x'‖)) {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : C(frontier Ω, ℝ), HolderOnWith (C * ‖φ‖₊) β
      (fun x ↦ ∫ y, N x y / ‖x - y‖ ^ (finrank ℝ E + 1) * φ.extendZero y ∂boundaryMeasure Ω)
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
  refine ⟨2 * A.toNNReal * (M * r ^ (1 - β : ℝ)).toNNReal, fun φ ↦ ?_⟩
  have hφ : AEStronglyMeasurable φ.extendZero (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact φ.continuousOn_extendZero.aestronglyMeasurable isClosed_frontier.measurableSet
  have key := holderOnWith_integral_of_eNorm_sub_le (S := frontier Ω) (μ := boundaryMeasure Ω)
    (β := β) (f := fun x y ↦ N x y / ‖x - y‖ ^ (finrank ℝ E + 1) * φ.extendZero y)
    (g := fun x y ↦ ENNReal.ofReal (‖x - y‖ ^ (1 - β - finrank ℝ E : ℝ)))
    (C := A.toNNReal * ‖φ‖₊) (M := (M * r ^ (1 - β : ℝ)).toNNReal)
    (fun x hx ↦ ((hNm x hx).mul (by fun_prop : Measurable fun y ↦
      (‖x - y‖ ^ (finrank ℝ E + 1))⁻¹).aestronglyMeasurable).mul hφ)
    (fun x _ ↦ by fun_prop) (fun x hx x' hx' ↦ ?_) (fun x hx ↦ ?_)
  · convert key using 1
    ring
  · filter_upwards [hae] with y hy
    have h := abs_div_pow_sub_div_pow_le (finrank ℝ E + 1) hB (norm_nonneg _) (norm_nonneg _)
      (by simpa using abs_norm_sub_norm_le (x - y) (x' - y)) (hN x hx y hy)
      (hN x' hx' y hy) (hN' x hx x' hx' y hy) β.coe_nonneg hβ'.le
    rw [hexp] at h
    rw [← sub_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs]
    have hφy : ‖φ.extendZero y‖ₑ ≤ (‖φ‖₊ : ℝ≥0∞) := eNorm_le_iff_norm_le.2 (φ.norm_extendZero_le y)
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h) hφy).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_add (by positivity) (by positivity), edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg, ENNReal.coe_mul,
      ENNReal.ofNNReal_toNNReal]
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

/-- **The double-layer operator maps continuous densities to Hölder functions** on a compact `C²`
boundary, of any dimension: for `β < 1` there is a constant `C` such that for every continuous
density `φ` the function `K φ(x) = ∫ ∂Φ(x - y)/∂ν(y) φ(y) dσ(y)`, the value on the boundary of
the integral defining the double-layer potential, is `β`-Hölder on the boundary with constant
`C ‖φ‖` (Colton–Kress, Chapter 2). -/
theorem exists_holderOnWith_doubleLayerPotential (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)]
    {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : C(frontier Ω, ℝ), HolderOnWith (C * ‖φ‖₊) β
      (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ.extendZero) (frontier Ω) := by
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

/-- **The adjoint double-layer operator maps continuous densities to Hölder functions** on a
compact `C²` boundary, of any dimension: for `β < 1` there is a constant `C` such that for every
continuous density `φ` the function `K' φ(x) = ∫ ∂Φ(x - y)/∂ν(x) φ(y) dσ(y)` is `β`-Hölder on the
boundary with constant `C ‖φ‖` (Colton–Kress, Chapter 2). -/
theorem exists_holderOnWith_adjointDoubleLayer (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)]
    {β : ℝ≥0} (hβ : β < 1) :
    ∃ C : ℝ≥0, ∀ φ : C(frontier Ω, ℝ), HolderOnWith (C * ‖φ‖₊) β
      (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ.extendZero) (frontier Ω) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier
    (isCompact_iff_compactSpace.2 ‹_›)
  have hω := roundSphereVolume_pos (finrank ℝ E)
  simp_rw [funext (adjointDoubleLayer_def _ _ _), doubleLayerKernel_eq, norm_sub_rev _ (_ : _)]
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

end Set.IsC2Domain
