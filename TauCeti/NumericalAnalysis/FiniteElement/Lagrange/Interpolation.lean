/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.BrambleHilbert
public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Evaluation
public import TauCeti.Analysis.Sobolev.Wkp.Polynomial
public import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Lagrange interpolation error on shape-regular cells

Let `K` be a `d`-simplex of `ℝᵈ` with diameter `h_K` and inscribed-ball diameter `ρ_K`, and let
`h_K ≤ σ ρ_K`. For `1 ≤ k`, `r ≤ k + 1`, `m ≤ r` and `d < r p` (or `p = 1` and `d ≤ r`), this
file proves the local error estimate of Lagrange interpolation of degree `k`
(`TauCeti.exists_lagrangeInterpolation_error_le`): if `u ∈ W^{r,p}(int K)` is represented by a
function `f` continuous on the closed cell and `q` is the Lagrange interpolant of `f`, then
`f - q` is represented by some `e ∈ W^{r,p}(int K)` with

`|e|_{m,p} ≤ C h_K ^ (r - m) |u|_{r,p}`,

where `C` depends only on `d, k, r, m, p` and `σ`. On a mesh whose cells all satisfy
`h_K ≤ σ ρ_K`, a function of the Lagrange space agreeing with `f` at the global nodes is the
local interpolant on every cell, so the same bound holds cell by cell with one constant
(`TauCeti.exists_globalInterpolation_error_le`). These are the interpolation estimates from
which convergence rates of the finite element method follow.

The estimate is proved on the cell itself. The open cell is star-shaped with respect to its
inscribed ball, of radius `ρ_K / 2`, so its chunkiness is at most `2σ`, and the Bramble–Hilbert
lemma `TauCeti.Wkp.exists_bramble_hilbert` gives a polynomial `q_b` of degree `r - 1 ≤ k` with
`|u - q_b|_{j,p} ≤ C h_K ^ (r - j) |u|_{r,p}`. Interpolation reproduces `q_b`, so the error is
`(u - q_b) - (q - q_b)`. The pointwise bound for continuous representatives on the closure
(`TauCeti.Wkp.exists_abs_le_sum_seminorm_of_mem_closure`) bounds the nodal values of
`q - q_b` by `C h_K ^ (r - d/p) |u|_{r,p}`, and a polynomial with nodal values at most `B` has
`|v|_{m,p} ≤ C h_K ^ (d/p - m) B` (`TauCeti.exists_seminorm_le_of_forall_abs_node_le`), by the
bound `k ^ k` on the Lagrange basis functions (`Affine.Simplex.abs_lagrangeBasis_le`) and the
local inverse estimate `TauCeti.exists_inverse_estimate` from `L^∞`.

## Main results

* `TauCeti.exists_bramble_hilbert_of_cellDiam_le`: the Bramble–Hilbert lemma on shape-regular
  cells, for every order up to the top one.
* `TauCeti.exists_abs_le_sum_seminorm_of_mem_closedInterior`: a uniform bound for continuous
  representatives on the closed shape-regular cell.
* `TauCeti.exists_lpNorm_iteratedFDeriv_le_of_forall_abs_node_le`: the `Lᵖ` norms of the
  derivatives of a polynomial on a shape-regular cell are bounded by its values at the Lagrange
  nodes.
* `TauCeti.exists_seminorm_le_of_forall_abs_node_le`: the Sobolev seminorms of a polynomial on a
  shape-regular cell are bounded by its values at the Lagrange nodes.
* `TauCeti.exists_lpNorm_gradient_affine_le`: `‖∇A‖_{L^d(K)}` of an affine function `A` is bounded
  by the largest value of `|A - c|` at the vertices, for any constant `c`.
* `TauCeti.exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le`: the scaled
  `W^{1,p}` norm `‖w‖_{Lᵖ} + h_K ‖∇w‖_{Lᵖ}` of such a polynomial, from the seminorms of orders
  `0` and `1`.
* `TauCeti.exists_lagrangeInterpolation_error_le`: the local interpolation error estimate.
* `TauCeti.exists_globalInterpolation_error_le`: the interpolation error on a shape-regular mesh,
  cell by cell.
* `TauCeti.exists_globalInterpolation_norm_value_add_mul_norm_gradient_le`: the same error in the
  scaled `W^{1,p}` norm of a cell, for the Sobolev version of the interpolant.
* `TauCeti.exists_polynomial_norm_sub_le`: a function in `W^{s+1,p}` of a bounded open set is
  approximated on a shape-regular cell in that set by a polynomial of degree at most `s`, in the
  scaled `W^{1,p}` norm and, in the Sobolev range, pointwise on the closed cell for a continuous
  representative.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 11.13 and Corollary 19.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (4.4.20).
-/

public section

open Metric Set MeasureTheory Affine TopologicalSpace
open scoped ENNReal Gradient

namespace TauCeti

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- **Derivatives of polynomials with bounded nodal values** on shape-regular cells. Let
`0 ≤ p ≤ ∞`. For every real `σ` there is `C ≥ 0` such that on every `d`-simplex `K` of `ℝᵈ` with
`h_K ≤ σ ρ_K`, every polynomial `q` of degree at most `k` whose values at the Lagrange nodes of
degree `k` are at most `B` in absolute value satisfies `‖Dᵐ q‖_{Lᵖ(K)} ≤ C h_K ^ (d/p - m) B`. -/
theorem exists_lpNorm_iteratedFDeriv_le_of_forall_abs_node_le (σ : ℝ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ},
        q ∈ polynomialsDegLE (Fin d) k → ∀ {B : ℝ}, (∀ α, |q (K.node k α)| ≤ B) →
          lpNorm (iteratedFDeriv ℝ m q) p (volume.restrict K.closedInterior) ≤
            C * K.cellDiam ^ ((d : ℝ) / p.toReal - m) * B := by
  obtain ⟨C₀, hC₀, hC₀K⟩ := exists_inverse_estimate (d := d) k (Nat.zero_le m) (p := ⊤) (q := ⊤)
    le_top le_top σ
  obtain ⟨C₁, hC₁, hsize⟩ := Simplex.exists_cellSize_le_and_cellDiam_le d σ
  set N : ℝ := Fintype.card (LatticeIndex d k) * (k : ℝ) ^ k
  refine ⟨C₀ * N * C₁ ^ ((d : ℝ) / p.toReal), by positivity, fun K hK q hq B hB ↦ ?_⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary _))
  have hh := K.cellDiam_pos
  have hcont (j : ℕ) : Continuous (iteratedFDeriv ℝ j q) :=
    (contDiff_of_mem_polynomialsDegLE hq).continuous_iteratedFDeriv le_top
  -- On the closed cell, `q = ∑_α q(a_α) θ_α` is bounded by `N B`.
  have hinf : eLpNorm (iteratedFDeriv ℝ 0 q) ⊤ (volume.restrict K.closedInterior) ≤
      ENNReal.ofReal (N * B) := by
    rw [eLpNorm_exponent_top (hcont 0).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_iff' K.isClosed_closedInterior.measurableSet).2 (.of_forall fun x hx ↦ ?_))
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact K.abs_le_of_forall_abs_node_le hq hB hx
  -- The volume of the cell contributes `|K| ^ (1/p) ≤ (C₁ h_K) ^ (d/p)`.
  have hvol : volume K.closedInterior ^ (1 / p.toReal) ≤
      ENNReal.ofReal ((C₁ * K.cellDiam) ^ ((d : ℝ) / p.toReal)) := by
    rw [← ofReal_measureReal K.isCompact_closedInterior.measure_lt_top.ne, ← K.cellSize_pow,
      ENNReal.ofReal_rpow_of_nonneg (by positivity [K.cellSize_nonneg]) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul K.cellSize_nonneg, mul_one_div]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow K.cellSize_nonneg (hsize K).1 (by positivity))
  have hm := hC₀K K hK q hq
  simp only [sub_self, mul_zero, add_zero, Nat.cast_zero, zero_sub] at hm
  rw [← toReal_eLpNorm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc eLpNorm (iteratedFDeriv ℝ m q) p (volume.restrict K.closedInterior)
      ≤ eLpNorm (iteratedFDeriv ℝ m q) ⊤ (volume.restrict K.closedInterior) *
          volume K.closedInterior ^ (1 / p.toReal) := by
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K.closedInterior)
          (le_top : p ≤ ⊤) (hcont m).aestronglyMeasurable
    _ ≤ ENNReal.ofReal (C₀ * K.cellDiam ^ (-(m : ℝ))) * ENNReal.ofReal (N * B) *
          ENNReal.ofReal ((C₁ * K.cellDiam) ^ ((d : ℝ) / p.toReal)) := by
        gcongr
        exact hm.trans (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow hC₁ hh.le, sub_eq_add_neg, Real.rpow_add hh]
        ring_nf

/-- **Stability of polynomials with bounded nodal values** on shape-regular cells. Let `m ≤ r`
and `1 ≤ p ≤ ∞`. For every real `σ` there is `C ≥ 0` such that for every `d`-simplex `K`
of `ℝᵈ` with `h_K ≤ σ ρ_K`, every `v ∈ W^{r,p}(int K)` represented by a polynomial `q` of degree
at most `k` whose values at the Lagrange nodes of degree `k` are at most `B` in absolute value
satisfies `|v|_{m,p} ≤ C h_K ^ (d/p - m) B`. -/
theorem exists_seminorm_le_of_forall_abs_node_le (σ : ℝ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ {r : ℕ} (hm : m ≤ r) (v : Wkp volume K.cellOpen p r)
        {q : EuclideanSpace ℝ (Fin d) → ℝ}, q ∈ polynomialsDegLE (Fin d) k →
        ⇑(Wkp.value r v) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] q →
        ∀ {B : ℝ}, (∀ α, |q (K.node k α)| ≤ B) →
          Wkp.seminorm r m hm v ≤ C * K.cellDiam ^ ((d : ℝ) / p.toReal - m) * B := by
  obtain ⟨C, hC, hCK⟩ :=
    exists_lpNorm_iteratedFDeriv_le_of_forall_abs_node_le (d := d) (p := p) σ k m
  refine ⟨C, hC, fun K hK r hm v q hq hv B hB ↦ ?_⟩
  rw [Wkp.seminorm_eq_lpNorm_of_contDiffOn hm v (contDiff_of_mem_polynomialsDegLE hq).contDiffOn
    hv, K.coe_cellOpen, ← K.convex_closedInterior.restrict_eq_restrict_interior]
  exact hCK K hK hq hB

/-- **Inverse estimate for affine functions.** The gradient of an affine function in `L^d` of a
simplex `K` with `h_K ≤ σ ρ_K` is bounded by the largest deviation of its values at the vertices
from any constant `m`, with a constant depending only on `d` and `σ`. This is the case of degree
and order one of `TauCeti.exists_lpNorm_iteratedFDeriv_le_of_forall_abs_node_le`. -/
theorem exists_lpNorm_gradient_affine_le (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d, K.cellDiam ≤ σ * K.cellInball →
      ∀ (A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (m B : ℝ), (∀ j, |A (K.points j) - m| ≤ B) →
        lpNorm (∇ A) d (volume.restrict K.closedInterior) ≤ C * B := by
  obtain ⟨C, hC, hCK⟩ :=
    exists_lpNorm_iteratedFDeriv_le_of_forall_abs_node_le (d := d) (p := d) σ 1 1
  refine ⟨C, hC, fun K hK A m B hB ↦ ?_⟩
  have hq : (fun x ↦ A x - m) ∈ polynomialsDegLE (Fin d) 1 :=
    sub_mem A.coe_mem_polynomialsDegLE (const_mem_polynomialsDegLE _ 1 m)
  have h := hCK K hK hq (B := B) fun α ↦ by
    obtain ⟨j, hj⟩ := K.range_node_one ▸ mem_range_self α
    exact hj ▸ hB j
  have hgrad : ∇ A = ∇ (fun x ↦ A x - m) := by
    ext1 x
    rw [gradient, gradient, fderiv_sub_const]
  rw [ENNReal.toReal_natCast, div_self (NeZero.ne (d : ℝ)), Nat.cast_one, sub_self,
    Real.rpow_zero, mul_one] at h
  rwa [hgrad, ← toReal_eLpNorm, eLpNorm_gradient_eq_eLpNorm_iteratedFDeriv_one, toReal_eLpNorm]

/-- **First-order stability of polynomials with bounded nodal values** on shape-regular cells.
Let `1 ≤ p ≤ ∞`. For every real `σ` there is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ`
with `h_K ≤ σ ρ_K`, every `w ∈ W^{1,p}(int K)` represented by a polynomial `q` of degree at most
`k` whose values at the Lagrange nodes of degree `k` are at most `B` in absolute value satisfies
`‖w‖_{Lᵖ} + h_K ‖∇w‖_{Lᵖ} ≤ C h_K ^ (d/p) B`. This is
`TauCeti.exists_seminorm_le_of_forall_abs_node_le` at orders `0` and `1`. -/
theorem exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (w : W1p volume K.cellOpen p)
        {q : EuclideanSpace ℝ (Fin d) → ℝ}, q ∈ polynomialsDegLE (Fin d) k →
        ⇑(W1p.value w) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] q →
        ∀ {B : ℝ}, (∀ α, |q (K.node k α)| ≤ B) →
          ‖W1p.value w‖ + K.cellDiam * ‖W1p.gradient w‖ ≤
            C * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
  obtain ⟨C₀, hC₀, hC₀K⟩ := exists_seminorm_le_of_forall_abs_node_le (d := d) (p := p) σ k 0
  obtain ⟨C₁, hC₁, hC₁K⟩ := exists_seminorm_le_of_forall_abs_node_le (d := d) (p := p) σ k 1
  refine ⟨C₀ + C₁, by positivity, fun K hK w q hq hw B hB ↦ ?_⟩
  have hh : 0 < K.cellDiam := K.cellDiam_pos
  -- `w` as an element of `W^{1,p}` in the arbitrary-order construction.
  let v : Wkp volume K.cellOpen p 1 := w
  have hv : ⇑(Wkp.value 1 v) =ᵐ[volume.restrict
      (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] q := by rw [Wkp.value_one]; exact hw
  -- The `Lᵖ` norm of the value is the order-zero seminorm.
  have hvalue : ‖W1p.value w‖ ≤ C₀ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
    have h := hC₀K K hK (Nat.zero_le 1) v hq hv hB
    rwa [Wkp.seminorm_zero_apply, Wkp.value_one, Nat.cast_zero, sub_zero] at h
  -- The `Lᵖ` norm of the weak gradient is the order-one seminorm.
  have hgrad : K.cellDiam * ‖W1p.gradient w‖ ≤ C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
    have h := hC₁K K hK le_rfl v hq hv hB
    rw [Wkp.seminorm_one_apply 0, Wkp.firstOrder_zero, Nat.cast_one] at h
    calc K.cellDiam * ‖W1p.gradient w‖
        ≤ K.cellDiam * (C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal - 1) * B) :=
          mul_le_mul_of_nonneg_left h hh.le
      _ = C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
          rw [Real.rpow_sub_one hh.ne']
          field_simp
  calc ‖W1p.value w‖ + K.cellDiam * ‖W1p.gradient w‖
      ≤ C₀ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B +
          C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := add_le_add hvalue hgrad
    _ = _ := by ring

/-- **Uniform pointwise bound on the closed cell** for continuous representatives. Let
`1 ≤ p ≤ ∞` and `d < r p`, or `p = 1` and `d ≤ r`. For every real `σ` there is `C ≥ 0` such that
for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every `w ∈ W^{r,p}(int K)` represented
by a function `g` continuous on the closed cell, every point `x` of the closed cell satisfies
`|g x| ≤ C ∑_{j ≤ r} h_K ^ (j - d/p) |w|_{j,p}`. -/
theorem exists_abs_le_sum_seminorm_of_mem_closedInterior (σ : ℝ) (r : ℕ)
    (hsob : (d : ℝ≥0∞) < r * p ∨ (p = 1 ∧ d ≤ r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (w : Wkp volume K.cellOpen p r)
        {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContinuousOn g K.closedInterior →
        ⇑(Wkp.value r w) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] g →
        ∀ x ∈ K.closedInterior, |g x| ≤ C * ∑ j : Fin (r + 1),
          K.cellDiam ^ ((j : ℝ) - d / p.toReal) * Wkp.seminorm r j j.is_le w := by
  obtain ⟨C, hC₀, hC⟩ := Wkp.exists_abs_le_sum_seminorm_of_mem_closure
    (volume : Measure (EuclideanSpace ℝ (Fin d))) r p (2 * σ)
    (by simpa only [Fintype.card_fin] using hsob)
  refine ⟨C, hC₀, fun K hK w g hg hw x hx ↦ ?_⟩
  have hspan := K.affineSpan_eq_top finrank_euclideanSpace_fin
  rw [← K.closure_cellOpen (K.cellOpen_nonempty hspan)] at hx hg
  have h := hC K.cellOpen K.incenter K.inradius
    (by simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior) K.inradius_pos
    (fun z hz ↦ K.convex_cellOpen.starConvex (K.ball_subset_cellOpen hspan hz))
    (K.diam_cellOpen_le_two_mul_inradius hK) w hg hw x hx
  rwa [K.diam_cellOpen (K.cellOpen_nonempty hspan), Fintype.card_fin] at h

/-- **The Bramble–Hilbert lemma on shape-regular cells**, for every order up to the top one. Let
`1 ≤ p ≤ ∞`. For every real `σ` and every `s` there is `C ≥ 0` such that for every `d`-simplex
`K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every `u ∈ W^{s+1,p}(int K)`, some polynomial `q_b` of degree
at most `s` makes `u - q_b` represented by some `w ∈ W^{s+1,p}(int K)` with
`|w|_{j,p} ≤ C h_K ^ (s + 1 - j) |u|_{s+1,p}` for every `j ≤ s + 1`. -/
theorem exists_bramble_hilbert_of_cellDiam_le (σ : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ u : Wkp volume K.cellOpen p (s + 1),
        ∃ qb ∈ polynomialsDegLE (Fin d) s, ∃ w : Wkp volume K.cellOpen p (s + 1),
          ⇑(Wkp.value (s + 1) w) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))]
            (fun x ↦ Wkp.value (s + 1) u x - qb x) ∧
          ∀ (j : ℕ) (hj : j ≤ s + 1), Wkp.seminorm (s + 1) j hj w ≤
            C * K.cellDiam ^ (s + 1 - j) * Wkp.seminorm (s + 1) (s + 1) le_rfl u := by
  obtain ⟨C, hC₀, hC⟩ := Wkp.exists_bramble_hilbert (μ := volume) (p := p) (ι := Fin d) s (2 * σ)
  refine ⟨C, hC₀, fun K hK u ↦ ?_⟩
  have hspan := K.affineSpan_eq_top finrank_euclideanSpace_fin
  rw [← K.diam_cellOpen (K.cellOpen_nonempty hspan)]
  exact hC K.cellOpen K.incenter K.inradius
    (by simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior) K.inradius_pos
    (fun z hz ↦ K.convex_cellOpen.starConvex (K.ball_subset_cellOpen hspan hz))
    (K.diam_cellOpen_le_two_mul_inradius hK) u

/-- Summing the diameter-weighted bounds `h ^ (j - a) c_j` with `c_j ≤ C h ^ (s + 1 - j) t` over
`j ≤ s + 1` gives `(s + 2) C h ^ (s + 1 - a) t`. -/
private theorem sum_rpow_mul_le {h C t a : ℝ} (hh : 0 < h) {s : ℕ} {c : Fin (s + 2) → ℝ}
    (hc : ∀ j : Fin (s + 2), c j ≤ C * h ^ (s + 1 - (j : ℕ)) * t) :
    ∑ j : Fin (s + 2), h ^ ((j : ℝ) - a) * c j ≤ (s + 2) * C * h ^ ((s + 1 : ℝ) - a) * t := by
  calc _ ≤ ∑ _j : Fin (s + 2), C * h ^ ((s + 1 : ℝ) - a) * t :=
        Finset.sum_le_sum fun j _ ↦ by
          refine (mul_le_mul_of_nonneg_left (hc j) (Real.rpow_nonneg hh.le _)).trans_eq ?_
          have hpow : h ^ ((j : ℝ) - a) * h ^ (s + 1 - (j : ℕ)) = h ^ ((s + 1 : ℝ) - a) := by
            rw [Real.pow_sub_eq_rpow_sub _ j.is_le, Nat.cast_add_one, Real.rpow_sub_mul_rpow_sub hh]
          rw [← hpow]
          ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- **Local interpolation error** of Lagrange interpolation on shape-regular cells. Let `1 ≤ k`,
`r ≤ k + 1`, `m ≤ r`, `1 ≤ p ≤ ∞`, and let `d < r p`, or `p = 1` and `d ≤ r`. For every real `σ`
there is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`, every
`u ∈ W^{r,p}(int K)` represented by a function `f` continuous on the closed cell, and every
Lagrange interpolant `q` of degree `k` of `f` on `K`, the error `f - q` is represented by some
`e ∈ W^{r,p}(int K)` with `|e|_{m,p} ≤ C h_K ^ (r - m) |u|_{r,p}`. -/
theorem exists_lagrangeInterpolation_error_le (σ : ℝ) {k r m : ℕ} (hk : 1 ≤ k) (hrk : r ≤ k + 1)
    (hm : m ≤ r) (hsob : (d : ℝ≥0∞) < r * p ∨ (p = 1 ∧ d ≤ r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ (u : Wkp volume K.cellOpen p r) (f q : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f K.closedInterior →
        ⇑(Wkp.value r u) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f →
        K.IsLagrangeInterpolant k f q →
        ∃ e : Wkp volume K.cellOpen p r,
          ⇑(Wkp.value r e) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))]
            f - q ∧
          Wkp.seminorm r m hm e ≤ C * K.cellDiam ^ (r - m) * Wkp.seminorm r r le_rfl u := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := Nat.exists_eq_add_one.2 <| by
    rcases hsob with h | ⟨-, h⟩
    · by_contra! h0
      simp [Nat.le_zero.1 h0] at h
    · exact (Nat.pos_of_neZero d).trans_le h
  obtain ⟨C₁, hC₁, hC₁K⟩ := exists_bramble_hilbert_of_cellDiam_le (d := d) (p := p) σ s
  obtain ⟨C₂, hC₂, hC₂K⟩ := exists_abs_le_sum_seminorm_of_mem_closedInterior σ (s + 1) hsob
  obtain ⟨C₃, hC₃, hC₃K⟩ := exists_seminorm_le_of_forall_abs_node_le (d := d) (p := p) σ k m
  refine ⟨C₁ + C₃ * (C₂ * ((s + 2) * C₁)), by positivity, fun K hK u f q hf hu hq ↦ ?_⟩
  obtain ⟨hqk, hqn⟩ := K.isLagrangeInterpolant_iff.1 hq
  have hb : Bornology.IsBounded (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior
  have hh : 0 < K.cellDiam := K.cellDiam_pos
  set h := K.cellDiam
  set t := Wkp.seminorm (s + 1) (s + 1) le_rfl u
  -- The Bramble–Hilbert polynomial `q_b` of degree `s ≤ k` and the remainder `w = u - q_b`.
  obtain ⟨qb, hqb, w, hw, hwj⟩ := hC₁K K hK u
  have hqbk : qb ∈ polynomialsDegLE (Fin d) k := polynomialsDegLE_mono _ (by omega) hqb
  set P := Wkp.polynomialL (mu := volume) (p := p) hb (s + 1) k
  -- The nodal values of `q - q_b` are those of `f - q_b`, the continuous representative of `w`.
  have hwg : ⇑(Wkp.value (s + 1) w) =ᵐ[volume.restrict (K.cellOpen : Set _)] f - qb := by
    filter_upwards [hw, hu] with x h₁ h₂
    rw [h₁, h₂, Pi.sub_apply]
  have hnode (α : LatticeIndex d k) :
      |(q - qb) (K.node k α)| ≤ C₂ * ((s + 2) * C₁ * h ^ ((s + 1 : ℝ) - d / p.toReal) * t) := by
    rw [Pi.sub_apply, hqn α]
    exact (hC₂K K hK w
      (hf.sub (contDiff_of_mem_polynomialsDegLE hqb (n := 0)).continuous.continuousOn) hwg _
      (K.node_mem_closedInterior hk α)).trans
      (mul_le_mul_of_nonneg_left (sum_rpow_mul_le hh fun j ↦ hwj j j.is_le) hC₂)
  -- The error is `e = w - (q - q_b)`, whose value is `(f - q_b) - (q - q_b) = f - q`.
  refine ⟨w - P (⟨q, hqk⟩ - ⟨qb, hqbk⟩), ?_, ?_⟩
  · filter_upwards [Wkp.value_sub_ae (s + 1) w (P (⟨q, hqk⟩ - ⟨qb, hqbk⟩)),
      Wkp.value_polynomialL_ae (mu := volume) (p := p) hb (s + 1) k (⟨q, hqk⟩ - ⟨qb, hqbk⟩), hwg]
      with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
    simp
  have hpow :
      h ^ ((d : ℝ) / p.toReal - m) * h ^ ((s + 1 : ℝ) - d / p.toReal) = h ^ (s + 1 - m) := by
    rw [Real.pow_sub_eq_rpow_sub _ hm, Nat.cast_add_one, Real.rpow_sub_mul_rpow_sub hh]
  calc _ ≤ Wkp.seminorm (s + 1) m hm w + Wkp.seminorm (s + 1) m hm (P (⟨q, hqk⟩ - ⟨qb, hqbk⟩)) :=
        map_sub_le_add _ _ _
    _ ≤ C₁ * h ^ (s + 1 - m) * t +
          C₃ * h ^ ((d : ℝ) / p.toReal - m) *
            (C₂ * ((s + 2) * C₁ * h ^ ((s + 1 : ℝ) - d / p.toReal) * t)) :=
        add_le_add (hwj m hm) (hC₃K K hK hm (P (⟨q, hqk⟩ - ⟨qb, hqbk⟩)) (sub_mem hqk hqbk)
          (Wkp.value_polynomialL_ae (mu := volume) (p := p) hb _ _ _) hnode)
    _ = _ := by
        rw [← hpow]
        ring

/-- **Global interpolation error** of Lagrange interpolation on shape-regular meshes, cell by
cell. Under the hypotheses of `TauCeti.exists_lagrangeInterpolation_error_le`, there is `C ≥ 0`
such that for every mesh, every `u ∈ W^{r,p}` of the open mesh domain represented by a function `f`
continuous on the mesh region, and every `v` in the Lagrange space of degree `k` agreeing with `f`
at the global nodes, the restriction of `f - v` to each open cell `K` with `h_K ≤ σ ρ_K` is
represented by some `e ∈ W^{r,p}(int K)` with
`|e|_{m,p} ≤ C h_K ^ (r - m) |u|_{r,p,K}`. The error is stated cell by cell because a continuous
piecewise polynomial is in general not in `W^{2,p}` of the mesh domain. -/
theorem exists_globalInterpolation_error_le (σ : ℝ) {k r m : ℕ} (hk : 1 ≤ k)
    (hrk : r ≤ k + 1) (hm : m ≤ r) (hsob : (d : ℝ≥0∞) < r * p ∨ (p = 1 ∧ d ≤ r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d)
      (u : Wkp volume M.domainOpens p r) (f v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f M.domain →
        ⇑(Wkp.value r u) =ᵐ[volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))] f →
        v ∈ M.lagrangeSpace k → (∀ x ∈ M.globalNodes k, v x = f x) →
        ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
        ∃ e : Wkp volume (M.cell i).cellOpen p r,
          ⇑(Wkp.value r e) =ᵐ[volume.restrict
            ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f - v ∧
          Wkp.seminorm r m hm e ≤ C * (M.cell i).cellDiam ^ (r - m) *
            Wkp.seminorm r r le_rfl (Wkp.restrictL (M.cellOpen_le_domainOpens i) r u) := by
  obtain ⟨C, hC, hCK⟩ := exists_lagrangeInterpolation_error_le (p := p) σ hk hrk hm hsob
  refine ⟨C, hC, fun M u f v hf hu hv hvf i hσ ↦ ?_⟩
  -- On the cell, `v` is a polynomial that interpolates `f` at the nodes of the cell.
  have hvq := M.eqOn_cellPolynomial k ⟨v, hv⟩ i
  have hq : (M.cell i).IsLagrangeInterpolant k f (M.cellPolynomial k i ⟨v, hv⟩) :=
    (M.cell i).isLagrangeInterpolant_iff.2 ⟨Submodule.coe_mem _, fun α ↦ by
      rw [← hvq ((M.cell i).node_mem_closedInterior hk α)]
      exact hvf _ (M.range_node_subset_globalNodes k i (mem_range_self α))⟩
  have hu' : ⇑(Wkp.value r (Wkp.restrictL (M.cellOpen_le_domainOpens i) r u)) =ᵐ[volume.restrict
      ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f :=
    (Wkp.value_restrictL_ae _ r u).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) hu)
  obtain ⟨e, he, heb⟩ := hCK (M.cell i) hσ _ f _
    (hf.mono (M.closedInterior_subset_domain i)) hu' hq
  refine ⟨e, he.trans ?_, heb⟩
  filter_upwards [ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, ← hvq ((M.cell i).cellOpen_subset_closedInterior hx)]

omit [NeZero d] in
/-- If `f` and `g` represent `u` and `P` on `Ω` and `w` represents `f - g` on an open set `U ⊆ Ω`,
then the restriction of `u - P` to `U` is `w`, as an element of `W^{1,p}`. -/
private theorem restrictL_firstOrder_sub_eq {Ω U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    {s : ℕ} {u : Wkp volume Ω p (s + 1)} {P : W1p volume Ω p} {w : Wkp volume U p (s + 1)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Wkp.value (s + 1) u =ᵐ[volume.restrict Ω] f)
    (hP : W1p.value P =ᵐ[volume.restrict Ω] g)
    (hw : Wkp.value (s + 1) w =ᵐ[volume.restrict (U : Set _)] f - g) :
    W1p.restrictL hU (Wkp.firstOrder s u - P) = Wkp.firstOrder s w := by
  refine W1p.restrictL_eq_of_value_ae_eq _ (.trans (ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 hU) ((W1p.value_sub_ae _ _).trans ?_))
    (Wkp.value_firstOrder s w ▸ hw.symm))
  rw [Wkp.value_firstOrder]
  exact hu.sub hP

/-- **Global interpolation error in the scaled `W^{1,p}` norm**, cell by cell. Let `1 ≤ k`,
`s ≤ k`, `1 ≤ p ≤ ∞`, and let `d < (s + 1) p`, or `p = 1` and `d ≤ s + 1`. For every real `σ` there
is `C ≥ 0` such that for every mesh, every `u ∈ W^{s+1,p}` of the open mesh domain represented by a
function `f` continuous on the mesh region, and every `v` in the Lagrange space of degree `k`
agreeing with `f` at the global nodes, every cell `K` with `h_K ≤ σ ρ_K` satisfies
`‖u - v‖_{Lᵖ(K)} + h_K ‖∇(u - v)‖_{Lᵖ(K)} ≤ C h_K ^ (s + 1) |u|_{s+1,p,K}`. This is
`TauCeti.exists_globalInterpolation_error_le` at orders `0` and `1`. -/
theorem exists_globalInterpolation_norm_value_add_mul_norm_gradient_le (σ : ℝ) {k s : ℕ}
    (hk : 1 ≤ k) (hs : s ≤ k)
    (hsob : (d : ℝ≥0∞) < (s + 1 : ℕ) * p ∨ (p = 1 ∧ d ≤ s + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (u : Wkp volume M.domainOpens p (s + 1))
      {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContinuousOn f M.domain →
        Wkp.value (s + 1) u =ᵐ[volume.restrict M.domainOpens] f →
        ∀ v : M.lagrangeSpace k, EqOn v.val f (M.globalNodes k) →
        ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
          let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
            (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
          ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
            C * (M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_globalInterpolation_error_le (d := d) (p := p) σ
    (r := s + 1) hk (Nat.succ_le_succ hs) (Nat.zero_le (s + 1)) hsob
  obtain ⟨C₁, hC₁, h₁⟩ := exists_globalInterpolation_error_le (d := d) (p := p) σ
    (r := s + 1) hk (Nat.succ_le_succ hs) (Nat.le_add_left 1 s) hsob
  refine ⟨C₀ + C₁, by positivity, fun M u f hf hu v hvf i hσ ↦ ?_⟩
  intro w
  obtain ⟨e, he, heb⟩ := h₀ M u f v hf hu v.property hvf i hσ
  obtain ⟨e', he', heb'⟩ := h₁ M u f v hf hu v.property hvf i hσ
  obtain rfl : e = e' := Wkp.ext _ (Lp.ext (he.trans he'.symm))
  have hw : w = Wkp.firstOrder s e :=
    restrictL_firstOrder_sub_eq _ hu (M.value_lagrangeEquivW1p_ae v) he
  rw [Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder, Nat.sub_zero] at heb
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at heb'
  rw [hw]
  refine (add_le_add heb (mul_le_mul_of_nonneg_left heb' (M.cell i).cellDiam_nonneg)).trans_eq ?_
  ring

/-- **Polynomial approximation on a shape-regular cell.** Let `1 ≤ p ≤ ∞`. For every real `σ` and
every `s` there is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`, every
bounded open `Ω` containing the open cell and every `u ∈ W^{s+1,p}(Ω)`, some polynomial `q` of
degree at most `s`, with Sobolev version `P` on the whole of `Ω`, satisfies
`‖u - P‖_{Lᵖ(K)} ≤ C h_K ^ (s + 1) |u|_{s+1,p,K}` and
`‖∇(u - P)‖_{Lᵖ(K)} ≤ C h_K ^ s |u|_{s+1,p,K}`. If moreover `d < (s + 1) p`, or `p = 1` and
`d ≤ s + 1`, then `|f x - q x| ≤ C h_K ^ (s + 1 - d/p) |u|_{s+1,p,K}` at every point `x` of the
closed cell for every representative `f` of `u` on `K` continuous on the closed cell. -/
theorem exists_polynomial_norm_sub_le (σ : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (hle : K.cellOpen ≤ Ω) (u : Wkp volume Ω p (s + 1)),
        ∃ (q : polynomialsDegLE (Fin d) s) (P : W1p volume Ω p),
          W1p.value P =ᵐ[volume.restrict Ω] q ∧
          let z := W1p.restrictL hle (Wkp.firstOrder s u - P)
          let t := Wkp.seminorm (s + 1) (s + 1) le_rfl (Wkp.restrictL hle (s + 1) u)
          ‖W1p.value z‖ ≤ C * K.cellDiam ^ (s + 1) * t ∧
          ‖W1p.gradient z‖ ≤ C * K.cellDiam ^ s * t ∧
          ((d : ℝ≥0∞) < (s + 1 : ℕ) * p ∨ (p = 1 ∧ d ≤ s + 1) →
            ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContinuousOn f K.closedInterior →
            Wkp.value (s + 1) u =ᵐ[volume.restrict (K.cellOpen : Set _)] f →
            ∀ x ∈ K.closedInterior,
              |f x - q.val x| ≤ C * K.cellDiam ^ ((s + 1 : ℝ) - d / p.toReal) * t) := by
  obtain ⟨C₁, hC₁, hBH⟩ := exists_bramble_hilbert_of_cellDiam_le (d := d) (p := p) σ s
  -- The constant of the pointwise bound exists only in the Sobolev range.
  choose! C₂ hC₂ hsup using
    exists_abs_le_sum_seminorm_of_mem_closedInterior (d := d) (p := p) σ (s + 1)
  refine ⟨max C₁ (C₂ * ((s + 2) * C₁)), hC₁.trans (le_max_left _ _), fun K hσ Ω hΩ hle u ↦ ?_⟩
  obtain ⟨q, hq, w, hw, hwj⟩ := hBH K hσ (Wkp.restrictL hle (s + 1) u)
  let P : W1p volume Ω p := Wkp.polynomialL hΩ 1 s ⟨q, hq⟩
  have hP : W1p.value P =ᵐ[volume.restrict Ω] q := by
    rw [← Wkp.value_one]
    exact Wkp.value_polynomialL_ae hΩ 1 s ⟨q, hq⟩
  -- On the cell, `u - P` is the Bramble–Hilbert remainder `w`.
  have hwu : Wkp.value (s + 1) w =ᵐ[volume.restrict (K.cellOpen : Set _)]
      ⇑(Wkp.value (s + 1) u) - q :=
    hw.trans ((Wkp.value_restrictL_ae hle (s + 1) u).sub .rfl)
  have hzw := restrictL_firstOrder_sub_eq hle (.refl _ _) hP hwu
  have h₀ := hwj 0 (Nat.zero_le _)
  have h₁ := hwj 1 (Nat.le_add_left 1 s)
  rw [Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder, Nat.sub_zero] at h₀
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at h₁
  have hh := K.cellDiam_nonneg
  refine ⟨⟨q, hq⟩, P, hP, ?_⟩
  intro z t
  have _ : 0 ≤ t := apply_nonneg _ _
  refine ⟨?_, ?_, fun hsob f hf hu x hx ↦ ?_⟩
  · rw [show z = Wkp.firstOrder s w from hzw]
    exact h₀.trans (by gcongr; exact le_max_left _ _)
  · rw [show z = Wkp.firstOrder s w from hzw]
    exact h₁.trans (by gcongr; exact le_max_left _ _)
  · refine (hsup hsob K hσ w (hf.sub (contDiff_of_mem_polynomialsDegLE hq
      (n := 0)).continuous.continuousOn) (hwu.trans (hu.sub .rfl)) x hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_rpow_mul_le K.cellDiam_pos
      fun j ↦ hwj j j.is_le) (hC₂ hsob)).trans ?_
    calc _ = C₂ * ((s + 2) * C₁) * K.cellDiam ^ ((s + 1 : ℝ) - d / p.toReal) * t := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end TauCeti
