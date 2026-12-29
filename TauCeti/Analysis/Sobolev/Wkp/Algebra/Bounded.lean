/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Density
public import TauCeti.Analysis.Sobolev.Wkp.Multiplication
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic
import TauCeti.Analysis.Sobolev.Wkp.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Analysis.Sobolev.Wkp.LogConvex
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# `W^{k,p}(E) ∩ L^∞` is an algebra

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and let
`1 ≤ p ≤ ∞`. The bounded functions in the whole-space Sobolev space `W^{k,p}(E)` are closed under
pointwise multiplication, with the **Moser product estimate**: there is a constant `C`, depending
only on `E`, `μ`, `k` and `p`, such that if `|u| ≤ R` and `|v| ≤ S` almost everywhere, then the
product `u v` is the value of some `w ∈ W^{k,p}(E)` with

`‖w‖_{W^{k,p}} ≤ C (R ‖v‖_{W^{k,p}} + ‖u‖_{W^{k,p}} S)`

(`TauCeti.Wkp.exists_value_ae_eq_mul_and_norm_le_of_ae_bound`). No relation between `k`, `p` and
the dimension is assumed: in contrast with the algebra property of `W^{k,p}(E)` for `k p > dim E`
(`TauCeti.Wkp.mulOfFinrankLtL`), the factors are not bounded by their Sobolev norms, so the
`L^∞` bounds enter the estimate. The estimate is linear in each factor and involves the Sobolev norm
of only one factor in each term, which is what makes it the basic tool for bootstrapping nonlinear
equations: `‖u²‖_{W^{k,p}} ≤ 2 C ‖u‖_∞ ‖u‖_{W^{k,p}}`.

Away from the boundary the same estimate holds on an arbitrary open set `Ω`: if `Q` is open with
compact closure inside `Ω`, there is a constant `C`, depending also on `Q` and `Ω`, such that for
`u, v ∈ W^{k,p}(Ω)` with `|u| ≤ R` and `|v| ≤ S` almost everywhere on `Ω`, the product `u v`
restricted to `Q` is the value of some `w ∈ W^{k,p}(Q)` with `‖w‖ ≤ C (R ‖v‖ + ‖u‖ S)`
(`TauCeti.Wkp.exists_value_ae_eq_mul_and_norm_le_of_isCompact_closure_of_ae_bound`). This is the
form in which the estimate is read in the charts of a manifold.

Both estimates extend to finite products: for a nonempty finite set `s` of indices there is a
constant `C` such that if `|u l| ≤ R l` almost everywhere for `l ∈ s`, the product `∏_{l ∈ s} u l`
is the value of some `w ∈ W^{k,p}(E)` with

`‖w‖_{W^{k,p}} ≤ C ∑_{l ∈ s} ‖u l‖_{W^{k,p}} ∏_{l' ∈ s, l' ≠ l} R l'`

(`TauCeti.Wkp.exists_value_ae_eq_prod_and_norm_le_of_ae_bound`), and similarly on `Q`
(`TauCeti.Wkp.exists_value_ae_eq_prod_and_norm_le_of_isCompact_closure_of_ae_bound`). These are
the estimates for the coordinates of multilinear expressions in bounded Sobolev functions.

## The argument

Let first `p < ∞`. For test functions the estimate is the Moser estimate for compactly supported
`Cᵏ` functions `TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le`, applied at each order `i ≤ k`.
For general `u` and `v`, choose test functions `φ n → u` and `ψ n → v` in `W^{k,p}(E)` with
`|φ n| ≤ R` and `|ψ n| ≤ S` (`TauCeti.Wkp.exists_testFunction_approximation_norm_le`). The products
`φ n ψ n` are bounded in `W^{k,p}(E)`, but the estimate alone does not show that they form a Cauchy
sequence, since `φ n - φ m` is small in `W^{k,p}(E)` but not in `L^∞`. Instead, for a fixed
index `N`,

`φ n ψ n - φ m ψ m = (φ n - φ N) (ψ n - ψ N) - (φ m - φ N) (ψ m - ψ N)`
`  + (φ n - φ m) ψ N + φ N (ψ n - ψ m)`.

By the Moser estimate the first two terms are at most `C ((R + R) δ + δ (S + S))` once `φ n` and
`ψ n` stay within `δ` of `φ N` and `ψ N` in `W^{k,p}(E)`. The last two terms are products with the
fixed test functions `ψ N` and `φ N`, whose derivatives are bounded, so they tend to `0` as
`n, m → ∞` (`TauCeti.Wkp.norm_ofTestFunctionₗ_bilinLeftCLM_le`). The limit has value `u v`, since
`φ n ψ n - u v = φ n (ψ n - v) + (φ n - u) v` tends to `0` in `Lᵖ`.

For `p = ∞` test functions are not dense. The product `u v` of `u, v ∈ W^{k,∞}(E)` lies in
`W^{k,∞}(E)` by the Leibniz rule (`TauCeti.Wkp.mulTopL`), and the interpolation inequalities between
the seminorms of `W^{k,∞}(E)` bound its norm (`TauCeti.Wkp.seminorm_le_mul_add_of_value_ae_eq_mul`).

On `Ω`, extend `u` and `v` from `Q` to bounded elements of `W^{k,p}(E)` by a cutoff
(`TauCeti.Wkp.exists_value_ae_eq_of_isCompact_closure`), whose norms are at most a constant
multiple of those of `u` and `v`, and restrict their product to `Q`.

Finite products follow by induction on `s`: the product over `insert a t` is `u a` times the
product over `t`, which is bounded by `∏_{l ∈ t} R l`, so the two-factor estimate applies.

## References

* J. Moser, *A rapidly convergent iteration method and non-linear partial differential
  equations I*, Ann. Scuola Norm. Sup. Pisa (3) 20 (1966), 265–315.
* M. E. Taylor, *Partial Differential Equations III*, 2nd ed., Springer, 2011, Chapter 13, §3.
-/

public section

noncomputable section

namespace TauCeti

namespace Wkp

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology Distributions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The pointwise product of two test functions on `E`. -/
private def mulTest (φ ψ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) ψ.contDiff φ

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem mulTest_apply (φ ψ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    mulTest φ ψ x = φ x * ψ x := by
  simp [mulTest, TestFunction.bilinLeftCLM_apply]

/-- The `Lᵖ` norm of each derivative through order `k` of a test function is at most its norm in
`W^{k,p}(E)`. -/
private theorem eLpNorm_iteratedFDeriv_le_norm (k : ℕ) (φ : 𝓓((⊤ : Opens E), ℝ)) {i : ℕ}
    (hi : i ≤ k) :
    eLpNorm (iteratedFDeriv ℝ i (φ : E → ℝ)) p mu ≤
      ENNReal.ofReal ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ := by
  simpa only [Opens.coe_top, Measure.restrict_univ, ofReal_norm] using
    eLpNorm_iteratedFDeriv_le_of_contDiffOn k _ (φ.contDiff.of_le (mod_cast le_top)).contDiffOn
      (value_ofTestFunctionₗ_ae (mu := mu) (p := p) k φ) i hi

/-- **The Moser product estimate for test functions.** For `1 ≤ p ≤ ∞` there is a constant `C` such
that `‖φ ψ‖_{W^{k,p}} ≤ C (R ‖ψ‖_{W^{k,p}} + ‖φ‖_{W^{k,p}} S)` for test functions with `|φ| ≤ R` and
`|ψ| ≤ S`. -/
private theorem exists_norm_ofTestFunctionₗ_mulTest_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ ψ : 𝓓((⊤ : Opens E), ℝ)) {R S : ℝ}, (∀ x, ‖φ x‖ ≤ R) →
      (∀ x, ‖ψ x‖ ≤ S) →
      ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest φ ψ)‖ ≤
        C * (R * ‖ofTestFunctionₗ (mu := mu) (p := p) k ψ‖ +
          ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ * S) := by
  choose c hc using fun i : ℕ ↦ exists_eLpNorm_iteratedFDeriv_bilinear_le (μ := mu) (F := ℝ)
    (G := ℝ) (H := ℝ) (p := p) Fact.out i
  refine ⟨∑ i ∈ Finset.range (k + 1), (c i : ℝ), by positivity, fun φ ψ R S hφ hψ ↦ ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans (hφ 0)
  have hS : 0 ≤ S := (norm_nonneg _).trans (hψ 0)
  have hsup {f : 𝓓((⊤ : Opens E), ℝ)} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) :
      eLpNorm (f : E → ℝ) ∞ mu ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall hf)
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
  refine (norm_ofTestFunctionₗ_le_sum_lpNorm_iteratedFDeriv k _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hφi : ContDiff ℝ i (φ : E → ℝ) := φ.contDiff.of_le (mod_cast le_top)
  have hψi : ContDiff ℝ i (ψ : E → ℝ) := ψ.contDiff.of_le (mod_cast le_top)
  calc eLpNorm (iteratedFDeriv ℝ i (mulTest φ ψ : E → ℝ)) p mu
      ≤ c i * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
          (eLpNorm (φ : E → ℝ) ∞ mu * eLpNorm (iteratedFDeriv ℝ i (ψ : E → ℝ)) p mu +
            eLpNorm (iteratedFDeriv ℝ i (φ : E → ℝ)) p mu * eLpNorm (ψ : E → ℝ) ∞ mu) :=
        hc i _ φ ψ hφi φ.hasCompactSupport hψi ψ.hasCompactSupport
    _ ≤ c i * 1 * (ENNReal.ofReal R *
            ENNReal.ofReal ‖ofTestFunctionₗ (mu := mu) (p := p) k ψ‖ +
          ENNReal.ofReal ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ * ENNReal.ofReal S) := by
        gcongr
        exacts [hsup hφ, eLpNorm_iteratedFDeriv_le_norm k ψ hik,
          eLpNorm_iteratedFDeriv_le_norm k φ hik, hsup hψ]
    _ = ENNReal.ofReal (c i * (R * ‖ofTestFunctionₗ (mu := mu) (p := p) k ψ‖ +
          ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ * S)) := by
        simp [ENNReal.ofReal_mul, ENNReal.ofReal_add, hR, hS, mul_nonneg]

/-- The splitting of `φ m ψ m - φ n ψ n` around a fixed index `N`:
`(φ m - φ N) (ψ m - ψ N) - (φ n - φ N) (ψ n - ψ N) + (φ m - φ n) ψ N + (ψ m - ψ n) φ N`. -/
private theorem norm_sub_le_of_split (k : ℕ) (φ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)) (N m n : ℕ) :
    ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ m) (ψ m)) -
        ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ n) (ψ n))‖ ≤
      ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ m - φ N) (ψ m - ψ N))‖ +
        ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ n - φ N) (ψ n - ψ N))‖ +
        ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ m - φ n) (ψ N))‖ +
        ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (ψ m - ψ n) (φ N))‖ := by
  have hsplit : mulTest (φ m) (ψ m) - mulTest (φ n) (ψ n) =
      mulTest (φ m - φ N) (ψ m - ψ N) - mulTest (φ n - φ N) (ψ n - ψ N) +
        mulTest (φ m - φ n) (ψ N) + mulTest (ψ m - ψ n) (φ N) := by
    ext x
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, mulTest_apply]
    ring
  rw [← map_sub, hsplit, map_add, map_add, map_sub]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

/-- If `φ n` and `ψ n` lie within `δ` of `φ N` and `ψ N` in `W^{k,p}(E)`, the Moser estimate
bounds the remainder `(φ n - φ N) (ψ n - ψ N)` by `C ((R + R) δ + δ (S + S))`. -/
private theorem norm_ofTestFunctionₗ_mulTest_sub_le {k : ℕ} {C R S δ : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (φ ψ : 𝓓((⊤ : Opens E), ℝ)) {R S : ℝ}, (∀ x, ‖φ x‖ ≤ R) → (∀ x, ‖ψ x‖ ≤ S) →
      ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest φ ψ)‖ ≤
        C * (R * ‖ofTestFunctionₗ (mu := mu) (p := p) k ψ‖ +
          ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ * S))
    {φ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)} (hφR : ∀ j x, ‖φ j x‖ ≤ R) (hψS : ∀ j x, ‖ψ j x‖ ≤ S)
    {N n : ℕ}
    (hφ : ‖ofTestFunctionₗ (mu := mu) (p := p) k (φ n) -
      ofTestFunctionₗ (mu := mu) (p := p) k (φ N)‖ ≤ δ)
    (hψ : ‖ofTestFunctionₗ (mu := mu) (p := p) k (ψ n) -
      ofTestFunctionₗ (mu := mu) (p := p) k (ψ N)‖ ≤ δ) :
    ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ n - φ N) (ψ n - ψ N))‖ ≤
      2 * C * (R + S) * δ := by
  have hb {f : ℕ → 𝓓((⊤ : Opens E), ℝ)} {M : ℝ} (hf : ∀ j x, ‖f j x‖ ≤ M) (x : E) :
      ‖(f n - f N) x‖ ≤ M + M := by
    rw [FunLike.coe_sub, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hf n x) (hf N x))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hφR 0 0)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hψS 0 0)
  refine (hC _ _ (hb hφR) (hb hψS)).trans ?_
  rw [map_sub, map_sub]
  have : (R + R) * ‖ofTestFunctionₗ (mu := mu) (p := p) k (ψ n) -
        ofTestFunctionₗ (mu := mu) (p := p) k (ψ N)‖ +
      ‖ofTestFunctionₗ (mu := mu) (p := p) k (φ n) -
        ofTestFunctionₗ (mu := mu) (p := p) k (φ N)‖ * (S + S) ≤
      (R + R) * δ + δ * (S + S) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left this hC0]

/-- Multiplication by a fixed test function `χ` is bounded on test functions in `W^{k,p}(E)`. -/
private theorem exists_norm_ofTestFunctionₗ_mulTest_le_mul (k : ℕ) (χ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest φ χ)‖ ≤
        M * ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ := by
  obtain ⟨M, hM0, hM⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (χ.contDiff.of_le (mod_cast le_top) : ContDiff ℝ k (χ : E → ℝ))
  exact ⟨2 ^ (k + 1) * M, by positivity, norm_ofTestFunctionₗ_bilinLeftCLM_le k χ.contDiff
    fun i hi x _ ↦ hM i hi x⟩

/-- **The products of bounded approximating test functions form a Cauchy sequence.** If the test
functions `φ n` and `ψ n` are bounded by `R` and `S` and converge in `W^{k,p}(E)`, so do the
products `φ n ψ n`. Given `ε`, first fix `N₀` with `φ n` and `ψ n` close to `φ N₀` and `ψ N₀`, then
split around `N₀` (`norm_sub_le_of_split`): the remainders are small by the Moser estimate, and the
products with the fixed test functions `ψ N₀` and `φ N₀` are small for large `m, n`. -/
private theorem cauchySeq_ofTestFunctionₗ_mulTest {k : ℕ} {R S : ℝ}
    {φ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)} (hφR : ∀ j x, ‖φ j x‖ ≤ R) (hψS : ∀ j x, ‖ψ j x‖ ≤ S)
    (hφψ : CauchySeq fun n ↦ (ofTestFunctionₗ (mu := mu) (p := p) k (φ n),
      ofTestFunctionₗ (mu := mu) (p := p) k (ψ n))) :
    CauchySeq fun n ↦ ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ n) (ψ n)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ofTestFunctionₗ_mulTest_le (mu := mu) (p := p) k
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hφR 0 0)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hψS 0 0)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set A : ℝ := 2 * C * (R + S) + 1 with hA_def
  have hA : 0 < A := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.1 hφψ (ε / (4 * A)) (by positivity)
  have hrem (n : ℕ) (hn : N₀ ≤ n) :
      ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ n - φ N₀) (ψ n - ψ N₀))‖ ≤ ε / 4 := by
    have h := hN₀ n hn
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h
    refine (norm_ofTestFunctionₗ_mulTest_sub_le hC0 hC hφR hψS h.1.le h.2.le).trans ?_
    calc 2 * C * (R + S) * (ε / (4 * A)) ≤ A * (ε / (4 * A)) :=
          mul_le_mul_of_nonneg_right (by rw [hA_def]; exact (lt_add_one _).le) (by positivity)
      _ = ε / 4 := by field_simp
  obtain ⟨M, hM0, hM⟩ := exists_norm_ofTestFunctionₗ_mulTest_le_mul (mu := mu) (p := p) k (ψ N₀)
  obtain ⟨M', hM'0, hM'⟩ := exists_norm_ofTestFunctionₗ_mulTest_le_mul (mu := mu) (p := p) k (φ N₀)
  set K : ℝ := M + M' + 1 with hK_def
  have hK : 0 < K := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hφψ (ε / (4 * K)) (by positivity)
  refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
  have hmn := hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hmn
  -- The products with the fixed test functions `ψ N₀` and `φ N₀`.
  have h₃ : ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ m - φ n) (ψ N₀))‖ ≤
      M * (ε / (4 * K)) := by
    refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [map_sub]
    exact hmn.1.le
  have h₄ : ‖ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (ψ m - ψ n) (φ N₀))‖ ≤
      M' * (ε / (4 * K)) := by
    refine (hM' _).trans (mul_le_mul_of_nonneg_left ?_ hM'0)
    rw [map_sub]
    exact hmn.2.le
  -- Together they are less than `(K - 1) ε / (4 K) < ε / 4`.
  have h₃₄ : M * (ε / (4 * K)) + M' * (ε / (4 * K)) < ε / 4 :=
    calc _ = (K - 1) * (ε / (4 * K)) := by rw [hK_def]; ring
      _ < K * (ε / (4 * K)) := mul_lt_mul_of_pos_right (sub_one_lt K) (by positivity)
      _ = ε / 4 := by field_simp
  rw [dist_eq_norm]
  refine (norm_sub_le_of_split k φ ψ N₀ m n).trans_lt ?_
  calc _ ≤ ε / 4 + ε / 4 + M * (ε / (4 * K)) + M' * (ε / (4 * K)) :=
        add_le_add (add_le_add (add_le_add (hrem m ((le_max_left _ _).trans hm))
          (hrem n ((le_max_left _ _).trans hn))) h₃) h₄
    _ < ε := by linarith

omit [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
/-- `φ n ψ n - u v = φ n (ψ n - v) + (φ n - u) v`, so its `Lᵖ` norm is at most
`R ‖ψ n - v‖_p + S ‖φ n - u‖_p` when `|φ n| ≤ R` and `|v| ≤ S`. -/
private theorem eLpNorm_mulTest_sub_mul_le {φ ψ : 𝓓((⊤ : Opens E), ℝ)} {f g : E → ℝ}
    (hf : AEStronglyMeasurable f mu) (hg : AEStronglyMeasurable g mu) {R S : ℝ} (hR0 : 0 ≤ R)
    (hS0 : 0 ≤ S) (hφR : ∀ x, ‖φ x‖ ≤ R) (hgS : ∀ᵐ x ∂mu, ‖g x‖ ≤ S) :
    eLpNorm ((mulTest φ ψ : E → ℝ) - fun x ↦ f x * g x) p mu ≤
      ENNReal.ofReal R * eLpNorm ((ψ : E → ℝ) - g) p mu +
        ENNReal.ofReal S * eLpNorm ((φ : E → ℝ) - f) p mu := by
  have hψg := ψ.continuous.aestronglyMeasurable.sub hg
  have hφf := φ.continuous.aestronglyMeasurable.sub hf
  calc _ ≤ eLpNorm ((R • fun x ↦ ‖((ψ : E → ℝ) - g) x‖) +
          S • fun x ↦ ‖((φ : E → ℝ) - f) x‖) p mu := by
        refine eLpNorm_mono_ae_real ((φ.continuous.mul ψ.continuous).aestronglyMeasurable.sub
          (hf.mul hg)) ?_
        filter_upwards [hgS] with x hx
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulTest_apply]
        calc ‖φ x * ψ x - f x * g x‖ = ‖φ x * (ψ x - g x) + (φ x - f x) * g x‖ := by
              congr 1
              ring
          _ ≤ ‖φ x‖ * ‖ψ x - g x‖ + ‖φ x - f x‖ * ‖g x‖ := by
              rw [← norm_mul, ← norm_mul]
              exact norm_add_le _ _
          _ ≤ R * ‖ψ x - g x‖ + S * ‖φ x - f x‖ := by
              rw [mul_comm ‖φ x - f x‖]
              gcongr
              exact hφR x
    _ ≤ _ := by
        refine (eLpNorm_add_le Fact.out).trans ?_
        simp only [eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_of_nonneg, hR0, hS0, hψg, hφf,
          le_refl]

/-- **Products of bounded approximants pass to the limit.** If `φ n → u`, `ψ n → v` and
`φ n ψ n → w` in `W^{k,p}(E)`, with `|φ n| ≤ R` and `|v| ≤ S`, then the value of `w` is the product
of the values of `u` and `v`. -/
private theorem value_ae_eq_mul_of_tendsto {k : ℕ} {R S : ℝ} {φ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)}
    {u v w : Wkp mu ⊤ p k} (hφR : ∀ j x, ‖φ j x‖ ≤ R) (hS : ∀ᵐ x ∂mu, ‖value k v x‖ ≤ S)
    (hφ : Tendsto (fun n ↦ ofTestFunctionₗ (mu := mu) (p := p) k (φ n)) atTop (𝓝 u))
    (hψ : Tendsto (fun n ↦ ofTestFunctionₗ (mu := mu) (p := p) k (ψ n)) atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ ofTestFunctionₗ (mu := mu) (p := p) k (mulTest (φ n) (ψ n))) atTop
      (𝓝 w)) :
    (value k w : E → ℝ) =ᵐ[mu] fun x ↦ value k u x * value k v x := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hφR 0 0)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS.exists.choose_spec)
  have hlim {z : ℕ → 𝓓((⊤ : Opens E), ℝ)} {y : Wkp mu ⊤ p k}
      (hz : Tendsto (fun n ↦ ofTestFunctionₗ (mu := mu) (p := p) k (z n)) atTop (𝓝 y)) :
      Tendsto (fun n ↦ eLpNorm ((z n : E → ℝ) - (value k y : E → ℝ)) p mu) atTop (𝓝 0) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      tendsto_eLpNorm_sub_of_tendsto (f := fun n ↦ (z n : E → ℝ)) hz
        (fun n ↦ value_ofTestFunctionₗ_ae (mu := mu) (Omega := ⊤) (p := p) k (z n))
        EventuallyEq.rfl
  have hmeas (y : Wkp mu ⊤ p k) : AEStronglyMeasurable (value k y : E → ℝ) mu := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.aestronglyMeasurable (value k y))
  have hprod := (hlim hw).add ((ENNReal.Tendsto.const_mul (hlim hψ)
    (Or.inr (ENNReal.ofReal_ne_top (r := R)))).add
      (ENNReal.Tendsto.const_mul (hlim hφ) (Or.inr (ENNReal.ofReal_ne_top (r := S)))))
  rw [mul_zero, mul_zero, add_zero, add_zero] at hprod
  -- `‖w - u v‖_p ≤ ‖φ n ψ n - w‖_p + ‖φ n ψ n - u v‖_p`, and both terms tend to `0`.
  have hzero : eLpNorm ((value k w : E → ℝ) - fun x ↦ value k u x * value k v x) p mu = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hprod fun n ↦ ?_)
    rw [← sub_sub_sub_cancel_left _ _ (mulTest (φ n) (ψ n) : E → ℝ)]
    exact (eLpNorm_sub_le Fact.out).trans (by
      rw [add_comm]
      gcongr
      exact eLpNorm_mulTest_sub_mul_le (hmeas u) (hmeas v) hR0 hS0 (hφR n) hS)
  filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 hzero] with x hx
  simpa [sub_eq_zero] using hx

/-- The Moser product estimate for finite `p`, by approximation with test functions. -/
private theorem exists_value_ae_eq_mul_and_norm_le_of_ae_bound_of_ne_top (hp' : p ≠ ∞) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Wkp mu ⊤ p k) {R S : ℝ}, (∀ᵐ x ∂mu, ‖value k u x‖ ≤ R) →
      (∀ᵐ x ∂mu, ‖value k v x‖ ≤ S) →
      ∃ w : Wkp mu ⊤ p k, (value k w : E → ℝ) =ᵐ[mu] (fun x ↦ value k u x * value k v x) ∧
        ‖w‖ ≤ C * (R * ‖v‖ + ‖u‖ * S) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ofTestFunctionₗ_mulTest_le (mu := mu) (p := p) k
  refine ⟨C, hC0, fun u v R S hR hS ↦ ?_⟩
  -- Approximate `u` and `v` by test functions with the same bounds.
  obtain ⟨φ, hφR, hφ⟩ := exists_testFunction_approximation_norm_le (mu := mu) hp' k u
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hR)
  obtain ⟨ψ, hψS, hψ⟩ := exists_testFunction_approximation_norm_le (mu := mu) hp' k v
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hS)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_ofTestFunctionₗ_mulTest hφR hψS (hφ.prodMk_nhds hψ).cauchySeq)
  exact ⟨w, value_ae_eq_mul_of_tendsto hφR hS hφ hψ hw, le_of_tendsto_of_tendsto' hw.norm
    (((hψ.norm.const_mul R).add (hφ.norm.mul_const S)).const_mul C)
    fun n ↦ hC _ _ (hφR n) (hψS n)⟩

/-- The Moser product estimate for `p = ∞`, from the estimates for the seminorms. -/
private theorem exists_value_ae_eq_mul_and_norm_le_of_ae_bound_top (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Wkp mu ⊤ ∞ k) {R S : ℝ}, (∀ᵐ x ∂mu, ‖value k u x‖ ≤ R) →
      (∀ᵐ x ∂mu, ‖value k v x‖ ≤ S) →
      ∃ w : Wkp mu ⊤ ∞ k, (value k w : E → ℝ) =ᵐ[mu] (fun x ↦ value k u x * value k v x) ∧
        ‖w‖ ≤ C * (R * ‖v‖ + ‖u‖ * S) := by
  let c (j : ℕ) : ℝ := (2 * Module.finrank ℝ E) ^ j * 4 ^ (j * j)
  have hc (j : ℕ) : 0 ≤ c j := by positivity
  refine ⟨∑ j : Fin (k + 1), c j, Finset.sum_nonneg fun j _ ↦ hc j, fun u v R S hR hS ↦ ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR.exists.choose_spec
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hS.exists.choose_spec
  have huR : ‖value k u‖ ≤ R := Lp.norm_le_of_ae_bound_top hR0
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hR)
  have hvS : ‖value k v‖ ≤ S := Lp.norm_le_of_ae_bound_top hS0
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hS)
  have hw : (value k (mulTopL k u v) : E → ℝ) =ᵐ[mu] fun x ↦ value k u x * value k v x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using value_mulTopL_ae k u v
  refine ⟨mulTopL k u v, hw, (norm_le_sum_seminorm k _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦
    (seminorm_le_mul_add_of_value_ae_eq_mul j.is_le hw).trans ?_
  have hu := seminorm_le_norm j.is_le u
  have hv := seminorm_le_norm j.is_le v
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul huR hv (apply_nonneg _ _) hR0)
    (mul_le_mul hu hvS (norm_nonneg _) (norm_nonneg _))) (hc j)

/-- **`W^{k,p}(E) ∩ L^∞` is an algebra: the Moser product estimate.** Let `1 ≤ p ≤ ∞`. There is a
constant `C ≥ 0` such that for all `u, v ∈ W^{k,p}(E)` with `|u| ≤ R` and `|v| ≤ S` almost
everywhere, the pointwise product of their values is the value of some `w ∈ W^{k,p}(E)` with

`‖w‖ ≤ C (R ‖v‖ + ‖u‖ S)`. -/
theorem exists_value_ae_eq_mul_and_norm_le_of_ae_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Wkp mu ⊤ p k) {R S : ℝ}, (∀ᵐ x ∂mu, ‖value k u x‖ ≤ R) →
      (∀ᵐ x ∂mu, ‖value k v x‖ ≤ S) →
      ∃ w : Wkp mu ⊤ p k, (value k w : E → ℝ) =ᵐ[mu] (fun x ↦ value k u x * value k v x) ∧
        ‖w‖ ≤ C * (R * ‖v‖ + ‖u‖ * S) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · exact exists_value_ae_eq_mul_and_norm_le_of_ae_bound_top k
  · exact exists_value_ae_eq_mul_and_norm_le_of_ae_bound_of_ne_top hp' k

/-- **Interior Moser estimate in `W^{k,p}(Ω)`.** Let `1 ≤ p ≤ ∞`, let `Ω` be open and let `Q` be
open with compact closure inside `Ω`. There is a constant `C ≥ 0` such that for all
`u, v ∈ W^{k,p}(Ω)` with `|u| ≤ R` and `|v| ≤ S` almost everywhere on `Ω`, the pointwise product of
their values restricted to `Q` is the value of some `w ∈ W^{k,p}(Q)` with

`‖w‖ ≤ C (R ‖v‖ + ‖u‖ S)`.

No regularity of `∂Ω` is assumed. -/
theorem exists_value_ae_eq_mul_and_norm_le_of_isCompact_closure_of_ae_bound
    (k : ℕ) {Ω Q : Opens E} (hQc : IsCompact (closure (Q : Set E)))
    (hQΩ : closure (Q : Set E) ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Wkp mu Ω p k) {R S : ℝ}, (∀ᵐ x ∂mu.restrict Ω, ‖value k u x‖ ≤ R) →
      (∀ᵐ x ∂mu.restrict Ω, ‖value k v x‖ ≤ S) →
      ∃ w : Wkp mu Q p k, (value k w : E → ℝ) =ᵐ[mu.restrict (Q : Set E)]
        (fun x ↦ value k u x * value k v x) ∧ ‖w‖ ≤ C * (R * ‖v‖ + ‖u‖ * S) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_value_ae_eq_mul_and_norm_le_of_ae_bound (mu := mu) (p := p) k
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_value_ae_eq_of_isCompact_closure (mu := mu) (p := p) hQc hQΩ k
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, fun u v R S hR hS ↦ ?_⟩
  -- Extend `u` and `v` from `Q` to bounded elements of `W^{k,p}(E)`.
  obtain ⟨g, hg, hgC, hgR⟩ := hC₁ u
  obtain ⟨g', hg', hgC', hgS⟩ := hC₁ v
  obtain ⟨w, hw, hwC⟩ := hC₀ g g'
    (hgR (max R 0) (le_max_right _ _) (hR.mono fun _ hx ↦ hx.trans (le_max_left _ _)))
    (hgS (max S 0) (le_max_right _ _) (hS.mono fun _ hx ↦ hx.trans (le_max_left _ _)))
  -- Either `Ω` is null, so that `u = v = 0`, or the bounds `R` and `S` are nonnegative.
  have hRS : max R 0 * ‖v‖ + ‖u‖ * max S 0 = R * ‖v‖ + ‖u‖ * S := by
    rcases eq_or_ne (mu.restrict (Ω : Set E)) 0 with h0 | h0
    · rw [norm_eq_zero_of_restrict_eq_zero h0 u, norm_eq_zero_of_restrict_eq_zero h0 v,
        mul_zero, mul_zero, zero_mul, zero_mul]
    · have := ae_neBot.2 h0
      rw [max_eq_left ((norm_nonneg _).trans hR.exists.choose_spec),
        max_eq_left ((norm_nonneg _).trans hS.exists.choose_spec)]
  refine ⟨restrictL le_top k w, ?_, ?_⟩
  · filter_upwards [value_restrictL_ae le_top k w, ae_restrict_of_ae hw, hg, hg']
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  calc ‖restrictL le_top k w‖ ≤ C₀ * (max R 0 * ‖g'‖ + ‖g‖ * max S 0) :=
        (norm_restrictL_le le_top k w).trans hwC
    _ ≤ C₀ * (max R 0 * (C₁ * ‖v‖) + C₁ * ‖u‖ * max S 0) := by
        gcongr
    _ = C₀ * C₁ * (R * ‖v‖ + ‖u‖ * S) := by
        rw [← hRS]
        ring

/-- **The Moser estimate for finite products in `W^{k,p}(E) ∩ L^∞`.** Let `1 ≤ p ≤ ∞` and let `s`
be a nonempty finite set of indices. There is a constant `C ≥ 0` such that for every family
`u l ∈ W^{k,p}(E)` with `|u l| ≤ R l` almost everywhere for `l ∈ s`, the pointwise product of the
values of the `u l`, `l ∈ s`, is the value of some `w ∈ W^{k,p}(E)` with

`‖w‖ ≤ C ∑_{l ∈ s} ‖u l‖ ∏_{l' ∈ s, l' ≠ l} R l'`.

Each term involves the Sobolev norm of only one factor; for two factors this is
`TauCeti.Wkp.exists_value_ae_eq_mul_and_norm_le_of_ae_bound`. -/
theorem exists_value_ae_eq_prod_and_norm_le_of_ae_bound (k : ℕ)
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → Wkp mu ⊤ p k) {R : ι → ℝ},
      (∀ l ∈ s, ∀ᵐ x ∂mu, ‖value k (u l) x‖ ≤ R l) →
      ∃ w : Wkp mu ⊤ p k, (value k w : E → ℝ) =ᵐ[mu] (fun x ↦ ∏ l ∈ s, value k (u l) x) ∧
        ‖w‖ ≤ C * ∑ l ∈ s, ‖u l‖ * ∏ l' ∈ s.erase l, R l' := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨1, zero_le_one, fun u R _ ↦ ⟨u a, .of_forall fun x ↦ by simp, by simp⟩⟩
  | cons a t hat _ ih =>
    obtain ⟨C, -, hC⟩ := ih
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_value_ae_eq_mul_and_norm_le_of_ae_bound (mu := mu) (p := p) k
    refine ⟨C₂ * max C 1, by positivity, fun u R hR ↦ ?_⟩
    have hR0 (l : ι) (hl : l ∈ Finset.cons a t hat) : 0 ≤ R l :=
      (norm_nonneg _).trans (hR l hl).exists.choose_spec
    have hRt (l : ι) (hl : l ∈ t) := hR l (Finset.mem_cons_of_mem hl)
    obtain ⟨v, hv, hvn⟩ := hC u hRt
    -- The product over `t` is bounded by the product of the bounds.
    have hvR : ∀ᵐ x ∂mu, ‖value k v x‖ ≤ ∏ l ∈ t, R l := by
      filter_upwards [hv, (Filter.eventually_all_finset t).2 hRt] with x hx hxR
      rw [hx, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hxR
    obtain ⟨w, hw, hwn⟩ := hC₂ (u a) v (hR a (Finset.mem_cons_self a t)) hvR
    refine ⟨w, ?_, hwn.trans ?_⟩
    · filter_upwards [hw, hv] with x h₁ h₂
      rw [h₁, h₂, Finset.prod_cons]
    -- Splitting off `a`, the sum for `cons a t` is `‖u a‖ ∏_t R + R a ∑_{l ∈ t} ‖u l‖ ∏ R`.
    have hsplit : ∑ l ∈ Finset.cons a t hat, ‖u l‖ * ∏ l' ∈ (Finset.cons a t hat).erase l, R l' =
        ‖u a‖ * ∏ l ∈ t, R l + R a * ∑ l ∈ t, ‖u l‖ * ∏ l' ∈ t.erase l, R l' := by
      rw [Finset.sum_cons, Finset.erase_cons, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.erase_cons_of_ne _ (by rintro rfl; exact hat hl), Finset.prod_cons]
      ring
    have hS : 0 ≤ ∑ l ∈ t, ‖u l‖ * ∏ l' ∈ t.erase l, R l' :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun l' hl' ↦
        hR0 l' (Finset.mem_cons_of_mem (Finset.mem_of_mem_erase hl')))
    have hP : 0 ≤ ∏ l ∈ t, R l := Finset.prod_nonneg fun l hl ↦ hR0 l (Finset.mem_cons_of_mem hl)
    have hRa := hR0 a (Finset.mem_cons_self a t)
    have h₁ : R a * ‖v‖ ≤ R a * (max C 1 * ∑ l ∈ t, ‖u l‖ * ∏ l' ∈ t.erase l, R l') :=
      mul_le_mul_of_nonneg_left (hvn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)) hRa
    have h₂ : ‖u a‖ * ∏ l ∈ t, R l ≤ max C 1 * (‖u a‖ * ∏ l ∈ t, R l) :=
      le_mul_of_one_le_left (by positivity) (le_max_right _ _)
    rw [hsplit]
    calc C₂ * (R a * ‖v‖ + ‖u a‖ * ∏ l ∈ t, R l)
        ≤ C₂ * (R a * (max C 1 * ∑ l ∈ t, ‖u l‖ * ∏ l' ∈ t.erase l, R l') +
            max C 1 * (‖u a‖ * ∏ l ∈ t, R l)) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC₂0
      _ = C₂ * max C 1 * (‖u a‖ * ∏ l ∈ t, R l +
            R a * ∑ l ∈ t, ‖u l‖ * ∏ l' ∈ t.erase l, R l') := by ring

/-- **Interior Moser estimate for finite products in `W^{k,p}(Ω)`.** Let `1 ≤ p ≤ ∞`, let `Ω` be
open, let `Q` be open with compact closure inside `Ω`, and let `s` be a nonempty finite set of
indices. There is a constant `C ≥ 0` such that for every family `u l ∈ W^{k,p}(Ω)` with
`|u l| ≤ R l` almost everywhere on `Ω` for `l ∈ s`, the pointwise product of the values of the
`u l`, `l ∈ s`, restricted to `Q` is the value of some `w ∈ W^{k,p}(Q)` with

`‖w‖ ≤ C ∑_{l ∈ s} ‖u l‖ ∏_{l' ∈ s, l' ≠ l} R l'`.

No regularity of `∂Ω` is assumed. -/
theorem exists_value_ae_eq_prod_and_norm_le_of_isCompact_closure_of_ae_bound
    (k : ℕ) {Ω Q : Opens E} (hQc : IsCompact (closure (Q : Set E)))
    (hQΩ : closure (Q : Set E) ⊆ Ω) {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → Wkp mu Ω p k) {R : ι → ℝ},
      (∀ l ∈ s, ∀ᵐ x ∂mu.restrict Ω, ‖value k (u l) x‖ ≤ R l) →
      ∃ w : Wkp mu Q p k, (value k w : E → ℝ) =ᵐ[mu.restrict (Q : Set E)]
        (fun x ↦ ∏ l ∈ s, value k (u l) x) ∧
        ‖w‖ ≤ C * ∑ l ∈ s, ‖u l‖ * ∏ l' ∈ s.erase l, R l' := by
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_value_ae_eq_prod_and_norm_le_of_ae_bound (mu := mu) (p := p) k hs
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_value_ae_eq_of_isCompact_closure (mu := mu) (p := p) hQc hQΩ k
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, fun u R hR ↦ ?_⟩
  rcases eq_or_ne (mu.restrict (Ω : Set E)) 0 with h0 | h0
  · -- If `Ω` is null, so is `Q`, and every element of `W^{k,p}(Ω)` vanishes.
    have hQ0 : mu.restrict (Q : Set E) = 0 :=
      Measure.restrict_eq_zero.2 (measure_mono_null (subset_closure.trans hQΩ)
        (Measure.restrict_eq_zero.1 h0))
    refine ⟨0, Filter.EventuallyEq.filter_mono Filter.eventually_bot (by rw [hQ0, ae_zero]), ?_⟩
    simp [norm_eq_zero_of_restrict_eq_zero h0]
  have := ae_neBot.2 h0
  have hR0 (l : ι) (hl : l ∈ s) : 0 ≤ R l := (norm_nonneg _).trans (hR l hl).exists.choose_spec
  -- Extend each `u l` from `Q` to a bounded element of `W^{k,p}(E)`.
  choose g hg hgC hgR using fun l ↦ hC₁ (u l)
  obtain ⟨w, hw, hwC⟩ := hC₀ g fun l hl ↦ hgR l (R l) (hR0 l hl) (hR l hl)
  refine ⟨restrictL le_top k w, ?_, ?_⟩
  · filter_upwards [value_restrictL_ae le_top k w, ae_restrict_of_ae hw,
      (Filter.eventually_all_finset s).2 fun l _ ↦ hg l] with x h₁ h₂ h₃
    rw [h₁, h₂]
    exact Finset.prod_congr rfl h₃
  calc ‖restrictL le_top k w‖ ≤ C₀ * ∑ l ∈ s, ‖g l‖ * ∏ l' ∈ s.erase l, R l' :=
        (norm_restrictL_le le_top k w).trans hwC
    _ ≤ C₀ * ∑ l ∈ s, C₁ * ‖u l‖ * ∏ l' ∈ s.erase l, R l' := by
        gcongr with l
        · exact Finset.prod_nonneg fun l' hl' ↦ hR0 l' (Finset.mem_of_mem_erase hl')
        · exact hgC l
    _ = C₀ * C₁ * ∑ l ∈ s, ‖u l‖ * ∏ l' ∈ s.erase l, R l' := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring

end Wkp

end TauCeti
