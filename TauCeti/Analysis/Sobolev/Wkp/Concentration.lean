/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompactSupport
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Concentrating bumps and the critical Sobolev embedding

Let `E` be a real inner product space of dimension `n ≥ 1` and `Ω ⊆ E` a nonempty open set. In
the critical case `k = n + l` of the Sobolev embedding theorem, `W^{k,1}(ℝⁿ)` embeds continuously
into the functions whose derivatives up to order `l` are bounded and continuous, while for
`k > n + l` the embedding of functions supported in a fixed compact set is compact. This file
shows that compactness fails in the critical case, already for functions supported in an
arbitrarily small ball inside `Ω`: the unit ball of `W^{n+l,1}(Ω)` is not relatively compact for
the uniform norm of the `l`-th derivative.

The example is a concentrating bump. For a smooth compactly supported `φ` and `0 < ε ≤ 1`,

`u_ε(x) = ε ^ l φ(ε⁻¹ (x - x₀))`

has `l`-th derivative `D^l u_ε(x) = D^l φ(ε⁻¹ (x - x₀))`, of the same uniform norm as `D^l φ`,
while the `L¹` norm of its `i`-th derivative is `ε ^ (n + l - i)` times that of `D^i φ`. So the
`W^{n+l,1}` norms stay bounded as `ε → 0`, but the `l`-th derivatives concentrate at `x₀`. Taking
`ε = θ ^ j` for a small ratio `θ` and evaluating at a point where `D^l φ` does not vanish, the
`l`-th derivatives of different members of the sequence are a fixed distance apart in the uniform
norm (`TauCeti.Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub`).

Consequently no continuous linear map from `W^{n+l,1}(Ω)` to bounded continuous functions that
sends a test function to its `l`-th derivative is a compact operator
(`TauCeti.Wkp.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_iteratedFDeriv`). At `l = 0` this
says that the critical embedding `W^{n,1}(Ω) → C⁰` is not compact
(`TauCeti.Wkp.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq`). The construction is local, as
the bumps live in an arbitrarily small ball inside `Ω`, so it applies to bounded `Ω`; transport to
compact manifolds is not done here.

The same concentration shows that the Sobolev embedding `W^{1,p}_0(Ω) → L^{p⋆}(Ω)`, where
`1 ≤ p` and `1/p⋆ + 1/n = 1/p`, is not compact. Here the bumps are

`u_ε(x) = ε ^ (1 - n / p) φ(ε⁻¹ (x - x₀))`,

whose gradient has the `Lᵖ` norm of `Dφ` and which have the `L^{p⋆}` norm of `φ`, while their
`Lᵖ` norm is `ε` times that of `φ`; so the `W^{1,p}` norms stay bounded. For a profile `φ`
carried by the annulus `r / 4 ≤ ‖z‖ ≤ 3 r / 4` and the scales `ε = 4⁻¹ ^ j`, different bumps have
disjoint supports, so they are a fixed distance apart in `L^{p⋆}`
(`TauCeti.W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub`). Consequently
no continuous linear map from `W^{1,p}(Ω)` to `L^{p⋆}(Ω)` that is the identity on test functions is
compact (`TauCeti.W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq`), and the Sobolev
embedding of `W^{1,p}_0(Ω)` is not compact (`TauCeti.W1p0.not_isCompactOperator_sobolevEmbeddingL`),
on every nonempty open `Ω`, bounded or not. On a bounded Lipschitz domain the inclusion
`W^{1,p}(Ω) → L^q(Ω)` is compact for every `q < p⋆`
(`TauCeti.W1p.exists_isCompactOperator_of_isLipschitzDomainWith`), so compactness is lost exactly
at the critical exponent.

## Main results

* `TauCeti.Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub`: a sequence of
  test functions in the unit ball of `W^{n+l,1}(Ω)` whose `l`-th derivatives are pairwise
  uniformly separated.
* `TauCeti.Wkp.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_iteratedFDeriv`: the critical
  map `W^{n+l,1}(Ω) → C^l` is not compact.
* `TauCeti.Wkp.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq`: the critical map
  `W^{n,1}(Ω) → C⁰` is not compact.
* `TauCeti.W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub`: a sequence of
  test functions in the unit ball of `W^{1,p}(Ω)` that are pairwise separated in `L^{p⋆}(Ω)`.
* `TauCeti.W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq`: the critical map
  `W^{1,p}(Ω) → L^{p⋆}(Ω)` is not compact.
* `TauCeti.W1p0.not_isCompactOperator_sobolevEmbeddingL`: the Sobolev embedding
  `W^{1,p}_0(Ω) → L^{p⋆}(Ω)` is not compact.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  Theorem 4.12 (the critical embedding `W^{n,1} → C⁰` and the Sobolev embedding
  `W^{1,p} → L^{p⋆}`) and Theorem 6.3 together with the remarks following it (compactness requires
  a strict margin).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace Metric Module
open scoped ContDiff Distributions ENNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Rescaled profiles -/

/-- The iterated derivatives of the rescaled profile `ε ^ l φ(ε⁻¹ (· - x₀))` are `ε ^ l` times
those of `φ(ε⁻¹ ·)`, translated by `x₀`. -/
private theorem iteratedFDeriv_concentrate {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (ε : ℝ)
    (l i : ℕ) (x₀ : E) :
    (iteratedFDeriv ℝ i fun y => ε ^ l * φ (ε⁻¹ • (y - x₀))) =
      ε ^ l • ((iteratedFDeriv ℝ i fun z => φ (ε⁻¹ • z)) ∘ (· - x₀)) := by
  ext1 x
  have hgx : ContDiffAt ℝ i (fun y => φ (ε⁻¹ • (y - x₀))) x :=
    ((hφ.comp ((contDiff_id.sub contDiff_const).const_smul _)).of_le
      (by exact_mod_cast le_top)).contDiffAt
  simp_rw [← smul_eq_mul (ε ^ l)]
  rw [iteratedFDeriv_const_smul_apply' hgx,
    iteratedFDeriv_comp_sub (f := fun z => φ (ε⁻¹ • z)) i x₀ x, Pi.smul_apply,
    Function.comp_apply]

/-! ### The concentrating sequence -/

/-- A nonzero test function on `ball 0 r` whose support lies in the closed annulus
`r / 4 ≤ ‖z‖ ≤ 3 r / 4`. -/
private theorem exists_annulus_profile [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ}
    (hr : 0 < r) :
    ∃ φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ), (φ : E → ℝ) ≠ 0 ∧
      ∀ z ∈ tsupport (φ : E → ℝ), r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * r / 4 := by
  -- A bump of outer radius `r / 4` centred at a point `a` with `‖a‖ = r / 2`.
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  set a : E := (r / (2 * ‖v‖)) • v
  have ha : ‖a‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  let b : ContDiffBump a := ⟨r / 8, r / 4, by positivity, by linarith⟩
  have hne : (b : E → ℝ) ≠ 0 := fun h => by
    simpa [h] using b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hann (z : E) (hz : z ∈ tsupport (b : E → ℝ)) : r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * r / 4 := by
    have hb : b.rOut = r / 4 := rfl
    rw [b.tsupport_eq, mem_closedBall, dist_eq_norm, hb] at hz
    constructor <;> linarith [norm_le_norm_add_norm_sub' a z, norm_sub_rev a z,
      norm_le_norm_add_norm_sub' z a]
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, fun z hz => ?_⟩, hne, hann⟩
  rw [TopologicalSpace.Opens.coe_mk, mem_ball_zero_iff]
  linarith [(hann z hz).2]

/-- A test function on `ball 0 r` whose `l`-th derivative does not vanish at some nonzero point
`y` with `‖y‖ < r`. -/
private theorem exists_profile [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 < r)
    (l : ℕ) :
    ∃ φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ), ∃ y : E, 0 < ‖y‖ ∧ ‖y‖ < r ∧
      iteratedFDeriv ℝ l φ y ≠ 0 := by
  obtain ⟨φ, hne, hann⟩ := exists_annulus_profile (E := E) hr
  obtain ⟨y, hy⟩ := HasCompactSupport.exists_iteratedFDeriv_ne_zero (n := l)
    (φ.contDiff.of_le (by exact_mod_cast le_top)) φ.hasCompactSupport hne
  -- A point where a derivative of `φ` does not vanish lies in the annulus carrying `φ`.
  have hy' := hann y <| by
    by_contra h
    exact hy (image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_iteratedFDeriv_subset l h'))
  exact ⟨φ, y, by linarith [hy'.1], by linarith [hy'.2], hy⟩

/-- The rescaled profile `y ↦ ε ^ l φ(ε⁻¹ (y - x₀))` as a test function on `Ω`, for a test
function `φ` on `ball 0 r`, `ball x₀ r ⊆ Ω` and `0 < ε ≤ 1`: the profile dilated by `ε` and
translated by `x₀`. -/
private def concentrate {r : ℝ} {x₀ : E} {Omega : Opens E} (hΩ : ball x₀ r ⊆ Omega)
    (φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (l : ℕ) :
    𝓓(Omega, ℝ) :=
  ε ^ l • translateTestFunction (V := ⟨ball (0 : E) r, isOpen_ball⟩) (h := x₀)
    (show MapsTo (· + x₀) (ball (0 : E) r) Omega from fun z hz => hΩ <| by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff])
    (dilateTestFunction (V := ⟨ball (0 : E) r, isOpen_ball⟩) h0.ne'
      (show MapsTo (ε • ·) (ball (0 : E) r) (ball 0 r) from fun z hz => by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h0.le]
        exact (mul_le_of_le_one_left (norm_nonneg z) h1).trans_lt (mem_ball_zero_iff.1 hz)) φ)

private theorem coe_concentrate {r : ℝ} {x₀ : E} {Omega : Opens E} (hΩ : ball x₀ r ⊆ Omega)
    (φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (l : ℕ) :
    (concentrate hΩ φ h0 h1 l : E → ℝ) = fun y => ε ^ l * φ (ε⁻¹ • (y - x₀)) := by
  ext y
  rw [concentrate, FunLike.coe_smul, Pi.smul_apply, translateTestFunction_apply,
    dilateTestFunction_apply, smul_eq_mul]

/-- The `l`-th derivative of the rescaled profile is `D^l φ(ε⁻¹ (y - x₀))`: the factor `ε ^ l`
exactly compensates the rescaling. -/
private theorem iteratedFDeriv_concentrate_self {r : ℝ} {x₀ : E} {Omega : Opens E}
    (hΩ : ball x₀ r ⊆ Omega) (φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ)) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1) (l : ℕ) (y : E) :
    iteratedFDeriv ℝ l (concentrate hΩ φ h0 h1 l) y =
      iteratedFDeriv ℝ l φ (ε⁻¹ • (y - x₀)) := by
  rw [coe_concentrate, iteratedFDeriv_concentrate φ.contDiff, Pi.smul_apply, Function.comp_apply,
    iteratedFDeriv_comp_const_smul_apply]
  simp [smul_smul, h0.ne']

/-- Two rescaled profiles at scales `δ` and `ε` are separated at `x₀ + ε • y`: the first has
`l`-th derivative `D^l φ(y)` there, and the second vanishes there as soon as `δ⁻¹ ε y` lies
outside `ball 0 r`. -/
private theorem norm_iteratedFDeriv_concentrate_sub {r : ℝ} {x₀ : E} {Omega : Opens E}
    (hΩ : ball x₀ r ⊆ Omega) (φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ)) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (l : ℕ) {y : E} (hy : r ≤ δ⁻¹ * ε * ‖y‖) :
    ‖iteratedFDeriv ℝ l (concentrate hΩ φ hε0 hε1 l) (x₀ + ε • y) -
        iteratedFDeriv ℝ l (concentrate hΩ φ hδ0 hδ1 l) (x₀ + ε • y)‖ =
      ‖iteratedFDeriv ℝ l φ y‖ := by
  have hzero : iteratedFDeriv ℝ l φ (δ⁻¹ • (ε • y)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h' : δ⁻¹ • (ε • y) ∈ ball (0 : E) r :=
      φ.tsupport_subset (tsupport_iteratedFDeriv_subset l h)
    rw [mem_ball_zero_iff, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h'
    linarith
  simp only [iteratedFDeriv_concentrate_self, add_sub_cancel_left, inv_smul_smul₀ hε0.ne', hzero,
    sub_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
  [mu.IsAddHaarMeasure]

/-- The `L¹` norm of the `i`-th derivative of the rescaled profile `ε ^ l φ(ε⁻¹ (· - x₀))` is
`ε ^ l ε ^ (n - i)` times that of `D^i φ`. -/
private theorem lpNorm_iteratedFDeriv_concentrate {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε : ℝ}
    (hε : 0 < ε) (l i : ℕ) (x₀ : E) :
    lpNorm (iteratedFDeriv ℝ i fun y => ε ^ l * φ (ε⁻¹ • (y - x₀))) 1 mu =
      ε ^ l * ε ^ ((finrank ℝ E : ℝ) - i) * lpNorm (iteratedFDeriv ℝ i φ) 1 mu := by
  have hg : ContDiff ℝ ∞ fun z : E => φ (ε⁻¹ • z) := hφ.comp (contDiff_const_smul _)
  rw [iteratedFDeriv_concentrate hφ, ← toReal_eLpNorm,
    eLpNorm_const_smul (ε ^ l) ((iteratedFDeriv ℝ i fun z => φ (ε⁻¹ • z)) ∘ (· - x₀)) 1 mu,
    eLpNorm_comp_measurePreserving
      ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
      (measurePreserving_sub_right mu x₀),
    Measure.eLpNorm_iteratedFDeriv_comp_inv_smul mu (hφ.of_le (by exact_mod_cast le_top)) hε.ne']
  simp [ENNReal.toReal_mul, toReal_eLpNorm, abs_of_pos hε, mul_assoc, Real.rpow_nonneg hε.le]

/-- For `0 < ε ≤ 1` and `i ≤ n + l`, the scaling factor `ε ^ l ε ^ (n - i) = ε ^ (n + l - i)` is
at most one. -/
private theorem pow_mul_rpow_sub_le_one {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {l i n : ℕ}
    (hi : i ≤ n + l) : ε ^ l * ε ^ ((n : ℝ) - i) ≤ 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add h0]
  have hi' : (i : ℝ) ≤ n + l := by exact_mod_cast hi
  exact Real.rpow_le_one h0.le h1 (by linarith)

/-- The `W^{n+l,1}(Ω)` norm of the rescaled profile is at most the sum of the `L¹` norms of the
derivatives of `φ` of orders `0` through `n + l`, uniformly in `0 < ε ≤ 1`. -/
private theorem norm_ofTestFunctionₗ_concentrate_le {r : ℝ} {x₀ : E} {Omega : Opens E}
    (hΩ : ball x₀ r ⊆ Omega) (φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ)) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1) (l : ℕ) :
    ‖Wkp.ofTestFunctionₗ (mu := mu) (p := 1) (finrank ℝ E + l) (concentrate hΩ φ h0 h1 l)‖ ≤
      ∑ i ∈ Finset.range (finrank ℝ E + l + 1), lpNorm (iteratedFDeriv ℝ i φ) 1 mu := by
  refine (Wkp.norm_ofTestFunctionₗ_le_sum_lpNorm_iteratedFDeriv _ _).trans
    (Finset.sum_le_sum fun i hi => ?_)
  rw [coe_concentrate, lpNorm_iteratedFDeriv_concentrate φ.contDiff h0]
  exact mul_le_of_le_one_left lpNorm_nonneg
    (pow_mul_rpow_sub_le_one h0 h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- The unnormalized concentrating sequence: test functions bounded in `W^{n+l,1}(Ω)` whose
`l`-th derivatives are separated for every pair of indices `i < j`. -/
private theorem exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub_of_lt
    [Nontrivial E] {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty) (l : ℕ) :
    ∃ (w : ℕ → 𝓓(Omega, ℝ)) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
      (∀ j, ‖Wkp.ofTestFunctionₗ (mu := mu) (p := 1) (finrank ℝ E + l) (w j)‖ ≤ C) ∧
      ∀ i j, i < j → ∃ x, c ≤ ‖iteratedFDeriv ℝ l (w i) x - iteratedFDeriv ℝ l (w j) x‖ := by
  -- A ball `ball x₀ r ⊆ Ω` and a profile on `ball 0 r`.
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨φ, y, hy0, hyr, hy⟩ := exists_profile (E := E) hr l
  -- The scales `θ ^ j` with ratio `θ = ‖y‖ / r < 1`.
  set θ := ‖y‖ / r
  have hθ0 : 0 < θ := div_pos hy0 hr
  have hθ1 : θ ≤ 1 := (div_le_one hr).2 hyr.le
  have hε0 (j : ℕ) : 0 < θ ^ j := pow_pos hθ0 j
  have hε1 (j : ℕ) : θ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1
  refine ⟨fun j => concentrate hball φ (hε0 j) (hε1 j) l, _,
    ‖iteratedFDeriv ℝ l φ y‖, Finset.sum_nonneg fun _ _ => lpNorm_nonneg,
    norm_pos_iff.2 hy, fun j => norm_ofTestFunctionₗ_concentrate_le hball φ _ _ l,
    fun i j hij => ⟨x₀ + θ ^ i • y,
      (norm_iteratedFDeriv_concentrate_sub hball φ _ _ _ _ l ?_).ge⟩⟩
  -- At `x₀ + θ ^ i • y` the `j`-th profile vanishes: `θ ^ j ≤ θ ^ i θ` and `r θ = ‖y‖` give
  -- `(θ ^ j)⁻¹ θ ^ i ‖y‖ ≥ r`.
  have hθj : θ ^ j ≤ θ ^ i * θ := by
    rw [← Nat.add_sub_cancel' hij.le, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hθ0.le hθ1 (by omega)) (hε0 i).le
  have hrθ : r * θ = ‖y‖ := mul_div_cancel₀ _ hr.ne'
  rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (hε0 j), ← hrθ]
  nlinarith [hε0 i]

namespace Wkp

/-- **Concentrating bumps.** In a nonempty open set `Ω` of a space of dimension `n ≥ 1`, there is
a sequence of test functions in the closed unit ball of `W^{n+l,1}(Ω)` whose `l`-th derivatives
are pairwise separated by a fixed positive distance in the uniform norm. -/
theorem exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub [Nontrivial E]
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty) (l : ℕ) :
    ∃ (u : ℕ → 𝓓(Omega, ℝ)) (c : ℝ), 0 < c ∧
      (∀ j, ‖ofTestFunctionₗ (mu := mu) (p := 1) (finrank ℝ E + l) (u j)‖ ≤ 1) ∧
      ∀ i j, i ≠ j → ∃ x, c ≤ ‖iteratedFDeriv ℝ l (u i) x - iteratedFDeriv ℝ l (u j) x‖ := by
  obtain ⟨w, C, c, hC, hc, hw, hsep⟩ :=
    exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub_of_lt (mu := mu) hΩ l
  -- Normalize by `(C + 1)⁻¹`, and treat `j < i` by symmetry of the distance.
  have hpos : 0 ≤ (C + 1)⁻¹ := by positivity
  have hsmul (k : ℕ) (x : E) : iteratedFDeriv ℝ l ((C + 1)⁻¹ • w k : 𝓓(Omega, ℝ)) x =
      (C + 1)⁻¹ • iteratedFDeriv ℝ l (w k) x := by
    rw [FunLike.coe_smul]
    exact iteratedFDeriv_const_smul_apply
      (((w k).contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)
  refine ⟨fun j => (C + 1)⁻¹ • w j, (C + 1)⁻¹ * c, mul_pos (by positivity) hc, fun j => ?_,
    fun i j hij => ?_⟩
  · rw [map_smul, norm_smul, Real.norm_of_nonneg hpos, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hw j).trans (le_add_of_nonneg_right zero_le_one)
  · obtain ⟨x, hx⟩ : ∃ x, c ≤ ‖iteratedFDeriv ℝ l (w i) x - iteratedFDeriv ℝ l (w j) x‖ := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hsep i j h
      · simpa only [norm_sub_rev] using hsep j i h
    refine ⟨x, ?_⟩
    rw [hsmul, hsmul, ← smul_sub, norm_smul, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left hx hpos

/-- **The critical embedding `W^{n+l,1}(Ω) → C^l` is not compact.** In a nonempty open set `Ω` of
a space of dimension `n ≥ 1`, no continuous linear map from `W^{n+l,1}(Ω)` to bounded continuous
functions with values in `l`-multilinear maps that sends each test function to its `l`-th
derivative is a compact operator. -/
theorem not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_iteratedFDeriv [Nontrivial E]
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty) {l : ℕ}
    (T : Wkp mu Omega 1 (finrank ℝ E + l) →L[ℝ] E →ᵇ (E [×l]→L[ℝ] ℝ))
    (hT : ∀ (ψ : 𝓓(Omega, ℝ)) (x : E),
      T (ofTestFunctionₗ (finrank ℝ E + l) ψ) x = iteratedFDeriv ℝ l ψ x) :
    ¬ IsCompactOperator T := by
  intro hK
  obtain ⟨u, c, hc, hu, hsep⟩ :=
    exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub (mu := mu) hΩ l
  obtain ⟨i, j, hij, hlt⟩ := hK.exists_dist_lt_of_norm_le hu hc
  obtain ⟨x, hx⟩ := hsep i j hij.ne
  have h := BoundedContinuousFunction.dist_coe_le_dist
    (f := T (ofTestFunctionₗ (finrank ℝ E + l) (u i)))
    (g := T (ofTestFunctionₗ (finrank ℝ E + l) (u j))) x
  rw [hT, hT, dist_eq_norm] at h
  exact (hx.trans h).not_gt hlt

/-- **The critical embedding `W^{n,1}(Ω) → C⁰` is not compact.** In a nonempty open set `Ω` of a
space of dimension `n ≥ 1`, no continuous linear map from `W^{n,1}(Ω)` to bounded continuous
functions that is the identity on test functions is a compact operator. -/
theorem not_isCompactOperator_of_apply_ofTestFunctionₗ_eq [Nontrivial E] {Omega : Opens E}
    (hΩ : (Omega : Set E).Nonempty) (T : Wkp mu Omega 1 (finrank ℝ E) →L[ℝ] E →ᵇ ℝ)
    (hT : ∀ (ψ : 𝓓(Omega, ℝ)) (x : E), T (ofTestFunctionₗ (finrank ℝ E) ψ) x = ψ x) :
    ¬ IsCompactOperator T := by
  -- Identify `ℝ` with the `0`-multilinear maps and apply the `l = 0` case of the `C^l` statement.
  let g : ℝ →L[ℝ] E [×0]→L[ℝ] ℝ := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
  refine fun hK => not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_iteratedFDeriv (l := 0) hΩ
    ((g.compLeftContinuousBounded E).comp T) (fun ψ x => ?_)
    (by rw [ContinuousLinearMap.coe_comp]; exact hK.clm_comp _)
  rw [iteratedFDeriv_zero_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply, Function.comp_apply]
  -- The order `finrank ℝ E + 0` must match the domain of `T`, so `rw [Nat.add_zero]` gives an
  -- ill-typed motive; `hT` applies up to the definitional equality `finrank ℝ E + 0 = finrank ℝ E`.
  exact congrArg g (hT ψ x)

end Wkp

/-! ### The critical embedding `W^{1,p}_0(Ω) → L^{p⋆}(Ω)` -/

section FirstOrder

variable {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The rescaled profile `y ↦ (κ ε ^ a) • u(ε⁻¹ (y - x₀))` of a continuous `u`, with `κ ≥ 0` and
`ε > 0`, has `L^q` norm `κ ε ^ (a + n / q)` times that of `u`. -/
private theorem eLpNorm_smul_comp_inv_smul_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} (hu : Continuous u) {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε)
    (a : ℝ) (x₀ : E) (q : ℝ≥0∞) :
    eLpNorm (fun y => (κ * ε ^ a) • u (ε⁻¹ • (y - x₀))) q mu =
      ENNReal.ofReal (κ * ε ^ (a + finrank ℝ E / q.toReal)) * eLpNorm u q mu := by
  have hg : Continuous fun z : E => ε ^ (-(-a)) • u (ε⁻¹ • z) := by fun_prop
  have hfun : (fun y => (κ * ε ^ a) • u (ε⁻¹ • (y - x₀))) =
      κ • ((fun z => ε ^ (-(-a)) • u (ε⁻¹ • z)) ∘ (· - x₀)) := by
    ext y
    rw [Pi.smul_apply, Function.comp_apply, neg_neg, mul_smul]
  rw [hfun, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    (measurePreserving_sub_right mu x₀), Measure.eLpNorm_rpow_neg_smul_comp_inv_smul mu u hε,
    ← mul_assoc, Real.eNorm_eq_ofReal hκ, ← ENNReal.ofReal_mul hκ, sub_neg_eq_add, add_comm]

/-- The rescaled profile `y ↦ κ ε ^ a φ(ε⁻¹ (y - x₀))`, with `κ ≥ 0` and `ε > 0`, has `L^q` norm
`κ ε ^ (a + n / q)` times that of `φ`. -/
private theorem eLpNorm_mul_comp_inv_smul_sub {φ : E → ℝ} (hφ : Continuous φ) {κ : ℝ}
    (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) (x₀ : E) (q : ℝ≥0∞) :
    eLpNorm (fun y => κ * ε ^ a * φ (ε⁻¹ • (y - x₀))) q mu =
      ENNReal.ofReal (κ * ε ^ (a + finrank ℝ E / q.toReal)) * eLpNorm φ q mu :=
  eLpNorm_smul_comp_inv_smul_sub hφ hκ hε a x₀ q

/-- The derivative of the rescaled profile `y ↦ κ ε ^ a φ(ε⁻¹ (y - x₀))`, with `κ ≥ 0` and
`ε > 0`, has `L^q` norm `κ ε ^ (a + n / q - 1)` times that of `Dφ`. -/
private theorem eLpNorm_fderiv_mul_comp_inv_smul_sub {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {κ : ℝ}
    (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) (x₀ : E) (q : ℝ≥0∞) :
    eLpNorm (fderiv ℝ fun y => κ * ε ^ a * φ (ε⁻¹ • (y - x₀))) q mu =
      ENNReal.ofReal (κ * ε ^ (a + finrank ℝ E / q.toReal - 1)) * eLpNorm (fderiv ℝ φ) q mu := by
  -- The chain rule turns the amplitude `κ ε ^ a` into `κ ε ^ (a - 1)`.
  have hfun : (fderiv ℝ fun y => κ * ε ^ a * φ (ε⁻¹ • (y - x₀))) =
      fun y => (κ * ε ^ (a - 1)) • fderiv ℝ φ (ε⁻¹ • (y - x₀)) := by
    ext1 y
    rw [fderiv_const_mul (a := fun y => φ (ε⁻¹ • (y - x₀)))
      (((hφ.differentiable one_ne_zero).comp (differentiable_id.const_smul _)).comp
        (differentiable_id.sub_const x₀)).differentiableAt,
      fderiv_comp_sub (f := fun z => φ (ε⁻¹ • z)), fderiv_comp_smul, smul_smul,
      Real.rpow_sub_one hε.ne', div_eq_mul_inv, mul_assoc]
  rw [hfun, eLpNorm_smul_comp_inv_smul_sub (hφ.continuous_fderiv one_ne_zero) hκ hε,
    sub_add_eq_add_sub]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where the rescaled profile `y ↦ c φ(ε⁻¹ (y - x₀))` of a function `φ` carried by the annulus
`r / 4 ≤ ‖z‖ ≤ 3 r / 4` does not vanish, `y` lies in the rescaled annulus about `x₀`. -/
private theorem mem_annulus_of_mul_comp_inv_smul_sub_ne_zero {φ : E → ℝ} {r : ℝ}
    (hann : ∀ z ∈ tsupport φ, r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * r / 4) {c ε : ℝ} (hε : 0 < ε) {x₀ y : E}
    (h : c * φ (ε⁻¹ • (y - x₀)) ≠ 0) :
    ε * (r / 4) ≤ ‖y - x₀‖ ∧ ‖y - x₀‖ ≤ ε * (3 * r / 4) := by
  have hz := hann _ (subset_tsupport _ (right_ne_zero_of_mul h))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div, le_div_iff₀ hε,
    div_le_iff₀ hε] at hz
  constructor <;> linarith [hz.1, hz.2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a function `φ` carried by the annulus `r / 4 ≤ ‖z‖ ≤ 3 r / 4`, the rescaled profiles
`y ↦ c φ(ε⁻¹ (y - x₀))` at the scales `ε = 4⁻¹ ^ i` and `ε = 4⁻¹ ^ j`, `i ≠ j`, have disjoint
supports. -/
private theorem mul_comp_inv_smul_sub_eq_zero_or {φ : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hann : ∀ z ∈ tsupport φ, r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * r / 4) {i j : ℕ} (hij : i ≠ j) (c d : ℝ)
    (x₀ y : E) :
    c * φ (((4 : ℝ)⁻¹ ^ i)⁻¹ • (y - x₀)) = 0 ∨ d * φ (((4 : ℝ)⁻¹ ^ j)⁻¹ • (y - x₀)) = 0 := by
  have h0 (k : ℕ) : 0 < (4 : ℝ)⁻¹ ^ k := by positivity
  by_contra! h
  have hi := mem_annulus_of_mul_comp_inv_smul_sub_ne_zero hann (h0 i) h.1
  have hj := mem_annulus_of_mul_comp_inv_smul_sub_ne_zero hann (h0 j) h.2
  -- At the larger index `l` the scale is at most a quarter of the scale at the smaller one `k`.
  have key {k l : ℕ} (hkl : k < l) : (4 : ℝ)⁻¹ ^ l ≤ (4 : ℝ)⁻¹ ^ k * 4⁻¹ := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkl
  rcases lt_or_gt_of_ne hij with h | h
  · nlinarith [key h, h0 i]
  · nlinarith [key h, h0 j]

omit [FiniteDimensional ℝ E] in
/-- If at every point one of two test functions vanishes, the `L^q` distance of their classes is
at least the `L^q` norm of the first. -/
private theorem toReal_eLpNorm_le_norm_testFunctionLp_sub {Omega : Opens E} {q : ℝ≥0∞}
    {f g : 𝓓(Omega, ℝ)} (h : ∀ y, f y = 0 ∨ g y = 0) :
    (eLpNorm f q mu).toReal ≤ ‖testFunctionLp (mu := mu) q f - testFunctionLp (mu := mu) q g‖ := by
  rw [← testFunctionLpₗ_apply, ← testFunctionLpₗ_apply, ← map_sub, testFunctionLpₗ_apply,
    Lp.norm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm]
  refine ENNReal.toReal_mono ((f - g).continuous.memLp_of_hasCompactSupport
    (f - g).hasCompactSupport).eLpNorm_ne_top
    (eLpNorm_mono f.continuous.aestronglyMeasurable fun y => ?_)
  rw [FunLike.coe_sub, Pi.sub_apply]
  rcases h y with h | h <;> simp [h]

/-- A test function equal to the rescaled profile `y ↦ κ ε ^ a φ(ε⁻¹ (y - x₀))`, with `κ ≥ 0`,
`0 < ε ≤ 1` and `a + n / p = 1`, has `W^{1,p}` norm at most `κ (‖φ‖_p + ‖Dφ‖_p)`: the amplitude
`ε ^ a` exactly compensates the rescaling of `Dφ` in `Lᵖ`, and leaves the factor `ε ≤ 1` on `φ`. -/
private theorem enorm_ofTestFunctionₗ_le_of_coe_eq {Omega : Opens E} {ψ : 𝓓(Omega, ℝ)}
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {κ ε a : ℝ} (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ha : a + finrank ℝ E / p.toReal = 1) {x₀ : E}
    (hψ : (ψ : E → ℝ) = fun y => κ * ε ^ a * φ (ε⁻¹ • (y - x₀))) :
    ‖W1p.ofTestFunctionₗ mu Omega p ψ‖ₑ ≤
      ENNReal.ofReal κ * (eLpNorm φ p mu + eLpNorm (fderiv ℝ φ) p mu) := by
  refine (W1p.enorm_le_enorm_value_add_enorm_gradient _).trans ?_
  rw [W1p.value_ofTestFunctionₗ, enorm_testFunctionLp_eq_eLpNorm, W1p.gradient_ofTestFunctionₗ,
    enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv, hψ,
    eLpNorm_mul_comp_inv_smul_sub hφ.continuous hκ hε0, ha, Real.rpow_one,
    eLpNorm_fderiv_mul_comp_inv_smul_sub hφ hκ hε0, ha, sub_self, Real.rpow_zero, mul_one,
    mul_add]
  gcongr
  exact mul_le_of_le_one_right hκ hε1

/-- **Concentrating bumps in `W^{1,p}`.** Let `1 ≤ p` and let `p⋆` be the Sobolev exponent,
`1/p⋆ + 1/n = 1/p`, where `n` is the dimension. In a nonempty open set `Ω` there is a sequence
of test functions in the closed unit ball of `W^{1,p}(Ω)` that are pairwise separated by a fixed
positive distance in `L^{p⋆}(Ω)`. -/
theorem W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ (u : ℕ → 𝓓(Omega, ℝ)) (c : ℝ), 0 < c ∧
      (∀ j, ‖W1p.ofTestFunctionₗ mu Omega p (u j)‖ ≤ 1) ∧
      ∀ i j, i ≠ j →
        c ≤ ‖testFunctionLp (mu := mu) pstar (u i) - testFunctionLp (mu := mu) pstar (u j)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
  -- A ball `ball x₀ r ⊆ Ω` and a nonzero profile on `ball 0 r` carried by an annulus.
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨φ, hφ0, hann⟩ := exists_annulus_profile (E := E) hr
  have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by exact_mod_cast le_top)
  -- At the scales `ε = 4⁻¹ ^ j`, the amplitude `κ ε ^ a` with `a = 1 - n / p` keeps the norm of
  -- the gradient in `Lᵖ` and the norm in `L^{p⋆}` fixed, and `κ` normalizes the `W^{1,p}` norm.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - finrank ℝ E / p.toReal := ⟨_, rfl⟩
  have hval : a + finrank ℝ E / p.toReal = 1 := by rw [ha]; ring
  have hstar : a + finrank ℝ E / pstar.toReal = 0 := by
    rw [ha]; linarith [natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp0 hexp]
  set C : ℝ≥0∞ := eLpNorm φ p mu + eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu
  have hC : C ≠ (∞ : ℝ≥0∞) := ENNReal.add_ne_top.2
    ⟨(φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top,
      ((hφ1.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv (𝕜 := ℝ))).eLpNorm_ne_top⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (C.toReal + 1)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ by positivity
  have hε0 (j : ℕ) : 0 < (4 : ℝ)⁻¹ ^ j := by positivity
  have hε1 (j : ℕ) : (4 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let u (j : ℕ) : 𝓓(Omega, ℝ) :=
    (κ * ((4 : ℝ)⁻¹ ^ j) ^ a) • concentrate hball φ (hε0 j) (hε1 j) 0
  have hu (j : ℕ) : (u j : E → ℝ) =
      fun y => κ * ((4 : ℝ)⁻¹ ^ j) ^ a * φ (((4 : ℝ)⁻¹ ^ j)⁻¹ • (y - x₀)) :=
    funext fun y => by simp [u, coe_concentrate]
  refine ⟨u, (ENNReal.ofReal κ * eLpNorm φ pstar mu).toReal, ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.ofReal_pos.2 hκ0).ne' fun h => hφ0 ?_)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top),
    fun j => ?_, fun i j hij => ?_⟩
  · exact (Continuous.ae_eq_iff_eq mu φ.continuous continuous_zero).1 ((eLpNorm_eq_zero_iff
      (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne').1 h)
  · -- The `W^{1,p}` norm is at most `κ (‖φ‖_p + ‖Dφ‖_p) = κ C ≤ 1`.
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
      (enorm_ofTestFunctionₗ_le_of_coe_eq hφ1 hκ0.le (hε0 j) (hε1 j) hval (hu j) :
        _ ≤ ENNReal.ofReal κ * C)
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0.le] at h
    refine h.trans ?_
    rw [hκ, inv_mul_le_iff₀ (by positivity)]
    linarith
  · -- The supports of `u i` and `u j` are disjoint, so `‖u i - u j‖_{p⋆} ≥ ‖u i‖_{p⋆}`.
    have hle := toReal_eLpNorm_le_norm_testFunctionLp_sub (mu := mu) (q := pstar) (f := u i)
      (g := u j) fun y => by
        rw [hu i, hu j]
        exact mul_comp_inv_smul_sub_eq_zero_or hr hann hij _ _ x₀ y
    rwa [hu, eLpNorm_mul_comp_inv_smul_sub φ.continuous hκ0.le (hε0 i), hstar, Real.rpow_zero,
      mul_one] at hle

/-- **The critical embedding `W^{1,p}(Ω) → L^{p⋆}(Ω)` is not compact.** Let `1 ≤ p` and let `p⋆`
be the Sobolev exponent, `1/p⋆ + 1/n = 1/p`, where `n` is the dimension. In a nonempty open set
`Ω`, no continuous linear map from `W^{1,p}(Ω)` to `L^{p⋆}(Ω)` that is the identity on test
functions is a compact operator. On a bounded Lipschitz domain with `p⋆ < ∞` such a map exists
(`TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain`), and it is compact into `L^q(Ω)` for
every `q < p⋆` (`TauCeti.W1p.exists_isCompactOperator_of_isLipschitzDomainWith`), so this shows
that the range of Rellich–Kondrachov compactness cannot be extended to `q = p⋆`. -/
theorem W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq {Omega : Opens E}
    (hΩ : (Omega : Set E).Nonempty) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∀ T : W1p mu Omega p →L[ℝ] Lp ℝ pstar (mu.restrict Omega),
      (∀ φ : 𝓓(Omega, ℝ), T (W1p.ofTestFunctionₗ mu Omega p φ) = testFunctionLp pstar φ) →
        ¬ IsCompactOperator T := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  intro T hT hK
  obtain ⟨u, c, hc, hu, hsep⟩ :=
    W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub (mu := mu) hΩ hexp
  obtain ⟨i, j, hij, hlt⟩ := hK.exists_dist_lt_of_norm_le hu hc
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe, hT, hT] at hlt
  exact (hsep i j hij.ne).not_gt hlt

/-- **The Sobolev embedding `W^{1,p}_0(Ω) → L^{p⋆}(Ω)` is not compact.** Let `1 ≤ p` and let `p⋆`
be the finite Sobolev exponent, `1/p⋆ + 1/n = 1/p`, where `n` is the dimension. On every
nonempty open set `Ω`, bounded or not, the Sobolev embedding `TauCeti.W1p0.sobolevEmbeddingL` is
not a compact operator, whereas for bounded `Ω` the value map `W^{1,p}_0(Ω) → Lᵖ(Ω)` is
(`TauCeti.W1p0.isCompactOperator_valueL`). -/
theorem W1p0.not_isCompactOperator_sobolevEmbeddingL {Omega : Opens E}
    (hΩ : (Omega : Set E).Nonempty) (hpstar : pstar ≠ (∞ : ℝ≥0∞))
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ¬ IsCompactOperator (W1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) hpstar hexp) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  intro hK
  obtain ⟨u, c, hc, hu, hsep⟩ :=
    W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub (mu := mu) hΩ hexp
  -- The norm of `W^{1,p}_0(Ω)` is that of `W^{1,p}(Ω)`.
  have hu' (j : ℕ) : ‖(⟨W1p.ofTestFunctionₗ mu Omega p (u j),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (u j)⟩ : W1p0 mu Omega p)‖ ≤ 1 := hu j
  obtain ⟨i, j, hij, hlt⟩ := hK.exists_dist_lt_of_norm_le hu' hc
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe, W1p0.sobolevEmbeddingL_ofTestFunctionₗ,
    W1p0.sobolevEmbeddingL_ofTestFunctionₗ] at hlt
  exact (hsep i j hij.ne).not_gt hlt

end FirstOrder

end TauCeti
