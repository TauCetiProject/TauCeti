/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Algebra.MonoidAlgebra.Order
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Finsupp.Order
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Random walks on groups: convolution powers, return probabilities and the spectral radius

A step distribution on a group `G` is a real function `μ : G → ℝ`, with arbitrary support. The
random walk with steps of law `μ` starts at `1` and multiplies its position on the left by an
independent step at each time, so its position after `n` steps has law the `n`-th convolution
power of `μ` for Mathlib's discrete convolution `μ ⋆ᵣ ν`, whose value at `g` is
`∑' a, μ a * ν (a⁻¹ * g)` (`DiscreteConvolution.ringConvolution_eq_tsum_inv_mul`). This file sets
up the objects through which the walk is studied:

* `TauCeti.convPow μ n`, the convolution power `μ^{*n}`: the point mass at `1` for `n = 0`, and
  `μ ⋆ᵣ μ^{*n}` after it;
* `TauCeti.returnProb μ n = μ^{*n}(1)`, the probability `p_n` of being back at `1` after `n`
  steps;
* `TauCeti.walkSpectralRadius μ = limsup p_n^(1/n)`, the exponential decay rate of the return
  probabilities;
* `TauCeti.IsSymmetricStep μ`: `μ` is nonnegative, has sum `1`, and `μ g⁻¹ = μ g`.

For summable `μ` with sum `m` the convolution powers satisfy `μ^{*(j+n)} = μ^{*j} ⋆ᵣ μ^{*n}`
(`TauCeti.convPow_add`) and `μ^{*n}` has sum `mⁿ` (`HasSum.convPow`). For nonnegative `μ` the
return probabilities are then supermultiplicative (`TauCeti.returnProb_mul_returnProb_le`) and
satisfy `0 ≤ p_n ≤ mⁿ`, so that `p_n^(1/n)` is bounded and `0 ≤ ρ(μ) ≤ m`
(`TauCeti.walkSpectralRadius_nonneg`, `TauCeti.walkSpectralRadius_le`); more generally, for
`0 ≤ r`, a bound `p_n ≤ K rⁿ` for all large `n` gives `ρ(μ) ≤ r`
(`TauCeti.walkSpectralRadius_le_of_returnProb_le_mul_pow`).
The `limsup` of the roots `p_{n k}^(1/(n k))` along the multiples of `n ≠ 0` is at most `ρ(μ)`
(`TauCeti.limsup_returnProb_mul_rpow_le_walkSpectralRadius`), in particular that of the even
roots `p_{2n}^(1/(2n))` (`TauCeti.limsup_returnProb_two_mul_rpow_le_walkSpectralRadius`);
conversely, a bound `r^(2n) ≤ K p_{2n}` for all large `n` gives `r ≤ ρ(μ)`
(`TauCeti.le_walkSpectralRadius_of_pow_le_mul_returnProb`). Moreover `p_j ^ n ≤ p_{j n}`
(`TauCeti.pow_returnProb_le_returnProb_mul`), so `p_n^(1/n) ≤ p_{n k}^(1/(n k))` for `k ≠ 0`
(`TauCeti.returnProb_rpow_inv_le_returnProb_mul_rpow_inv`), in particular
`p_n^(1/n) ≤ p_{2n}^(1/(2n))` (`TauCeti.returnProb_rpow_inv_le_returnProb_two_mul_rpow_inv`),
and every return probability is bounded by the spectral radius, `p_n ≤ ρ(μ)ⁿ`
(`TauCeti.returnProb_le_walkSpectralRadius_pow`).
For symmetric `μ` the convolution powers are symmetric (`TauCeti.convPow_apply_inv`), so that
`p_{2n} = ∑' g, μ^{*n}(g)²` (`TauCeti.returnProb_two_mul`), more generally
`p_{j+n} = ∑' g, μ^{*j}(g) μ^{*n}(g)` (`TauCeti.tsum_convPow_mul_convPow`), and `p_n² ≤ p_{2n}`
(`TauCeti.sq_returnProb_le`); if moreover `μ` is nonnegative and nonzero, then `p_{2n} > 0`
(`TauCeti.returnProb_two_mul_pos`). A symmetric step measure has symmetric step measures as
convolution powers, and spectral radius in `[0, 1]`.

For an element `x` of the monoid algebra `MonoidAlgebra ℝ M`, whose product is convolution of
finitely supported functions, the convolution powers of the coefficient function are the
coefficient functions of the powers of `x` (`MonoidAlgebra.convPow_coeff`), so walks with finitely
supported steps can be computed with ring powers. For nonnegative `x` and a monoid homomorphism `φ`,
the image walk with step `MonoidAlgebra.mapDomain φ x` is back at `1` whenever the original walk
is, so its return probabilities are at least those of `x`
(`MonoidAlgebra.returnProb_coeff_le_returnProb_coeff_mapDomain`) and, since return probabilities
that are eventually greater or equal give a greater or equal spectral radius
(`TauCeti.walkSpectralRadius_le_walkSpectralRadius_of_returnProb_le`), so is its spectral radius
(`MonoidAlgebra.walkSpectralRadius_coeff_le_walkSpectralRadius_coeff_mapDomain`). The image of a
symmetric step measure under a group homomorphism is again one
(`TauCeti.IsSymmetricStep.mapDomain`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.1 and the proof of Proposition 6.6.
* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
-/

public section

open Filter DiscreteConvolution
open scoped DiscreteConvolution Topology

namespace TauCeti

section Monoid

variable {M : Type*} [Monoid M]

/-! ### Convolution powers -/

/-- The convolution powers `μ^{*n}` of a real function on a monoid: the point mass at `1` for
`n = 0`, and `μ^{*(n+1)} = μ ⋆ᵣ μ^{*n}`. For a probability `μ`, `μ^{*n}` is the law of the product
`s_n ⋯ s_1` of `n` independent steps of law `μ`. -/
noncomputable def convPow (μ : M → ℝ) : ℕ → M → ℝ
  | 0 => Set.indicator {1} 1
  | n + 1 => μ ⋆ᵣ convPow μ n

@[simp]
theorem convPow_zero (μ : M → ℝ) : convPow μ 0 = Set.indicator {1} 1 :=
  (rfl)

theorem convPow_succ' (μ : M → ℝ) (n : ℕ) : convPow μ (n + 1) = μ ⋆ᵣ convPow μ n :=
  (rfl)

@[simp]
theorem convPow_one (μ : M → ℝ) : convPow μ 1 = μ := by
  classical
  simp [convPow_succ', Set.indicator_singleton]

theorem convPow_nonneg {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (n : ℕ) (g : M) : 0 ≤ convPow μ n g := by
  induction n generalizing g with
  | zero => by_cases hg : g = 1 <;> simp [hg]
  | succ n ih => exact ringConvolution_nonneg h0 ih g

/-- The `n`-th convolution power of a summable function with sum `m` has sum `m ^ n`. -/
theorem _root_.HasSum.convPow {μ : M → ℝ} {m : ℝ} (hμ : HasSum μ m) (n : ℕ) :
    HasSum (convPow μ n) (m ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, convPow_zero]
    have h1 : Set.indicator ({1} : Set M) (1 : M → ℝ) 1 = 1 := by simp
    exact h1 ▸ hasSum_single 1 fun b hb ↦ Set.indicator_of_notMem hb _
  | succ n ih =>
    have h := hasSum_ringConvolution (f := μ) (g := TauCeti.convPow μ n)
      (by simpa using hμ.summable.abs) (by simpa using ih.summable.abs)
    rwa [hμ.tsum_eq, ih.tsum_eq, ← pow_succ', ← convPow_succ'] at h

theorem _root_.Summable.convPow {μ : M → ℝ} (hμ : Summable μ) (n : ℕ) :
    Summable (convPow μ n) :=
  (hμ.hasSum.convPow n).summable

/-- The convolution powers of a summable function multiply: `μ^{*(j+n)} = μ^{*j} ⋆ᵣ μ^{*n}`. -/
theorem convPow_add {μ : M → ℝ} (hμ : Summable μ) (j n : ℕ) :
    convPow μ (j + n) = convPow μ j ⋆ᵣ convPow μ n := by
  induction j with
  | zero =>
    classical
    simp [Set.indicator_singleton]
  | succ j ih =>
    rw [Nat.add_right_comm, convPow_succ', ih, convPow_succ',
      ringConvolution_assoc_of_summable_norm (by simpa using hμ.abs)
        (by simpa using (hμ.convPow j).abs) (by simpa using (hμ.convPow n).abs)]

theorem convPow_succ {μ : M → ℝ} (hμ : Summable μ) (n : ℕ) :
    convPow μ (n + 1) = convPow μ n ⋆ᵣ μ := by
  rw [convPow_add hμ, convPow_one]

theorem convPow_le_pow {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m) (n : ℕ)
    (g : M) : convPow μ n g ≤ m ^ n :=
  le_hasSum (hμ.convPow n) g fun b _ ↦ convPow_nonneg h0 n b

/-! ### Return probabilities -/

/-- The return probability `p_n = μ^{*n}(1)` of the walk with steps of law `μ`: the probability
that `s_n ⋯ s_1 = 1` for independent steps `s_i` of law `μ`. -/
noncomputable def returnProb (μ : M → ℝ) (n : ℕ) : ℝ :=
  convPow μ n 1

theorem returnProb_def (μ : M → ℝ) (n : ℕ) : returnProb μ n = convPow μ n 1 :=
  (rfl)

@[simp]
theorem returnProb_zero (μ : M → ℝ) : returnProb μ 0 = 1 := by
  simp [returnProb_def]

@[simp]
theorem returnProb_one (μ : M → ℝ) : returnProb μ 1 = μ 1 := by
  simp [returnProb_def]

theorem returnProb_nonneg {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (n : ℕ) : 0 ≤ returnProb μ n :=
  convPow_nonneg h0 n 1

theorem returnProb_le_pow {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m) (n : ℕ) :
    returnProb μ n ≤ m ^ n :=
  convPow_le_pow h0 hμ n 1

/-- The return probabilities of a nonnegative summable function are supermultiplicative:
`p_j p_n ≤ p_{j+n}`, since returning at time `j` and again `n` steps later is one way of
returning at time `j + n`. -/
theorem returnProb_mul_returnProb_le {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (j n : ℕ) : returnProb μ j * returnProb μ n ≤ returnProb μ (j + n) := by
  rw [returnProb_def μ (j + n), convPow_add hμ, ringConvolution_apply]
  -- the term `(1, 1)` of the sum over the factorizations of `1`
  have hsum := convolutionExists_mul_of_summable_norm (f := convPow μ j) (g := convPow μ n)
    (by simpa using (hμ.convPow j).abs)
    (by simpa using (hμ.convPow n).abs) (1 : M)
  simpa [returnProb_def] using hsum.le_tsum ⟨(1, 1), mulFiber_one_mem⟩ fun ab _ ↦
    mul_nonneg (convPow_nonneg h0 j _) (convPow_nonneg h0 n _)

/-- For nonnegative summable `μ`, `p_j ^ n ≤ p_{j n}`: returning at each of the times
`j, 2 j, …, n j` is one way of returning at time `j n`. -/
theorem pow_returnProb_le_returnProb_mul {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (j n : ℕ) : returnProb μ j ^ n ≤ returnProb μ (j * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc returnProb μ j ^ (n + 1) ≤ returnProb μ (j * n) * returnProb μ j := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih (returnProb_nonneg h0 j)
      _ ≤ returnProb μ (j * (n + 1)) := by
          rw [mul_add_one]
          exact returnProb_mul_returnProb_le h0 hμ _ _

/-- For nonnegative summable `μ` and `k ≠ 0`, `p_n^(1/n) ≤ p_{n k}^(1/(n k))`, since
`p_n ^ k ≤ p_{n k}`. -/
theorem returnProb_rpow_inv_le_returnProb_mul_rpow_inv {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    returnProb μ n ^ (n : ℝ)⁻¹ ≤ returnProb μ (n * k) ^ (((n * k : ℕ) : ℝ))⁻¹ := by
  have hp := returnProb_nonneg h0 n
  calc returnProb μ n ^ (n : ℝ)⁻¹ = (returnProb μ n ^ k) ^ (((n * k : ℕ) : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · congr 1
          push_cast
          field_simp
    _ ≤ returnProb μ (n * k) ^ (((n * k : ℕ) : ℝ))⁻¹ := by
        gcongr
        exact pow_returnProb_le_returnProb_mul h0 hμ n k

/-- For nonnegative summable `μ`, `p_n^(1/n) ≤ p_{2n}^(1/(2n))`, since `p_n² ≤ p_{2n}`. -/
theorem returnProb_rpow_inv_le_returnProb_two_mul_rpow_inv {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (n : ℕ) :
    returnProb μ n ^ (n : ℝ)⁻¹ ≤ returnProb μ (2 * n) ^ (((2 * n : ℕ) : ℝ))⁻¹ := by
  simpa only [mul_comm n 2] using
    returnProb_rpow_inv_le_returnProb_mul_rpow_inv h0 hμ n two_ne_zero

/-! ### The spectral radius -/

/-- The spectral radius `ρ(μ) = limsup_n p_n^(1/n)` of the walk with steps of law `μ`, the
exponential decay rate of its return probabilities. It is the real `limsup`, which is `0` for a
sequence that is not bounded above; for nonnegative summable `μ` the sequence is bounded
(`TauCeti.isBoundedUnder_returnProb_rpow`). -/
noncomputable def walkSpectralRadius (μ : M → ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹) atTop

theorem walkSpectralRadius_def (μ : M → ℝ) :
    walkSpectralRadius μ = limsup (fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹) atTop :=
  (rfl)

/-- For nonnegative `μ` and `0 ≤ r`, if `p_n ≤ rⁿ` for some `n ≠ 0`, then `p_n^(1/n) ≤ r`. -/
theorem returnProb_rpow_inv_le {μ : M → ℝ} {r : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hr : 0 ≤ r) {n : ℕ}
    (h : returnProb μ n ≤ r ^ n) (hn : n ≠ 0) : returnProb μ n ^ (n : ℝ)⁻¹ ≤ r :=
  (Real.rpow_le_rpow (returnProb_nonneg h0 n) h (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hr hn)

/-- For nonnegative summable `μ`, the sequence `p_n^(1/n)` is bounded above. -/
theorem isBoundedUnder_returnProb_rpow {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹ :=
  ⟨∑' g, μ g, eventually_map.2 <| (eventually_ne_atTop 0).mono fun _ hn ↦
    returnProb_rpow_inv_le h0 (hμ.hasSum.nonneg h0) (returnProb_le_pow h0 hμ.hasSum _) hn⟩

/-- The spectral radius of a nonnegative function is nonnegative. -/
theorem walkSpectralRadius_nonneg {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) : 0 ≤ walkSpectralRadius μ := by
  rw [walkSpectralRadius_def, limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := ha.exists
  exact (Real.rpow_nonneg (returnProb_nonneg h0 n) _).trans hn

/-- **Upper bounds on the spectral radius.** For nonnegative `μ` on a monoid and `0 ≤ r`, if
`p_n ≤ K rⁿ` for all large `n`, then `ρ(μ) ≤ r`. -/
theorem walkSpectralRadius_le_of_returnProb_le_mul_pow {μ : M → ℝ} {r K : ℝ}
    (h0 : ∀ g, 0 ≤ μ g) (hr : 0 ≤ r) (h : ∀ᶠ n in atTop, returnProb μ n ≤ K * r ^ n) :
    walkSpectralRadius μ ≤ r := by
  -- with `K' = max K 1 > 0`, `p_n ≤ (K'^(1/n) r)ⁿ` for large `n`, and `K'^(1/n) r` tends to `r`
  set K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  have hv : Tendsto (fun n : ℕ ↦ K' ^ (n : ℝ)⁻¹ * r) atTop (𝓝 r) := by
    simpa only [one_mul, Function.comp_def] using
      ((Real.tendsto_const_rpow_inv_atTop hK'.ne').comp tendsto_natCast_atTop_atTop).mul_const r
  have hle : ∀ᶠ n : ℕ in atTop, returnProb μ n ^ (n : ℝ)⁻¹ ≤ K' ^ (n : ℝ)⁻¹ * r :=
    (h.and (eventually_ne_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦
      returnProb_rpow_inv_le h0 (by positivity) (by
        rw [mul_pow, Real.rpow_inv_natCast_pow hK'.le hn0]
        exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr n))) hn0
  rw [walkSpectralRadius_def, ← hv.limsup_eq]
  exact limsup_le_limsup hle (isCoboundedUnder_le_of_le atTop fun n ↦
    Real.rpow_nonneg (returnProb_nonneg h0 n) _) hv.isBoundedUnder_le

/-- The spectral radius of a nonnegative function is at most its total mass. -/
theorem walkSpectralRadius_le {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m) :
    walkSpectralRadius μ ≤ m :=
  walkSpectralRadius_le_of_returnProb_le_mul_pow (K := 1) h0 (hμ.nonneg h0)
    (.of_forall fun n ↦ (one_mul (m ^ n)).symm ▸ returnProb_le_pow h0 hμ n)

/-- The zero function has spectral radius `0`. -/
@[simp]
theorem walkSpectralRadius_zero : walkSpectralRadius (0 : M → ℝ) = 0 :=
  (walkSpectralRadius_le (fun _ ↦ le_rfl) hasSum_zero).antisymm
    (walkSpectralRadius_nonneg fun _ ↦ le_rfl)

/-- **Comparison of spectral radii.** For nonnegative `μ` on `M` and nonnegative summable `ν` on
`N`, if the return probabilities of `μ` are eventually at most those of `ν`, then
`ρ(μ) ≤ ρ(ν)`. -/
theorem walkSpectralRadius_le_walkSpectralRadius_of_returnProb_le {N : Type*} [Monoid N]
    {μ : M → ℝ} {ν : N → ℝ} (hμ0 : ∀ g, 0 ≤ μ g) (hν0 : ∀ g, 0 ≤ ν g) (hν : Summable ν)
    (h : ∀ᶠ n in atTop, returnProb μ n ≤ returnProb ν n) :
    walkSpectralRadius μ ≤ walkSpectralRadius ν :=
  limsup_le_limsup (h.mono fun n hn ↦ Real.rpow_le_rpow (returnProb_nonneg hμ0 n) hn
      (inv_nonneg.2 n.cast_nonneg))
    (isCoboundedUnder_le_of_le atTop fun n ↦ Real.rpow_nonneg (returnProb_nonneg hμ0 n) _)
    (isBoundedUnder_returnProb_rpow hν0 hν)

/-- For nonnegative summable `μ` and `n ≠ 0`, the `limsup` of the roots `p_{n k}^(1/(n k))` at
the multiples of `n` is at most `ρ(μ)`, since the multiples of `n` are a subsequence. -/
theorem limsup_returnProb_mul_rpow_le_walkSpectralRadius {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) {n : ℕ} (hn : n ≠ 0) :
    limsup (fun k : ℕ ↦ returnProb μ (n * k) ^ (((n * k : ℕ) : ℝ)⁻¹)) atTop ≤
      walkSpectralRadius μ := by
  rw [walkSpectralRadius_def]
  exact Tendsto.limsup_comp_le_limsup (u := fun m : ℕ ↦ returnProb μ m ^ (m : ℝ)⁻¹)
    (v := fun k : ℕ ↦ n * k) (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hn))
    (isCoboundedUnder_le_of_le _ fun m ↦ Real.rpow_nonneg (returnProb_nonneg h0 m) _)
    (isBoundedUnder_returnProb_rpow h0 hμ)

/-- For nonnegative summable `μ`, the `limsup` of the even roots `p_{2n}^(1/(2n))` is at most
`ρ(μ)`, since the even times are a subsequence. -/
theorem limsup_returnProb_two_mul_rpow_le_walkSpectralRadius {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) :
    limsup (fun n : ℕ ↦ returnProb μ (2 * n) ^ (((2 * n : ℕ) : ℝ)⁻¹)) atTop ≤
      walkSpectralRadius μ :=
  limsup_returnProb_mul_rpow_le_walkSpectralRadius h0 hμ two_ne_zero

/-- For nonnegative summable `μ`, every return probability is at most the corresponding power of
the spectral radius: `p_n ≤ ρ(μ)ⁿ`. -/
theorem returnProb_le_walkSpectralRadius_pow {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (n : ℕ) : returnProb μ n ≤ walkSpectralRadius μ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hp := returnProb_nonneg h0 n
  -- `p_n^(1/n)` is at most every root `p_{n k}^(1/(n k))`, hence at most their `limsup`
  have hle : returnProb μ n ^ (n : ℝ)⁻¹ ≤ walkSpectralRadius μ :=
    (le_limsup_of_frequently_le ((eventually_ne_atTop 0).mono fun _ hk ↦
        returnProb_rpow_inv_le_returnProb_mul_rpow_inv h0 hμ n hk).frequently
      ((tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hn)).isBoundedUnder_comp
        (isBoundedUnder_returnProb_rpow h0 hμ))).trans
      (limsup_returnProb_mul_rpow_le_walkSpectralRadius h0 hμ hn)
  calc returnProb μ n = (returnProb μ n ^ (n : ℝ)⁻¹) ^ n := (Real.rpow_inv_natCast_pow hp hn).symm
    _ ≤ walkSpectralRadius μ ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hle n

/-- **Lower bounds on the spectral radius.** For nonnegative summable `μ` on a monoid, if
`r^(2n) ≤ K p_{2n}` for all large `n`, then `r ≤ ρ(μ)`. -/
theorem le_walkSpectralRadius_of_pow_le_mul_returnProb {μ : M → ℝ}
    (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ) {r K : ℝ}
    (h : ∀ᶠ n in atTop, r ^ (2 * n) ≤ K * returnProb μ (2 * n)) :
    r ≤ walkSpectralRadius μ := by
  rcases lt_or_ge r 0 with hr | hr
  · exact hr.le.trans (walkSpectralRadius_nonneg h0)
  set u : ℕ → ℝ := fun n ↦ returnProb μ n ^ (n : ℝ)⁻¹
  -- with `K' = max K 1 > 0`, `K'^(-1/(2n)) r ≤ p_{2n}^(1/(2n))` for large `n`, and the left side
  -- tends to `r`
  set K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  have hv : Tendsto (fun n : ℕ ↦ K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r) atTop (𝓝 r) := by
    have hc := (Real.tendsto_const_rpow_inv_atTop (inv_ne_zero hK'.ne')).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos))
    simpa only [one_mul, Function.comp_def, id] using hc.mul_const r
  have hle : ∀ᶠ n in atTop, K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r ≤ u (2 * n) :=
    (h.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ by
      have hp := returnProb_nonneg h0 (2 * n)
      rw [Real.inv_rpow hK'.le, inv_mul_le_iff₀ (by positivity)]
      calc r = (r ^ (2 * n)) ^ (((2 * n : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hr (by omega)).symm
        _ ≤ (K' * returnProb μ (2 * n)) ^ (((2 * n : ℕ) : ℝ)⁻¹) := by
            gcongr
            exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
        _ = _ := Real.mul_rpow hK'.le hp
  -- `r` is at most the `limsup` along the even times, which is at most `ρ(μ)`
  calc r = limsup (fun n : ℕ ↦ K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r) atTop := hv.limsup_eq.symm
    _ ≤ limsup (fun n ↦ u (2 * n)) atTop :=
        limsup_le_limsup hle hv.isCoboundedUnder_le ((tendsto_id.const_mul_atTop'
          two_pos).isBoundedUnder_comp (isBoundedUnder_returnProb_rpow h0 hμ))
    _ ≤ walkSpectralRadius μ := limsup_returnProb_two_mul_rpow_le_walkSpectralRadius h0 hμ

end Monoid

section Group

variable {G : Type*} [Group G]

/-! ### Symmetric walks -/

/-- The convolution powers of a summable symmetric function are symmetric. -/
theorem convPow_apply_inv {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ)
    (g : G) : convPow μ n g⁻¹ = convPow μ n g := by
  induction n generalizing g with
  | zero => by_cases hg : g = 1 <;> simp [hg]
  | succ n ih =>
    rw [convPow_succ', ringConvolution_apply_inv]
    simp only [ih, hs]
    rw [← convPow_succ hμ, convPow_succ']

/-- For summable symmetric `μ`, the pairing of the convolution powers `μ^{*j}` and `μ^{*n}` is the
return probability `p_{j+n}`. -/
theorem tsum_convPow_mul_convPow {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g)
    (j n : ℕ) : ∑' g, convPow μ j g * convPow μ n g = returnProb μ (j + n) := by
  rw [returnProb_def, convPow_add hμ, ringConvolution_eq_tsum_inv_mul]
  simp [convPow_apply_inv hμ hs]

/-- For summable symmetric `μ`, the return probability at an even time is a sum of squares:
`p_{2n} = ∑' g, μ^{*n}(g)²`. -/
theorem returnProb_two_mul {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    returnProb μ (2 * n) = ∑' g, convPow μ n g ^ 2 := by
  rw [two_mul, ← tsum_convPow_mul_convPow hμ hs n n]
  simp [sq]

/-- For summable symmetric `μ`, `p_n² ≤ p_{2n}`: `p_n²` is the term `g = 1` of
`p_{2n} = ∑' g, μ^{*n}(g)²`. -/
theorem sq_returnProb_le {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    returnProb μ n ^ 2 ≤ returnProb μ (2 * n) := by
  rw [returnProb_two_mul hμ hs]
  exact (hμ.convPow n).sq.le_tsum 1 fun _ _ ↦ sq_nonneg _

/-- For nonnegative summable symmetric `μ` with `μ ≠ 0`, the return probabilities at even times
are positive: `p_2 = ∑' g, μ(g)² > 0` and `p_{2n} ≥ p_2 ^ n`. -/
theorem returnProb_two_mul_pos {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) (hμ0 : μ ≠ 0) (n : ℕ) : 0 < returnProb μ (2 * n) := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hμ0
  have h2 : 0 < returnProb μ (2 * 1) := by
    rw [returnProb_two_mul hμ hs, convPow_one]
    exact hμ.sq.tsum_pos (fun _ ↦ sq_nonneg _) g (pow_pos (lt_of_le_of_ne (h0 g) (Ne.symm hg)) 2)
  simpa only [mul_one] using
    (pow_pos h2 n).trans_le (pow_returnProb_le_returnProb_mul h0 hμ (2 * 1) n)

/-! ### Symmetric step measures -/

/-- A symmetric step measure on a group: a nonnegative function `μ` with sum `1` and
`μ g⁻¹ = μ g` for every `g`, the law of the steps of a symmetric random walk. -/
structure IsSymmetricStep (μ : G → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ μ g
  hasSum : HasSum μ 1
  apply_inv : ∀ g, μ g⁻¹ = μ g

namespace IsSymmetricStep

variable {μ : G → ℝ}

theorem summable (hμ : IsSymmetricStep μ) : Summable μ :=
  hμ.hasSum.summable

/-- The convolution powers of a symmetric step measure are symmetric step measures. -/
theorem convPow (hμ : IsSymmetricStep μ) (n : ℕ) : IsSymmetricStep (convPow μ n) where
  nonneg := convPow_nonneg hμ.nonneg n
  hasSum := by simpa using hμ.hasSum.convPow n
  apply_inv := convPow_apply_inv hμ.summable hμ.apply_inv n

theorem returnProb_le_one (hμ : IsSymmetricStep μ) (n : ℕ) : returnProb μ n ≤ 1 := by
  simpa using returnProb_le_pow hμ.nonneg hμ.hasSum n

theorem walkSpectralRadius_le_one (hμ : IsSymmetricStep μ) : walkSpectralRadius μ ≤ 1 :=
  walkSpectralRadius_le hμ.nonneg hμ.hasSum

end IsSymmetricStep

end Group

end TauCeti

/-! ### Finitely supported steps -/

namespace MonoidAlgebra

open TauCeti

variable {M : Type*} [Monoid M]

/-- The convolution powers of the coefficient function of `x` are the coefficient functions of
the powers of `x`. -/
@[simp]
theorem convPow_coeff (x : MonoidAlgebra ℝ M) (n : ℕ) : convPow ⇑x.coeff n = ⇑(x ^ n).coeff := by
  induction n with
  | zero =>
    funext g
    rw [convPow_zero, pow_zero, one_def]
    by_cases hg : g = 1 <;> simp [hg]
  | succ n ih => rw [convPow_succ', ih, ringConvolution_coeff, pow_succ']

/-- The return probability of a finitely supported step distribution is the coefficient at `1`
of a power in the monoid algebra. -/
@[simp]
theorem returnProb_coeff (x : MonoidAlgebra ℝ M) (n : ℕ) :
    returnProb ⇑x.coeff n = (x ^ n).coeff 1 := by
  rw [returnProb_def, convPow_coeff]

variable {N : Type*} [Monoid N]

/-- The return probability of the image under a homomorphism `φ` of a finitely supported step `x`
is the value at `1` of the image under `φ` of the law `xⁿ` of the original walk at time `n`. -/
theorem returnProb_coeff_mapDomain (φ : M →* N) (x : MonoidAlgebra ℝ M) (n : ℕ) :
    returnProb ⇑(mapDomain φ x).coeff n = Finsupp.mapDomain φ (x ^ n).coeff 1 := by
  have h : mapDomain φ x ^ n = mapDomain φ (x ^ n) := (map_pow (mapDomainRingHom ℝ φ) x n).symm
  rw [returnProb_coeff, h, coeff_mapDomain]

/-- **Return probabilities of an image walk.** The return probability `p_n` of the image under a
homomorphism `φ` of a finitely supported step `x` is the mass that the law `xⁿ` of the original
walk at time `n` gives to the kernel of `φ`. -/
theorem hasSum_ker_coeff_pow {G : Type*} [Group G] (φ : G →* M) (x : MonoidAlgebra ℝ G) (n : ℕ) :
    HasSum (fun g : φ.ker ↦ (x ^ n).coeff g) (returnProb ⇑(mapDomain φ x).coeff n) := by
  classical
  have h0 : ∀ g ∉ (x ^ n).coeff.support, (φ.ker : Set G).indicator ⇑(x ^ n).coeff g = 0 :=
    fun g hg ↦ by simp [Finsupp.notMem_support_iff.1 hg]
  -- both sides are the sum of `xⁿ` over the elements `g` of its support with `φ g = 1`
  have hsum : returnProb ⇑(mapDomain φ x).coeff n =
      ∑ g ∈ (x ^ n).coeff.support, (φ.ker : Set G).indicator ⇑(x ^ n).coeff g := by
    have h := Finsupp.mapDomain_apply_eq_sum φ (x ^ n).coeff (a := 1)
    simp only [map_one] at h
    simp only [returnProb_coeff_mapDomain, h, Finset.sum_filter, Set.indicator_apply,
      SetLike.mem_coe, MonoidHom.mem_ker]
  rw [hsum]
  exact (hasSum_subtype_iff_indicator (s := (φ.ker : Set G))).2 (hasSum_sum_of_ne_finset_zero h0)

/-- **Return probabilities of an image walk.** Pushing a nonnegative finitely supported step
forward along a monoid homomorphism `φ` does not decrease its return probabilities: the image
walk is back at `1` whenever the original walk is. -/
theorem returnProb_coeff_le_returnProb_coeff_mapDomain {x : MonoidAlgebra ℝ M}
    (hx : ∀ g, 0 ≤ x.coeff g) (φ : M →* N) (n : ℕ) :
    returnProb ⇑x.coeff n ≤ returnProb ⇑(mapDomain φ x).coeff n := by
  rw [returnProb_coeff, returnProb_coeff_mapDomain]
  simpa only [map_one] using
    Finsupp.apply_le_mapDomain_apply (fun g ↦ coeff_pow_nonneg hx n g) φ 1

/-- **Spectral radius of an image walk.** Pushing a nonnegative finitely supported step forward
along a monoid homomorphism `φ` does not decrease its spectral radius. -/
theorem walkSpectralRadius_coeff_le_walkSpectralRadius_coeff_mapDomain {x : MonoidAlgebra ℝ M}
    (hx : ∀ g, 0 ≤ x.coeff g) (φ : M →* N) :
    walkSpectralRadius ⇑x.coeff ≤ walkSpectralRadius ⇑(mapDomain φ x).coeff :=
  walkSpectralRadius_le_walkSpectralRadius_of_returnProb_le hx
    (coeff_mapDomain_nonneg hx φ)
    (summable_of_hasFiniteSupport (mapDomain φ x).coeff.hasFiniteSupport)
    (.of_forall (returnProb_coeff_le_returnProb_coeff_mapDomain hx φ))

end MonoidAlgebra

namespace TauCeti.IsSymmetricStep

open MonoidAlgebra

variable {G H : Type*} [Group G] [Group H]

/-- The image of a finitely supported symmetric step measure under a group homomorphism is a
symmetric step measure. -/
theorem mapDomain {x : MonoidAlgebra ℝ G} (hx : IsSymmetricStep ⇑x.coeff) (φ : G →* H) :
    IsSymmetricStep ⇑(MonoidAlgebra.mapDomain φ x).coeff where
  nonneg := coeff_mapDomain_nonneg hx.nonneg φ
  hasSum := by
    -- the total mass of a finitely supported function is its `Finsupp.sum`, which `φ` preserves
    have hG : HasSum ⇑x.coeff (x.coeff.sum fun _ c ↦ c) :=
      hasSum_sum_of_ne_finset_zero fun _ hg ↦ Finsupp.notMem_support_iff.1 hg
    have hH : HasSum ⇑(Finsupp.mapDomain φ x.coeff) ((Finsupp.mapDomain φ x.coeff).sum
        fun _ c ↦ c) :=
      hasSum_sum_of_ne_finset_zero fun _ hg ↦ Finsupp.notMem_support_iff.1 hg
    rw [coeff_mapDomain]
    simpa [Finsupp.sum_mapDomain_index, hG.unique hx.hasSum] using hH
  apply_inv h := by
    -- the coefficients of `x` are invariant under the inversion `g ↦ g⁻¹`, which `φ` intertwines
    have hinv : Finsupp.mapDomain (·⁻¹) x.coeff = x.coeff := by
      ext g
      simpa [hx.apply_inv] using Finsupp.mapDomain_apply_of_injective inv_injective x.coeff g⁻¹
    rw [coeff_mapDomain, ← Finsupp.mapDomain_apply_of_injective inv_injective,
      ← Finsupp.mapDomain_comp, inv_inv]
    conv_rhs => rw [← hinv, ← Finsupp.mapDomain_comp]
    congr 2
    funext g
    simp

end TauCeti.IsSymmetricStep
