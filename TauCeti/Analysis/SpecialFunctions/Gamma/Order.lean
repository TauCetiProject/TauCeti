/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Meromorphic.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Exact orders of Gamma and the archimedean factors

The entire reciprocal of `Complex.Gamma` has a simple zero at each nonpositive integer,
with derivative `(-1)^n n!` at `-n`. Hence Gamma has a simple pole at each such point, with
leading Laurent coefficient `(-1)^n / n!` (`Complex.tendsto_add_natCast_mul_Gamma`,
`Complex.meromorphicTrailingCoeffAt_Gamma_neg_nat`,
`Complex.meromorphicTrailingCoeffAt_Gamma_zero`), and has order zero everywhere else. In particular,
`Complex.Gamma` and the shifted Gamma–power kernel `s ↦ Γ(s - β) * x ^ (β - s)`
are analytic wherever the Gamma argument avoids the nonpositive integers. Analyticity of Gamma is
available as `Complex.analyticAt_Gamma` in `Gamma/Basic.lean`; this file proves the shifted result
(`Complex.analyticAt_Gamma_sub_mul_cpow`). Deligne's
factors inherit exactly the pole lattices `-2n` and `-n`. Their meromorphic orders are
nonpositive: none has a zero as a meromorphic germ. At `1 - n`, `Γ_ℝ` is regular for even `n`
and has a simple pole for odd `n` (`Complex.meromorphicOrderAt_Gammaℝ_one_sub_nat`). At an
integer `k`, `Γ_ℝ` has order `-1` exactly when `k` is nonpositive and even, and `Γ_ℂ` has order
`-1` exactly when `k ≤ 0`; the order is `0` otherwise.

For `h` complex differentiable at `-n` with `h (-n) = 0`, `HasDerivAt.tendsto_Gamma_mul` gives
the limit of `Γ h` there. `ContinuousAt.eq_of_eq_Gamma_mul` evaluates any continuous extension
for complex differentiable `h`, deriving vanishing from local agreement.

The total values at poles are zero by Mathlib's convention. The zero-order characterizations
therefore use nonzero total values, while the negative-order characterizations identify the
pole lattices. `Complex.gammaPolesRightOf` packages the finite set of poles of `t ↦ Γ(a + t)`
strictly to the right of a vertical line `Re t = σ` (together with `mem_gammaPolesRightOf`,
`gammaPolesRightOf_eq_empty_iff`, `gammaPolesRightOf_antitone`, `gammaPolesRightOf_sdiff`,
`mem_gammaPolesRightOf_union`, and the vertical-strip lemmas `re_ne_of_eq_neg_sub_natCast`,
`re_mem_Ioo_of_mem_gammaPolesRightOf_union_sdiff`, and
`add_ne_neg_natCast_of_notMem_gammaPolesRightOf_union_sdiff`).
These formulas supply the local orders and pole sets from which shifted products and archimedean
divisors of L-function records are assembled.

## Main results

* `Complex.meromorphicOrderAt_Gamma_neg_nat`, `Complex.meromorphicTrailingCoeffAt_Gamma_neg_nat`:
  Gamma has a simple pole at `-n`, with leading Laurent coefficient `(-1)^n / n!`.
* `Complex.exists_inv_Gamma_eq_sub_pow_mul`: near any `s₀`, `1/Γ(s)` is `(s − s₀)^m q(s)` with `q`
  analytic and nonzero at `s₀`, where `m = 1` at the poles of Gamma and `m = 0` elsewhere.
* `Complex.meromorphicOrderAt_Gamma_eq_neg_one_iff`, `Complex.meromorphicOrderAt_Gamma_eq_zero_iff`:
  the order of Gamma is `-1` exactly at the nonpositive integers and `0` elsewhere.
* `Complex.meromorphicOrderAt_Gammaℝ`, `Complex.meromorphicOrderAt_Gammaℂ`: the orders of `Γ_ℝ`
  and `Γ_ℂ` at an arbitrary point, with `Complex.meromorphicOrderAt_Gammaℝ_eq_neg_one_iff` and
  `Complex.meromorphicOrderAt_Gammaℂ_eq_neg_one_iff` for their pole lattices.
* `Complex.meromorphicOrderAt_Gammaℝ_intCast`, `Complex.meromorphicOrderAt_Gammaℂ_intCast`: the
  orders of `Γ_ℝ` and `Γ_ℂ` at an integer.
* `Complex.meromorphicOrderAt_Gammaℝ_one_sub_nat`: the order of `Γ_ℝ` at `1 - n`.
* `Complex.gammaPolesRightOf`: the finite set of poles of `t ↦ Γ(a + t)` to the right of a vertical
  line.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), §5.1.
-/

public section

open Complex Filter Topology

namespace Complex

/-- The reciprocal Gamma derivative at a nonpositive integer is `(-1)^n n!`. -/
theorem hasDerivAt_inv_Gamma_neg_nat (n : ℕ) :
    HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) ((-1 : ℂ) ^ n * n.factorial) (-(n : ℂ)) := by
  let q : ℂ → ℂ := fun s ↦ (Gamma s)⁻¹
  have hq : Differentiable ℂ q := differentiable_one_div_Gamma
  have he : q = fun s ↦ s * q (s + 1) := funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  -- Express the target using the named reciprocal before differentiating its recurrence.
  change HasDerivAt q ((-1 : ℂ) ^ n * n.factorial) (-(n : ℂ))
  induction n with
  | zero =>
    have hd := (hasDerivAt_id (0 : ℂ)).mul
      ((hq ((0 : ℂ) + 1)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const 1))
    rw [he]
    simpa [q, Function.comp_def, Pi.mul_def] using hd
  | succ n ih =>
    have hp : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
    have hi : HasDerivAt q ((-1 : ℂ) ^ n * n.factorial) (-((n + 1 : ℕ) : ℂ) + 1) := by
      rw [hp]
      exact ih
    have hd := (hasDerivAt_id (-((n + 1 : ℕ) : ℂ))).mul
      (hi.comp (-((n + 1 : ℕ) : ℂ)) ((hasDerivAt_id _).add_const 1))
    have hqn : q (-(n : ℂ)) = 0 := by simp [q, Gamma_eq_zero_iff]
    simp only [Function.comp_def, Pi.mul_def, id_eq, hp, hqn, one_mul, mul_one, zero_add] at hd
    rw [he]
    convert hd using 1
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- **The residue of `Γ` at `−n`**: `(a + n) Γ(a) → (−1)ⁿ/n!` as `a → −n`. -/
theorem tendsto_add_natCast_mul_Gamma (n : ℕ) :
    Tendsto (fun a : ℂ ↦ (a + n) * Gamma a) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ))) := by
  have hd : (-1 : ℂ) ^ n * n.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hlim : ((-1 : ℂ) ^ n * n.factorial)⁻¹ = (-1) ^ n / (n.factorial : ℂ) := by
    rw [mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]
  rw [← hlim]
  refine ((hasDerivAt_inv_Gamma_neg_nat n).tendsto_slope.inv₀ hd).congr fun a ↦ ?_
  simp [slope_def_field, Gamma_neg_nat_eq_zero]

/-- The entire reciprocal Gamma function has a simple zero at each nonpositive integer. -/
@[simp]
theorem analyticOrderAt_inv_Gamma_neg_nat (n : ℕ) :
    analyticOrderAt (fun s : ℂ ↦ (Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
  apply (differentiable_one_div_Gamma.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp [Gamma_neg_nat_eq_zero]
  · rw [(hasDerivAt_inv_Gamma_neg_nat n).deriv]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

open scoped Classical in
/-- Near any `s₀`, `1/Γ(s)` is `(s − s₀)^m q(s)` with `q` analytic and nonzero at `s₀`, where
`m = 1` if `s₀` is a pole of `Γ` and `m = 0` otherwise. -/
theorem exists_inv_Gamma_eq_sub_pow_mul (s₀ : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q s₀ ∧
    q s₀ ≠ 0 ∧ ∀ᶠ s in 𝓝 s₀,
      (Gamma s)⁻¹ = (s - s₀) ^ (if ∃ n : ℕ, s₀ = -n then 1 else 0) * q s := by
  have hi := differentiable_one_div_Gamma.analyticAt s₀
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hord : analyticOrderAt (fun s : ℂ ↦ (Gamma s)⁻¹) s₀ = ↑(1 : ℕ) := by
      rw [hn, Nat.cast_one, analyticOrderAt_inv_Gamma_neg_nat]
    obtain ⟨q, hq, hq0, he⟩ := hi.analyticOrderAt_eq_natCast.mp hord
    exact ⟨q, hq, hq0, he.mono fun s hs ↦ by simpa only [pow_one, smul_eq_mul] using hs⟩
  · simp only [not_exists] at h
    exact ⟨fun s ↦ (Gamma s)⁻¹, hi, inv_ne_zero (Gamma_ne_zero h),
      Eventually.of_forall fun s ↦ by rw [pow_zero, one_mul]⟩

/-- Gamma has a simple pole at each nonpositive integer. -/
@[simp]
theorem meromorphicOrderAt_Gamma_neg_nat (n : ℕ) :
    meromorphicOrderAt Gamma (-(n : ℂ)) = -1 := by
  have hq : meromorphicOrderAt (fun s : ℂ ↦ (Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
    rw [(differentiable_one_div_Gamma.analyticAt _).meromorphicOrderAt_eq,
      analyticOrderAt_inv_Gamma_neg_nat]
    simp
  rw [← Pi.inv_def, meromorphicOrderAt_inv] at hq
  have h := congrArg Neg.neg hq
  simpa only [neg_neg] using h

/-- The leading Laurent coefficient of `Complex.Gamma` at `-n` is `(-1)^n / n!`. -/
@[simp]
theorem meromorphicTrailingCoeffAt_Gamma_neg_nat (n : ℕ) :
    meromorphicTrailingCoeffAt Gamma (-(n : ℂ)) = (-1) ^ n / (n.factorial : ℂ) := by
  refine tendsto_nhds_unique
    ((Meromorphic.Gamma (-(n : ℂ))).tendsto_nhds_meromorphicTrailingCoeffAt.congr fun a ↦ ?_)
    (tendsto_add_natCast_mul_Gamma n)
  simp [meromorphicOrderAt_Gamma_neg_nat, Pi.smul_apply', sub_neg_eq_add, smul_eq_mul]

/-- The leading Laurent coefficient of `Complex.Gamma` at `0` is `1`. -/
@[simp]
theorem meromorphicTrailingCoeffAt_Gamma_zero : meromorphicTrailingCoeffAt Gamma 0 = 1 := by
  simpa using meromorphicTrailingCoeffAt_Gamma_neg_nat 0

/-- For any complex base `x` and shift `β`, the shifted Gamma–power kernel
`s ↦ Γ(s - β) * x ^ (β - s)` is analytic at every `s₀` where `s₀ - β` is not a nonpositive
integer (including `x = 0`, where `β - s₀ ≠ 0` forces `0 ^ (β - s) = 0` near `s₀`). -/
theorem analyticAt_Gamma_sub_mul_cpow {s₀ β : ℂ} (x : ℂ) (hs : ∀ n : ℕ, s₀ - β ≠ -(n : ℂ)) :
    AnalyticAt ℂ (fun s ↦ Gamma (s - β) * x ^ (β - s)) s₀ := by
  have hne : β - s₀ ≠ 0 := fun h ↦ hs 0 (by simpa [sub_eq_zero] using (sub_eq_zero.mp h).symm)
  rcases eq_or_ne x 0 with rfl | hx
  · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_ne hne]
      with s (hs' : β - s ≠ 0)
    simp [zero_cpow hs']
  · have hcpow : AnalyticAt ℂ (fun s : ℂ ↦ x ^ (β - s)) s₀ :=
      (((differentiable_const β).sub differentiable_id).const_cpow (.inl hx)).analyticAt s₀
    exact (AnalyticAt.comp (g := Gamma) (f := fun s : ℂ ↦ s - β) (analyticAt_Gamma hs)
      (by fun_prop)).mul hcpow

/-- Gamma has order zero at every regular point. -/
theorem meromorphicOrderAt_Gamma_of_ne_neg_nat {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : meromorphicOrderAt Gamma s = 0 := by
  have ha := analyticAt_Gamma hs
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (Gamma_ne_zero hs)]
  simp

/-- The simple poles of Gamma are exactly the nonpositive integers. -/
theorem meromorphicOrderAt_Gamma_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt Gamma s = -1 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  classical
  by_cases hs : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hs
    simp [meromorphicOrderAt_Gamma_neg_nat]
  · rw [meromorphicOrderAt_Gamma_of_ne_neg_nat (not_exists.mp hs)]
    simp [hs]

/-- `Gammaℝ` is the product of the entire, nowhere-vanishing prefactor `z ↦ π ^ (-z / 2)` with
`Gamma ∘ (· / 2)`. -/
theorem Gammaℝ_eq_cpow_mul_Gamma_comp :
    Gammaℝ = (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) * (Gamma ∘ fun z : ℂ ↦ z / 2) :=
  funext Gammaℝ_def

/-- The prefactor `z ↦ π ^ (-z / 2)` of `Gammaℝ` is analytic everywhere. -/
theorem analyticAt_pi_cpow_neg_div_two (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s := by
  fun_prop (disch := exact Or.inl (by simpa using Real.pi_pos))

/-- `Gammaℂ` is the product of the entire, nowhere-vanishing prefactor `z ↦ 2 (2π) ^ (-z)` with
`Gamma`. -/
theorem Gammaℂ_eq_mul_Gamma :
    Gammaℂ = (fun z : ℂ ↦ 2 * (2 * Real.pi : ℂ) ^ (-z)) * Gamma :=
  funext Gammaℂ_def

/-- The prefactor `z ↦ 2 (2π) ^ (-z)` of `Gammaℂ` is analytic everywhere. -/
theorem analyticAt_two_mul_two_pi_cpow_neg (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ 2 * (2 * Real.pi : ℂ) ^ (-z)) s := by
  have hp : (2 * Real.pi : ℂ) ∈ slitPlane :=
    Or.inl (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  exact analyticAt_const.mul (analyticAt_const.cpow (by fun_prop) hp)

/-- The meromorphic order of `Gammaℝ` at `s` equals that of `Gamma` at `s / 2`. -/
@[simp]
theorem meromorphicOrderAt_Gammaℝ (s : ℂ) :
    meromorphicOrderAt Gammaℝ s = meromorphicOrderAt Gamma (s / 2) := by
  have hn : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Gammaℝ_eq_cpow_mul_Gamma_comp,
    meromorphicOrderAt_mul_of_ne_zero (analyticAt_pi_cpow_neg_div_two s) hn]
  apply meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop)
  simp

/-- The complex archimedean factor has the same meromorphic orders as Gamma. -/
@[simp]
theorem meromorphicOrderAt_Gammaℂ (s : ℂ) :
    meromorphicOrderAt Gammaℂ s = meromorphicOrderAt Gamma s := by
  have hn : 2 * (2 * Real.pi : ℂ) ^ (-s) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Gammaℂ_eq_mul_Gamma,
    meromorphicOrderAt_mul_of_ne_zero (analyticAt_two_mul_two_pi_cpow_neg s) hn]

/-- Gamma has no zeros as a meromorphic germ. -/
theorem meromorphicOrderAt_Gamma_nonpos (s : ℂ) : meromorphicOrderAt Gamma s ≤ 0 := by
  by_cases hs : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hs
    rw [meromorphicOrderAt_Gamma_neg_nat]
    exact WithTop.coe_le_coe.mpr (by norm_num : (-1 : ℤ) ≤ 0)
  · rw [meromorphicOrderAt_Gamma_of_ne_neg_nat (not_exists.mp hs)]

/-- Gamma is nonzero throughout a punctured neighborhood of any point, including a pole. -/
theorem eventually_Gamma_ne_zero_nhdsNE (s : ℂ) : ∀ᶠ c in 𝓝[≠] s, Gamma c ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (Meromorphic.Gamma s)).mp
    (ne_top_of_le_ne_top WithTop.zero_ne_top (meromorphicOrderAt_Gamma_nonpos s))

/-- A punctured neighborhood of any complex number avoids all nonpositive integers. -/
theorem eventually_ne_neg_natCast_nhdsNE (a : ℂ) :
    ∀ᶠ b in 𝓝[≠] a, ∀ m : ℕ, b ≠ -(m : ℂ) := by
  simpa only [Ne, Gamma_eq_zero_iff, not_exists] using eventually_Gamma_ne_zero_nhdsNE a

/-- The real archimedean factor has simple poles exactly at the nonpositive even integers. -/
theorem meromorphicOrderAt_Gammaℝ_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt Gammaℝ s = -1 ↔ ∃ n : ℕ, s = -(2 * (n : ℂ)) := by
  rw [meromorphicOrderAt_Gammaℝ, meromorphicOrderAt_Gamma_eq_neg_one_iff]
  simp only [div_eq_iff (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul, mul_comm]

/-- The complex archimedean factor has simple poles exactly at the nonpositive integers. -/
theorem meromorphicOrderAt_Gammaℂ_eq_neg_one_iff (s : ℂ) :
    meromorphicOrderAt Gammaℂ s = -1 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  rw [meromorphicOrderAt_Gammaℂ, meromorphicOrderAt_Gamma_eq_neg_one_iff]

/-- The real archimedean factor has no zeros as a meromorphic germ. -/
theorem meromorphicOrderAt_Gammaℝ_nonpos (s : ℂ) : meromorphicOrderAt Gammaℝ s ≤ 0 := by
  rw [meromorphicOrderAt_Gammaℝ]
  exact meromorphicOrderAt_Gamma_nonpos _

/-- The complex archimedean factor has no zeros as a meromorphic germ. -/
theorem meromorphicOrderAt_Gammaℂ_nonpos (s : ℂ) : meromorphicOrderAt Gammaℂ s ≤ 0 := by
  rw [meromorphicOrderAt_Gammaℂ]
  exact meromorphicOrderAt_Gamma_nonpos _

end Complex

namespace TauCeti

/-- The real archimedean gamma factor is in meromorphic normal form on the whole plane. -/
theorem meromorphicNFOn_Gammaℝ : MeromorphicNFOn Gammaℝ Set.univ :=
  meromorphicNFOn_inv.mp <| AnalyticOnNhd.meromorphicNFOn <|
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_Gammaℝ_inv

/-- The complex archimedean gamma factor is in meromorphic normal form on the whole plane. -/
theorem meromorphicNFOn_Gammaℂ : MeromorphicNFOn Gammaℂ Set.univ :=
  meromorphicNFOn_inv.mp <| AnalyticOnNhd.meromorphicNFOn <|
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_Gammaℂ_inv

/-- The real archimedean gamma factor is meromorphic on the whole plane. -/
@[fun_prop]
theorem meromorphic_Gammaℝ : Meromorphic Gammaℝ :=
  meromorphicOn_univ.mp meromorphicNFOn_Gammaℝ.meromorphicOn

/-- The complex archimedean gamma factor is meromorphic on the whole plane. -/
@[fun_prop]
theorem meromorphic_Gammaℂ : Meromorphic Gammaℂ :=
  meromorphicOn_univ.mp meromorphicNFOn_Gammaℂ.meromorphicOn

/-- The real archimedean gamma factor is meromorphic on any subset of the plane. -/
@[fun_prop]
theorem meromorphicOn_Gammaℝ {U : Set ℂ} : MeromorphicOn Gammaℝ U :=
  meromorphic_Gammaℝ.meromorphicOn

/-- The complex archimedean gamma factor is meromorphic on any subset of the plane. -/
@[fun_prop]
theorem meromorphicOn_Gammaℂ {U : Set ℂ} : MeromorphicOn Gammaℂ U :=
  meromorphic_Gammaℂ.meromorphicOn

end TauCeti

namespace Complex

/-- Gamma has order zero exactly where its total value is nonzero. -/
theorem meromorphicOrderAt_Gamma_eq_zero_iff (s : ℂ) :
    meromorphicOrderAt Gamma s = 0 ↔ Gamma s ≠ 0 :=
  (MeromorphicNFOn.Gamma (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff

/-- The real archimedean factor has order zero exactly where its total value is nonzero. -/
theorem meromorphicOrderAt_Gammaℝ_eq_zero_iff (s : ℂ) :
    meromorphicOrderAt Gammaℝ s = 0 ↔ Gammaℝ s ≠ 0 :=
  (TauCeti.meromorphicNFOn_Gammaℝ (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff

/-- The complex archimedean factor has order zero exactly where its total value is nonzero. -/
theorem meromorphicOrderAt_Gammaℂ_eq_zero_iff (s : ℂ) :
    meromorphicOrderAt Gammaℂ s = 0 ↔ Gammaℂ s ≠ 0 :=
  (TauCeti.meromorphicNFOn_Gammaℂ (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff

/-- At an integer `k`, `Γ_ℝ` has order `-1` when `k` is a nonpositive even integer, and order `0`
otherwise. -/
theorem meromorphicOrderAt_Gammaℝ_intCast (k : ℤ) :
    meromorphicOrderAt Gammaℝ (k : ℂ) = if k ≤ 0 ∧ k % 2 = 0 then -1 else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(2 * n) := ⟨(-k / 2).toNat, by omega⟩
    exact (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr ⟨n, by push_cast; ring⟩
  · rw [meromorphicOrderAt_Gammaℝ_eq_zero_iff, Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have : k = -(2 * n) := by exact_mod_cast hn
    omega

/-- At an integer `k`, `Γ_ℂ` has order `-1` when `k ≤ 0`, and order `0` otherwise. -/
theorem meromorphicOrderAt_Gammaℂ_intCast (k : ℤ) :
    meromorphicOrderAt Gammaℂ (k : ℂ) = if k ≤ 0 then -1 else 0 := by
  rw [meromorphicOrderAt_Gammaℂ]
  split_ifs with h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n := ⟨(-k).toNat, by omega⟩
    push_cast
    exact meromorphicOrderAt_Gamma_neg_nat n
  · refine meromorphicOrderAt_Gamma_of_ne_neg_nat fun n hn ↦ h ?_
    have : k = -n := by exact_mod_cast hn
    omega

/-- The real archimedean factor at `1 - n` is regular for even `n` and has a simple pole for odd
`n`. -/
theorem meromorphicOrderAt_Gammaℝ_one_sub_nat (n : ℕ) :
    meromorphicOrderAt Gammaℝ (1 - n) = if Even n then 0 else -1 := by
  rw [show (1 - n : ℂ) = ((1 - n : ℤ) : ℂ) by simp, meromorphicOrderAt_Gammaℝ_intCast]
  by_cases h : n % 2 = 0
  · have h₁ : ¬(1 - (n : ℤ) ≤ 0 ∧ (1 - (n : ℤ)) % 2 = 0) := by omega
    simp only [h₁, Nat.even_iff, h, ↓reduceIte]
  · have h₁ : 1 - (n : ℤ) ≤ 0 ∧ (1 - (n : ℤ)) % 2 = 0 := by omega
    simp only [h₁, Nat.even_iff, h, and_self, ↓reduceIte]

/-- The poles `t = -a - k` (`k : ℕ`) of `t ↦ Γ(a + t)` that lie to the right of the vertical line
`Re t = σ`. There are finitely many, since `Re (-a - k) = -Re a - k`. -/
noncomputable def gammaPolesRightOf (a : ℂ) (σ : ℝ) : Finset ℂ :=
  (Finset.range ⌈-a.re - σ⌉₊).image fun k : ℕ ↦ -a - k

/-- Membership in `gammaPolesRightOf a σ` characterizes the poles `-a - k` strictly to the right
of `Re t = σ`. -/
@[simp]
theorem mem_gammaPolesRightOf {a t : ℂ} {σ : ℝ} :
    t ∈ gammaPolesRightOf a σ ↔ σ < t.re ∧ ∃ k : ℕ, t = -a - k := by
  simp only [gammaPolesRightOf, Finset.mem_image, Finset.mem_range, Nat.lt_ceil]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by simp; linarith, k, rfl⟩
  · rintro ⟨hσ, k, rfl⟩
    exact ⟨k, by simp at hσ; linarith, rfl⟩

/-- `gammaPolesRightOf a σ` is empty if and only if `-Re a ≤ σ`. -/
@[simp]
theorem gammaPolesRightOf_eq_empty_iff {a : ℂ} {σ : ℝ} :
    gammaPolesRightOf a σ = ∅ ↔ -a.re ≤ σ := by
  simp [gammaPolesRightOf, Nat.ceil_eq_zero]

/-- `gammaPolesRightOf a` is antitone in the abscissa `σ`: shifting `σ` to the left only adds
poles of `t ↦ Γ(a + t)` to the right of `Re t = σ`. -/
theorem gammaPolesRightOf_antitone (a : ℂ) : Antitone (gammaPolesRightOf a) :=
  fun _ _ h s hs ↦ by
    rw [mem_gammaPolesRightOf] at hs ⊢
    exact ⟨h.trans_lt hs.1, hs.2⟩

/-- The difference `gammaPolesRightOf a σ₁ \ gammaPolesRightOf a σ₂` is the image of the
ceiling interval `[⌈-Re a - σ₂⌉₊, ⌈-Re a - σ₁⌉₊)` under `k ↦ -a - k`. -/
theorem gammaPolesRightOf_sdiff (a : ℂ) (σ₁ σ₂ : ℝ) :
    gammaPolesRightOf a σ₁ \ gammaPolesRightOf a σ₂ =
      (Finset.Ico ⌈-a.re - σ₂⌉₊ ⌈-a.re - σ₁⌉₊).image fun k : ℕ ↦ -a - k := by
  have hinj : Function.Injective (fun k : ℕ ↦ -a - k) := fun _ _ h ↦
    Nat.cast_injective (by linear_combination -h)
  rw [gammaPolesRightOf, gammaPolesRightOf, ← Finset.image_sdiff _ _ hinj,
    ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.Ico_sdiff_Ico_left, Nat.zero_max]

/-- The poles of `t ↦ Γ(a + t) Γ(b + t)` to the right of the line `Re t = σ`. -/
theorem mem_gammaPolesRightOf_union {a b t : ℂ} {σ : ℝ} :
    t ∈ gammaPolesRightOf a σ ∪ gammaPolesRightOf b σ ↔
      σ < t.re ∧ ∃ k : ℕ, t = -a - k ∨ t = -b - k := by
  simp only [Finset.mem_union, mem_gammaPolesRightOf]
  grind

/-- A pole `t = -a - k` (`k : ℕ`) of `t ↦ Γ(a + t)` does not lie on a vertical line `Re t = σ`
that avoids those poles. -/
theorem re_ne_of_eq_neg_sub_natCast {a t : ℂ} {σ : ℝ} (ha : ∀ n : ℕ, a.re + σ ≠ -n)
    {k : ℕ} (ht : t = -a - k) : t.re ≠ σ := by
  subst ht
  exact fun h ↦ ha k (by simp at h; linarith)

/-- Every pole in `(gammaPolesRightOf a σ₁ ∪ gammaPolesRightOf b σ₁) \
(gammaPolesRightOf a σ₂ ∪ gammaPolesRightOf b σ₂)` lies in the open strip `σ₁ < Re t < σ₂`
whenever `Re t = σ₂` avoids the poles of `t ↦ Γ(a + t) Γ(b + t)`. -/
theorem re_mem_Ioo_of_mem_gammaPolesRightOf_union_sdiff {a b t : ℂ} {σ₁ σ₂ : ℝ}
    (ha₂ : ∀ n : ℕ, a.re + σ₂ ≠ -n) (hb₂ : ∀ n : ℕ, b.re + σ₂ ≠ -n)
    (ht : t ∈ (gammaPolesRightOf a σ₁ ∪ gammaPolesRightOf b σ₁) \
      (gammaPolesRightOf a σ₂ ∪ gammaPolesRightOf b σ₂)) :
    t.re ∈ Set.Ioo σ₁ σ₂ := by
  rw [Finset.mem_sdiff, mem_gammaPolesRightOf_union, mem_gammaPolesRightOf_union] at ht
  obtain ⟨⟨h₁, k, hkt⟩, h₂⟩ := ht
  have hne : t.re ≠ σ₂ := by
    rcases hkt with rfl | rfl
    · exact re_ne_of_eq_neg_sub_natCast ha₂ rfl
    · exact re_ne_of_eq_neg_sub_natCast hb₂ rfl
  exact ⟨h₁, lt_of_le_of_ne (not_lt.mp fun h ↦ h₂ ⟨h, k, hkt⟩) hne⟩

/-- If `t` lies in the closed strip `σ₁ ≤ Re t ≤ σ₂` outside
`(gammaPolesRightOf a σ₁ ∪ gammaPolesRightOf b σ₁) \
(gammaPolesRightOf a σ₂ ∪ gammaPolesRightOf b σ₂)` and `Re t = σ₁` avoids the poles of
`t ↦ Γ(a + t) Γ(b + t)`, then neither `a + t` nor `b + t` is a nonpositive integer. -/
theorem add_ne_neg_natCast_of_notMem_gammaPolesRightOf_union_sdiff {a b t : ℂ} {σ₁ σ₂ : ℝ}
    (ha₁ : ∀ n : ℕ, a.re + σ₁ ≠ -n) (hb₁ : ∀ n : ℕ, b.re + σ₁ ≠ -n)
    (h₁ : σ₁ ≤ t.re) (h₂ : t.re ≤ σ₂)
    (ht : t ∉ (gammaPolesRightOf a σ₁ ∪ gammaPolesRightOf b σ₁) \
      (gammaPolesRightOf a σ₂ ∪ gammaPolesRightOf b σ₂)) :
    (∀ m : ℕ, a + t ≠ -m) ∧ (∀ m : ℕ, b + t ≠ -m) := by
  have hpole {w : ℂ} (hw : ∀ m : ℕ, w + t = -m → ∃ k : ℕ, t = -a - k ∨ t = -b - k) :
      ∀ m : ℕ, w + t ≠ -m := fun m hm ↦ by
    obtain ⟨k, hkt⟩ := hw m hm
    have hne : t.re ≠ σ₁ := by
      rcases hkt with rfl | rfl
      · exact re_ne_of_eq_neg_sub_natCast ha₁ rfl
      · exact re_ne_of_eq_neg_sub_natCast hb₁ rfl
    refine ht (Finset.mem_sdiff.mpr ⟨mem_gammaPolesRightOf_union.mpr
      ⟨lt_of_le_of_ne h₁ hne.symm, k, hkt⟩, fun h ↦ ?_⟩)
    exact absurd (mem_gammaPolesRightOf_union.mp h).1 (not_lt.mpr h₂)
  exact ⟨hpole fun m hm ↦ ⟨m, .inl (by linear_combination hm)⟩,
    hpole fun m hm ↦ ⟨m, .inr (by linear_combination hm)⟩⟩

end Complex

/-- If `h` is complex differentiable at `-n` and vanishes there,
then `Γ(b) h(b) → (-1)ⁿ h′(-n) / n!` as `b → -n`. -/
theorem HasDerivAt.tendsto_Gamma_mul {n : ℕ} {h : ℂ → ℂ} {h' : ℂ}
    (hd : HasDerivAt h h' (-n)) (h0 : h (-n) = 0) :
    Tendsto (fun b ↦ Gamma b * h b) (𝓝[≠] (-n)) (𝓝 ((-1) ^ n / n.factorial * h')) := by
  refine ((tendsto_add_natCast_mul_Gamma n).mul hd.tendsto_slope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : b + n ≠ 0 := fun h ↦ hb (eq_neg_of_add_eq_zero_left h)
  rw [slope_def_field, h0, sub_zero, sub_neg_eq_add]
  field_simp

/-- If `h` is complex differentiable and `F` continuous at `-n`, and `F b = Γ(b) h(b)` in a
punctured neighborhood of `-n`, then
`F (-n) = (-1)ⁿ h′(-n) / n!`. -/
theorem ContinuousAt.eq_of_eq_Gamma_mul {n : ℕ} {F h : ℂ → ℂ} {h' : ℂ} (hF : ContinuousAt F (-n))
    (hFh : ∀ᶠ b in 𝓝[≠] (-(n : ℂ)), F b = Gamma b * h b) (hd : HasDerivAt h h' (-n)) :
    F (-n) = (-1) ^ n / n.factorial * h' := by
  have hF' := hF.tendsto.mono_left (nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ))
  -- `h` vanishes at `-n`, since `(b + n) Γ(b) h(b) = (b + n) F(b) → 0`
  have h0 : h (-n) = 0 := by
    have h₁ := (tendsto_add_natCast_mul_Gamma n).mul
      (hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ)))
    have h₂ : Tendsto (fun b : ℂ ↦ b + n) (𝓝[≠] (-(n : ℂ))) (𝓝 0) := by
      simpa using ((continuous_add_const (n : ℂ)).tendsto (-(n : ℂ))).mono_left nhdsWithin_le_nhds
    have h₃ := tendsto_nhds_unique (h₁.congr' (hFh.mono fun b hb ↦ by rw [hb, mul_assoc]))
      (h₂.mul hF')
    rw [zero_mul, mul_eq_zero] at h₃
    exact h₃.resolve_left (div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (Nat.cast_ne_zero.2 n.factorial_ne_zero))
  exact tendsto_nhds_unique (hF'.congr' hFh) (hd.tendsto_Gamma_mul h0)
