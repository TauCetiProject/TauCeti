/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriods
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Zeros, poles, residues and special values of the Jacobian elliptic functions

For `0 < τ.im`, with the quarter periods `K = jacobiK τ` and `iK′ = τK`, the Neville thetas
vanish exactly on four translates of the lattice `2Kℤ + 2iK′ℤ` (DLMF Tables 22.4.1–22.4.2):
`θ_s` at `2mK + 2niK′`, `θ_c` at `(2m + 1)K + 2niK′`, `θ_d` at `(2m + 1)K + (2n + 1)iK′` and
`θ_n` at `2mK + (2n + 1)iK′`. Every zero is simple, so each Glaisher quotient `pq` (`p ≠ q`) has
simple zeros at the zeros of `θ_p` and simple poles at the zeros of `θ_q`.

At the pole `iK′`, the functions `sn`, `cn`, `dn` have the residues `k⁻¹`, `−ik⁻¹` and `−i`
(DLMF Table 22.5.1), where `k = thetaModulus τ`; at `K` and `K + iK′` they take the special values
`sn K = 1`, `cn K = 0`, `dn K = k′`, `sn(K + iK′) = k⁻¹`, `cn(K + iK′) = −ik′k⁻¹` and
`dn(K + iK′) = 0` (Lawden (2.2.20)–(2.2.22); DLMF Table 22.5.1), with `k′ = thetaComplModulus τ`.

The zeros are those of the theta functions at `ζ = u/θ₃²(0|τ)`, with `π θ₃²(0|τ) = 2K`. The
residues and the special values follow from the quarter-period translations
`sn(u + iK′) = k⁻¹ ns(u)`, `cn(u + iK′) = −ik⁻¹ ds(u)`, `dn(u + iK′) = −i cs(u)` and
`θ_s(u) = u + O(u²)`.

## Main results

* `TauCeti.nevilleTheta_eq_zero_iff`: the zeros of the four Neville thetas.
* `TauCeti.deriv_nevilleTheta_ne_zero_of_eq_zero`,
  `TauCeti.analyticOrderAt_nevilleTheta_eq_one`: the zeros of the Neville thetas are simple.
* `TauCeti.meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_left`,
  `TauCeti.meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_right`: every zero and every pole of
  `pq` is simple.
* `TauCeti.tendsto_mul_jacobiGlaisherTau_s`: `u · rs(u) → θ_r(0)` as `u → 0`, the residue of
  `rs` at `0`.
* `TauCeti.tendsto_sub_mul_jacobiSnTau`: the residues of `sn`, `cn`, `dn` at `iK′`.
* `TauCeti.jacobiSnTau_jacobiK`, `TauCeti.jacobiCnTau_jacobiK`, `TauCeti.jacobiDnTau_jacobiK`,
  `TauCeti.jacobiSnTau_jacobiK_add_tau_mul_jacobiK`,
  `TauCeti.jacobiCnTau_jacobiK_add_tau_mul_jacobiK`,
  `TauCeti.jacobiDnTau_jacobiK_add_tau_mul_jacobiK`: the special values at `K` and `K + iK′`.
* `TauCeti.nevilleTheta_n_jacobiK_ne_zero`: `θ_n` does not vanish at `K`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.1.22)–(2.1.23),
  p. 26, (2.2.9)–(2.2.10), pp. 27–28, (2.2.20)–(2.2.22), p. 28, and §2.8, (2.8.5), p. 42.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.341, p. 504.
* NIST *Digital Library of Mathematical Functions*, Tables 22.4.1, 22.4.2 and 22.5.1.
-/

public section

open Complex Filter Topology
open scoped Real

namespace TauCeti

/-! ### Zeros -/

/-- A point `u` scaled by `θ₃²(0|τ)` is the lattice point `(x + yτ)π` exactly when
`u = 2xK + 2yτK`, where `K = (π/2) θ₃²(0|τ)`. -/
private theorem div_jacobiThetaThree_sq_eq_iff {τ : ℂ} (hτ : 0 < τ.im) (u x y : ℂ) :
    u / jacobiThetaThree 0 τ ^ 2 = (x + y * τ) * π ↔
      u = 2 * x * jacobiK τ + 2 * y * τ * jacobiK τ := by
  rw [div_eq_iff (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ)), jacobiK_def]
  constructor <;> intro h <;> linear_combination h

/-- **The zeros of the Neville thetas** (DLMF Tables 22.4.1–22.4.2): for `0 < τ.im`, with
`K = jacobiK τ` and `iK′ = τK`, `θ_s` vanishes exactly at `2mK + 2niK′`, `θ_c` at
`(2m + 1)K + 2niK′`, `θ_d` at `(2m + 1)K + (2n + 1)iK′` and `θ_n` at `2mK + (2n + 1)iK′`,
`m, n ∈ ℤ`. These are the zeros (`θ_p`) and the poles (`θ_q`) of `pq`. -/
theorem nevilleTheta_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    let K := jacobiK τ
    (nevilleTheta .s τ u = 0 ↔ ∃ m n : ℤ, u = 2 * m * K + 2 * n * τ * K) ∧
      (nevilleTheta .c τ u = 0 ↔ ∃ m n : ℤ, u = (2 * m + 1) * K + 2 * n * τ * K) ∧
      (nevilleTheta .d τ u = 0 ↔ ∃ m n : ℤ, u = (2 * m + 1) * K + (2 * n + 1) * τ * K) ∧
      (nevilleTheta .n τ u = 0 ↔ ∃ m n : ℤ, u = 2 * m * K + (2 * n + 1) * τ * K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [nevilleTheta_eq_zero_iff_zeroOffset hτ]
    refine exists_congr fun m ↦ exists_congr fun n ↦ ?_
    rw [div_jacobiThetaThree_sq_eq_iff hτ]
    simp only [JacobiLetter.zeroOffset_s, JacobiLetter.zeroOffset_c, JacobiLetter.zeroOffset_d,
      JacobiLetter.zeroOffset_n]
    push_cast
    constructor <;> intro h <;> linear_combination h

/-- Neville's `θ_p(·|τ)` is `u ↦ c θ(u/θ₃²(0|τ))` with `c ≠ 0` and `θ` one of the four entire
theta functions, whose zeros are simple. -/
private theorem exists_nevilleTheta_eq_const_mul_comp {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) :
    ∃ (c : ℂ) (θ : ℂ → ℂ), c ≠ 0 ∧ Differentiable ℂ θ ∧ (∀ z, θ z = 0 → deriv θ z ≠ 0) ∧
      nevilleTheta p τ = fun u ↦ c * θ (u / jacobiThetaThree 0 τ ^ 2) := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  cases p
  · refine ⟨jacobiThetaThree 0 τ ^ 2 / deriv (jacobiThetaOne · τ) 0, (jacobiThetaOne · τ),
      div_ne_zero (pow_ne_zero 2 h3) (deriv_jacobiThetaOne_zero_ne_zero hτ),
      differentiable_jacobiThetaOne hτ, fun _ ↦ deriv_jacobiThetaOne_ne_zero_of_eq_zero hτ,
      funext fun u ↦ ?_⟩
    rw [nevilleTheta_s]
    ring
  · refine ⟨(jacobiThetaTwo 0 τ)⁻¹, (jacobiThetaTwo · τ),
      inv_ne_zero (jacobiThetaTwo_zero_ne_zero hτ), differentiable_jacobiThetaTwo hτ,
      fun _ ↦ deriv_jacobiThetaTwo_ne_zero_of_eq_zero hτ, funext fun u ↦ ?_⟩
    rw [nevilleTheta_c, div_eq_inv_mul]
  · refine ⟨(jacobiThetaThree 0 τ)⁻¹, (jacobiThetaThree · τ), inv_ne_zero h3,
      differentiable_jacobiThetaThree hτ, fun _ ↦ deriv_jacobiThetaThree_ne_zero_of_eq_zero hτ,
      funext fun u ↦ ?_⟩
    rw [nevilleTheta_d, div_eq_inv_mul]
  · refine ⟨(jacobiThetaFour 0 τ)⁻¹, (jacobiThetaFour · τ),
      inv_ne_zero (jacobiThetaFour_zero_ne_zero hτ), differentiable_jacobiThetaFour hτ,
      fun _ ↦ deriv_jacobiThetaFour_ne_zero_of_eq_zero hτ, funext fun u ↦ ?_⟩
    rw [nevilleTheta_n, div_eq_inv_mul]

/-- **The zeros of the Neville thetas are simple**: for `0 < τ.im`, `θ_p′(u|τ) ≠ 0` wherever
`θ_p(u|τ) = 0`. -/
theorem deriv_nevilleTheta_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {p : JacobiLetter}
    {u : ℂ} (hu : nevilleTheta p τ u = 0) : deriv (nevilleTheta p τ) u ≠ 0 := by
  obtain ⟨c, θ, hc, hθ, hθ', hp⟩ := exists_nevilleTheta_eq_const_mul_comp hτ p
  have h3 := pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ)
  rw [hp] at hu ⊢
  have hu' : θ (u / jacobiThetaThree 0 τ ^ 2) = 0 := (mul_eq_zero.1 hu).resolve_left hc
  -- the chain rule through `ζ = u/θ₃²(0|τ)`
  have hd : HasDerivAt (fun u ↦ c * θ (u / jacobiThetaThree 0 τ ^ 2))
      (c * (deriv θ (u / jacobiThetaThree 0 τ ^ 2) * (1 / jacobiThetaThree 0 τ ^ 2))) u :=
    ((hθ _).hasDerivAt.comp u ((hasDerivAt_id' u).div_const _)).const_mul c
  rw [hd.deriv]
  exact mul_ne_zero hc (mul_ne_zero (hθ' _ hu') (div_ne_zero one_ne_zero h3))

/-- The analytic order of `θ_p(·|τ)` at each of its zeros is `1`, for `0 < τ.im`. -/
theorem analyticOrderAt_nevilleTheta_eq_one {τ : ℂ} (hτ : 0 < τ.im) {p : JacobiLetter}
    {u : ℂ} (hu : nevilleTheta p τ u = 0) : analyticOrderAt (nevilleTheta p τ) u = 1 :=
  ((differentiable_nevilleTheta p τ).analyticAt u).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    hu (deriv_nevilleTheta_ne_zero_of_eq_zero hτ hu)

/-- The meromorphic order of `θ_p(·|τ)` at `u` is `1` at a zero and `0` elsewhere. -/
private theorem meromorphicOrderAt_nevilleTheta {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter)
    (u : ℂ) :
    meromorphicOrderAt (nevilleTheta p τ) u = if nevilleTheta p τ u = 0 then 1 else 0 := by
  have ha := (differentiable_nevilleTheta p τ).analyticAt u
  rw [ha.meromorphicOrderAt_eq]
  split_ifs with hu
  · simp [analyticOrderAt_nevilleTheta_eq_one hτ hu]
  · simp [ha.analyticOrderAt_eq_zero.2 hu]

/-- The meromorphic order of `pq(·|τ)` is the order of `θ_p` minus the order of `θ_q`. -/
private theorem meromorphicOrderAt_jacobiGlaisherTau {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter)
    (u : ℂ) : meromorphicOrderAt (jacobiGlaisherTau p q τ) u =
      (if nevilleTheta p τ u = 0 then 1 else 0) - (if nevilleTheta q τ u = 0 then 1 else 0) := by
  rw [show jacobiGlaisherTau p q τ = nevilleTheta p τ / nevilleTheta q τ from
      funext (jacobiGlaisherTau_def p q τ),
    meromorphicOrderAt_div ((differentiable_nevilleTheta p τ).analyticAt u).meromorphicAt
      ((differentiable_nevilleTheta q τ).analyticAt u).meromorphicAt,
    meromorphicOrderAt_nevilleTheta hτ, meromorphicOrderAt_nevilleTheta hτ]

/-- **The zeros of `pq` are simple**: for `0 < τ.im` and `p ≠ q`, `pq(·|τ)` has a zero of order
`1` at every zero of `θ_p`. -/
theorem meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_left {τ : ℂ} (hτ : 0 < τ.im)
    {p q : JacobiLetter} (hpq : p ≠ q) {u : ℂ} (hu : nevilleTheta p τ u = 0) :
    meromorphicOrderAt (jacobiGlaisherTau p q τ) u = 1 := by
  simp [meromorphicOrderAt_jacobiGlaisherTau hτ, hu, nevilleTheta_ne_zero_of_eq_zero hτ hpq hu]

/-- **The poles of `pq` are simple**: for `0 < τ.im` and `p ≠ q`, `pq(·|τ)` has a pole of order
`1` at every zero of `θ_q`. -/
theorem meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_right {τ : ℂ} (hτ : 0 < τ.im)
    {p q : JacobiLetter} (hpq : p ≠ q) {u : ℂ} (hu : nevilleTheta q τ u = 0) :
    meromorphicOrderAt (jacobiGlaisherTau p q τ) u = -1 := by
  simp [meromorphicOrderAt_jacobiGlaisherTau hτ, hu,
    nevilleTheta_ne_zero_of_eq_zero hτ (Ne.symm hpq) hu]

/-! ### Residues -/

/-- **The residue of `rs` at `0`**: for every letter `r`, `u · rs(u|τ) → θ_r(0|τ)` as `u → 0`,
`u ≠ 0`, since `θ_s(u|τ) = u + O(u²)` for `0 < τ.im` (for `τ.im ≤ 0` both sides are `0`). -/
theorem tendsto_mul_jacobiGlaisherTau_s (τ : ℂ) (r : JacobiLetter) :
    Tendsto (fun u ↦ u * jacobiGlaisherTau r .s τ u) (𝓝[≠] 0) (𝓝 (nevilleTheta r τ 0)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  -- `θ_s(u)/u → 1`, the slope of `θ_s` at `0`
  have hs : Tendsto (fun u ↦ nevilleTheta .s τ u / u) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_nevilleTheta_s_zero hτ).tendsto_slope.congr fun u ↦ ?_
    rw [slope_def_field, nevilleTheta_s_zero, sub_zero, sub_zero]
  have hr : Tendsto (nevilleTheta r τ) (𝓝[≠] 0) (𝓝 (nevilleTheta r τ 0)) :=
    ((differentiable_nevilleTheta r τ).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hr.mul (hs.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  simp only [jacobiGlaisherTau_def, inv_div]
  field_simp [hu]

/-- **The residues of `sn`, `cn`, `dn` at `iK′ = τK`** (DLMF Table 22.5.1): for `0 < τ.im`,
`(u − iK′) sn(u) → k⁻¹`, `(u − iK′) cn(u) → −ik⁻¹` and `(u − iK′) dn(u) → −i` as `u → iK′`,
`u ≠ iK′`, where `k = thetaModulus τ`. -/
theorem tendsto_sub_mul_jacobiSnTau {τ : ℂ} (hτ : 0 < τ.im) :
    let p := τ * jacobiK τ
    Tendsto (fun u ↦ (u - p) * jacobiSnTau τ u) (𝓝[≠] p) (𝓝 (thetaModulus τ)⁻¹) ∧
      Tendsto (fun u ↦ (u - p) * jacobiCnTau τ u) (𝓝[≠] p) (𝓝 (-I * (thetaModulus τ)⁻¹)) ∧
      Tendsto (fun u ↦ (u - p) * jacobiDnTau τ u) (𝓝[≠] p) (𝓝 (-I)) := by
  dsimp only
  -- move the pole to the origin: `𝓝[≠] (τK)` is the image of `𝓝[≠] 0` under `v ↦ v + τK`
  have hp : 𝓝[≠] (τ * jacobiK τ) = map (· + τ * jacobiK τ) (𝓝[≠] 0) := by
    rw [map_add_right_nhdsNE, zero_add]
  simp only [hp, tendsto_map'_iff, Function.comp_def, add_sub_cancel_right,
    jacobiSnTau_add_tau_mul_jacobiK, jacobiCnTau_add_tau_mul_jacobiK,
    jacobiDnTau_add_tau_mul_jacobiK]
  have hn := tendsto_mul_jacobiGlaisherTau_s τ .n
  have hd := tendsto_mul_jacobiGlaisherTau_s τ .d
  have hc := tendsto_mul_jacobiGlaisherTau_s τ .c
  rw [nevilleTheta_n_zero hτ] at hn
  rw [nevilleTheta_d_zero hτ] at hd
  rw [nevilleTheta_c_zero hτ] at hc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one, mul_left_comm] using hn.const_mul (thetaModulus τ)⁻¹
  · simpa only [mul_one, mul_left_comm] using hd.const_mul (-I * (thetaModulus τ)⁻¹)
  · simpa only [mul_one, mul_left_comm] using hc.const_mul (-I)

/-! ### Special values -/

/-- `sn(K|τ) = 1` for `0 < τ.im` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiSnTau_jacobiK {τ : ℂ} (hτ : 0 < τ.im) : jacobiSnTau τ (jacobiK τ) = 1 := by
  simpa [jacobiGlaisherTau_def, hτ] using jacobiSnTau_add_jacobiK τ 0

/-- `θ_n` does not vanish at the quarter period `K` for `0 < τ.im`, as `sn K = 1`. -/
theorem nevilleTheta_n_jacobiK_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    nevilleTheta .n τ (jacobiK τ) ≠ 0 := fun h ↦ by
  have h1 := jacobiSnTau_jacobiK hτ
  simp [jacobiGlaisherTau_def, h] at h1

/-- `cn(K|τ) = 0`, for every `τ` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiCnTau_jacobiK (τ : ℂ) : jacobiCnTau τ (jacobiK τ) = 0 := by
  simpa [jacobiGlaisherTau_def] using jacobiCnTau_add_jacobiK τ 0

/-- `dn(K|τ) = k′`, for every `τ`, where `k′ = thetaComplModulus τ` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiDnTau_jacobiK (τ : ℂ) : jacobiDnTau τ (jacobiK τ) = thetaComplModulus τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaComplModulus_undef hτ]
  simpa [jacobiGlaisherTau_def, hτ] using jacobiDnTau_add_jacobiK τ 0

/-- `sn(K + iK′|τ) = k⁻¹`, for every `τ`, with `iK′ = τK` and `k = thetaModulus τ`
(DLMF Table 22.5.1). -/
@[simp]
theorem jacobiSnTau_jacobiK_add_tau_mul_jacobiK (τ : ℂ) :
    jacobiSnTau τ (jacobiK τ + τ * jacobiK τ) = (thetaModulus τ)⁻¹ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaModulus_undef hτ]
  -- `jacobiSnTau` is the abbreviation `jacobiGlaisherTau .s .n`
  have h : jacobiGlaisherTau .s .n τ (jacobiK τ) = 1 := jacobiSnTau_jacobiK hτ
  rw [jacobiSnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_swap, h, inv_one, mul_one]

/-- `cn(K + iK′|τ) = −ik′k⁻¹`, for every `τ`, with `iK′ = τK`, `k = thetaModulus τ` and
`k′ = thetaComplModulus τ` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiCnTau_jacobiK_add_tau_mul_jacobiK (τ : ℂ) :
    jacobiCnTau τ (jacobiK τ + τ * jacobiK τ) =
      -I * thetaComplModulus τ * (thetaModulus τ)⁻¹ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaModulus_undef hτ]
  have hs := nevilleTheta_s_add_jacobiK τ 0
  have hd := nevilleTheta_d_add_jacobiK τ 0
  rw [zero_add] at hs hd
  rw [jacobiCnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_def, hs, hd, nevilleTheta_c_zero hτ,
    nevilleTheta_n_zero hτ, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- `dn(K + iK′|τ) = 0`, for every `τ`, with `iK′ = τK` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiDnTau_jacobiK_add_tau_mul_jacobiK (τ : ℂ) :
    jacobiDnTau τ (jacobiK τ + τ * jacobiK τ) = 0 := by
  have hc := nevilleTheta_c_add_jacobiK τ 0
  rw [zero_add, nevilleTheta_s_zero, mul_zero] at hc
  rw [jacobiDnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_def, hc, zero_div, mul_zero]

end TauCeti
