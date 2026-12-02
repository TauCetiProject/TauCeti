/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The solution space of Kummer's equation

Kummer's equation `z w'' + (b − z) w' − a w = 0` (DLMF 13.2.1) has a singular point at `0`. For
`(a, b) ≠ (0, 0)` it is a regular singular point, with exponents `0` and `1 − b`; for
`a = b = 0` the equation is `z (w'' − w') = 0`, and after division by `z` the origin is an
ordinary point. With Olver's regularized function `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z`,
this file studies the regularized pair `𝐌(a, b, z)` and `z^{1−b} 𝐌(a − b + 1, 2 − b, z)`, the
latter on the slit plane. Both functions solve Kummer's equation for all `a` and `b`; for
`b ∉ ℤ` they form a Frobenius basis at `0`, while for every integer `b` their Wronskian vanishes
and they are linearly dependent on the slit plane (for example, at `b = 1` they coincide, and for
some integers `b` one of them vanishes identically). This file proves:

* the shifted function `z^{1−b} 𝐌(a − b + 1, 2 − b, z)` is holomorphic on the slit plane and
  solves Kummer's equation there, for all `a` and `b`;
* a solution on a preconnected open set is determined by its value and derivative at one nonzero
  point of the set, given the equation near that point;
* for any two solutions on a preconnected open subset of the slit plane,
  `z^b e^{−z} 𝒲{f, g}(z)` is constant (Abel's identity);
* the Wronskian of the regularized pair (DLMF 13.2.33)
  `𝒲{𝐌(a, b, z), z^{1−b} 𝐌(a − b + 1, 2 − b, z)} = sin(πb) z^{−b} e^z / π` on the slit plane,
  for all `a` and `b`; it vanishes exactly at integer `b`
  (`Complex.wronskian_regularizedHGFun_singleton_cpow_mul_ne_zero_iff`);
* for `b ∉ ℤ`, every solution on a preconnected open subset of the slit plane is
  `c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)`, and the coefficients of such a
  combination are determined by its values on any set accumulating at a nonzero point, in
  particular on any nonempty open set.

## Main results

* `Complex.differentiableOn_cpow_mul_regularizedHGFun_singleton`,
  `Complex.cpow_mul_regularizedHGFun_singleton_ode`: the shifted solution.
* `IsOpen.eqOn_of_kummerEquation`: uniqueness from the value and derivative at a point.
* `IsOpen.exists_cpow_mul_exp_neg_mul_wronskian_eq_of_kummerEquation`: Abel's identity.
* `Complex.wronskian_regularizedHGFun_singleton_cpow_mul`: the Wronskian (DLMF 13.2.33), and
  `Complex.wronskian_regularizedHGFun_singleton_cpow_mul_ne_zero_iff`: it is nonzero exactly for
  `b ∉ ℤ`.
* `IsOpen.exists_eq_mul_add_mul_of_kummerEquation`: the pair spans the solutions for `b ∉ ℤ`,
  and `AccPt.eq_and_eq_of_kummer_pair_combination_eq`,
  `IsOpen.eq_and_eq_of_kummer_pair_combination_eq`: the coefficients are unique.

## Implementation notes

Both functions are Frobenius series representations in the sense of
`TauCeti.regularSingular_solution`, with the prefactors `1` and `z^(1−b)`, whose constant
coefficients `1 / Γ(b)` and `1 / Γ(2 − b)` may vanish (so `0` and `1 − b` need not be the actual
leading exponents), for `z w'' + (b − z) w' − a w = 0` in the normalized form
`w'' + ((b − z) / z) w' − (a / z) w = 0`, whose coefficient series are `z · (b − z) / z = b − z`
and `z² · (−a / z) = −a z` (the private `kummerFs b` and `kummerGs a`). The recursion of the
Frobenius coefficients is the recursion `(n + 1)(n + b) cₙ₊₁ = (n + a) cₙ` of the coefficients
`cₙ = (a)ₙ / (n! Γ(b + n))` of `𝐌(a, b, ·)`, the singleton case of
`Complex.add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one`.
The Wronskian is then `TauCeti.regularSingular_wronskian`:
`(1 − b) z^{−b} e^z / (Γ(b) Γ(2 − b))`, and `(1 − b) / (Γ(b) Γ(2 − b)) = 1 / (Γ(b) Γ(1 − b)) =
sin(πb) / π` by the recurrence and the reflection formula of `Γ`
(`Complex.one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub`). This holds for every `b`, the integers
included. Abel's identity is the Sturm–Liouville form `TauCeti.mul_wronskian_eq_of_sturmLiouville`
of Kummer's equation with the weight `z^b e^{−z}`.

The Wronskian computation is adapted from `kummer_pair_wronskian_core`,
`wronskian_kummer_pair_of_nonpole` and `wronskian_regularizedHGFun` in
`DLMF/Confluent/BasicProperties/Wronskians.lean`, and the shifted solution from
`confluent_operator_cpow_mul` and `kummerM_shifted_frobenius_ode` in
`DLMF/Confluent/FrobeniusPair.lean`, of B. Braams' lean-DLMF (Apache-2.0). There the regularized
Wronskian is derived, for `b ∉ ℤ`, from a computation for the unregularized `M`; here it is
proved directly for all `b`.

## References

* NIST *Digital Library of Mathematical Functions*, 13.2.1 and 13.2.33,
  <https://dlmf.nist.gov/13.2>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (7.6) and (7.10).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Real Topology

namespace Complex

/-! ### Kummer's equation as a Frobenius problem at `0` -/

/-- The coefficients `b, −1, 0, 0, …` of the series `z · (b − z) / z = b − z` of the
first-derivative term of Kummer's equation in normalized form. -/
private def kummerFs (b : ℂ) (s : ℕ) : ℂ :=
  if s = 0 then b else if s = 1 then -1 else 0

/-- The coefficients `0, −a, 0, 0, …` of the series `z² · (−a / z) = −a z` of the zeroth-order
term of Kummer's equation in normalized form. -/
private def kummerGs (a : ℂ) (s : ℕ) : ℂ :=
  if s = 1 then -a else 0

/-- The series `z · (b − z) / z = b − z`. -/
private theorem hasSum_kummer_fs (b : ℂ) {z : ℂ} (hz : 0 < ‖z - 0‖) :
    HasSum (fun s : ℕ => kummerFs b s * (z - 0) ^ s) ((z - 0) * ((b - z) / z)) := by
  have hz0 : z ≠ 0 := by simpa using hz
  convert (hasSum_ite_eq 0 b).add (hasSum_ite_eq 1 (-z)) using 1
  · ext s
    rcases s with _ | _ | s <;> simp [kummerFs]
  · field_simp
    ring

/-- The series `z² · (−a / z) = −a z` (at `z = 0` both sides are `0`). -/
private theorem hasSum_kummer_gs (a z : ℂ) :
    HasSum (fun s : ℕ => kummerGs a s * (z - 0) ^ s) ((z - 0) ^ 2 * (-a / z)) := by
  simp only [sub_zero]
  convert hasSum_ite_eq 1 (-a * z) using 1
  · ext s
    simp only [kummerGs]
    split_ifs with h
    · rw [h, pow_one]
    · rw [zero_mul]
  · rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · field_simp

/-- The Frobenius recursion of Kummer's equation at the exponent `ρ`, for coefficients with
`(ρ + n + 1)(ρ + n + b) cₙ₊₁ = (ρ + n + a) cₙ`. -/
private theorem kummer_recursion (a b ρ : ℂ) {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, (ρ + n + 1) * (ρ + n + b) * c (n + 1) = (ρ + n + a) * c n) (s : ℕ)
    (hs : 1 ≤ s) :
    ((ρ + s) * (ρ + s - 1) + kummerFs b 0 * (ρ + s) + kummerGs a 0) * c s =
      -∑ k ∈ range s, ((ρ + k) * kummerFs b (s - k) + kummerGs a (s - k)) * c k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  -- only the last term `k = n` of the sum is nonzero
  rw [sum_range_succ, sum_eq_zero fun k hk => ?_]
  · simp only [kummerFs, kummerGs, ↓reduceIte, zero_ne_one, Nat.add_sub_cancel_left,
      one_ne_zero]
    push_cast
    linear_combination hc n
  · have hkn : k < n := mem_range.1 hk
    have h₀ : n + 1 - k ≠ 0 := by omega
    have h₁ : n + 1 - k ≠ 1 := by omega
    simp [kummerFs, kummerGs, h₀, h₁]

/-- The coefficients `cₙ` of `𝐌(a, b, ·)` satisfy `(n + 1)(n + b) cₙ₊₁ = (n + a) cₙ`. -/
private theorem regularizedHGFunCoeff_singleton_succ (a b : ℂ) (n : ℕ) :
    (n + 1) * (n + b) * regularizedHGFunCoeff {a} {b} (n + 1) =
      (n + a) * regularizedHGFunCoeff {a} {b} n := by
  have h := add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one {a} {b} n
  simp only [Multiset.map_singleton, Multiset.prod_singleton] at h
  linear_combination h

/-- `𝐌(a, b, ·)` as a Frobenius series at the exponent `0`. -/
private theorem regularizedHGFun_singleton_eq_frobenius (a b : ℂ) :
    regularizedHGFun {a} {b} =
      fun z => (z - 0) ^ (0 : ℂ) * ∑' s, regularizedHGFunCoeff {a} {b} s * (z - 0) ^ s :=
  funext fun z => by
    rw [sub_zero, cpow_zero, one_mul, (hasSum_regularizedHGFun (by simp) z).tsum_eq]

/-- The shifted function `z^{1−b} 𝐌(a − b + 1, 2 − b, z)` as a Frobenius series at the exponent
`1 − b`. -/
private theorem cpow_mul_regularizedHGFun_singleton_eq_frobenius (a b : ℂ) :
    (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) =
      fun z => (z - 0) ^ (1 - b) *
        ∑' s, regularizedHGFunCoeff {a - b + 1} {2 - b} s * (z - 0) ^ s :=
  funext fun z => by rw [sub_zero, (hasSum_regularizedHGFun (by simp) z).tsum_eq]

/-- The Frobenius recursion for the coefficients of `𝐌(a, b, ·)` at the exponent `0` (for `s = 0`
it is the indicial equation). -/
private theorem kummer_recursion_zero (a b : ℂ) (s : ℕ) :
    ((0 + s) * (0 + s - 1) + kummerFs b 0 * (0 + s) + kummerGs a 0) *
        regularizedHGFunCoeff {a} {b} s =
      -∑ k ∈ range s, ((0 + k) * kummerFs b (s - k) + kummerGs a (s - k)) *
        regularizedHGFunCoeff {a} {b} k := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp [kummerGs]
  · exact kummer_recursion a b 0 (fun n => by
      linear_combination regularizedHGFunCoeff_singleton_succ a b n) s hs

/-- The Frobenius recursion for the coefficients of the shifted function at the exponent
`1 − b` (for `s = 0` it is the indicial equation). -/
private theorem kummer_recursion_one_sub (a b : ℂ) (s : ℕ) :
    ((1 - b + s) * (1 - b + s - 1) + kummerFs b 0 * (1 - b + s) + kummerGs a 0) *
        regularizedHGFunCoeff {a - b + 1} {2 - b} s =
      -∑ k ∈ range s, ((1 - b + k) * kummerFs b (s - k) + kummerGs a (s - k)) *
        regularizedHGFunCoeff {a - b + 1} {2 - b} k := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp only [kummerFs, kummerGs, CharP.cast_eq_zero, add_zero, ↓reduceIte, zero_ne_one,
      range_zero, sum_empty, neg_zero]
    ring
  · exact kummer_recursion a b (1 - b) (fun n => by
      linear_combination regularizedHGFunCoeff_singleton_succ (a - b + 1) (2 - b) n) s hs

/-- The shifted solution: on the slit plane the shifted function solves the normalized Kummer
equation. -/
private theorem frobenius_shifted (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z +
        (b - z) / z * deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z +
      -a / z * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) = 0 :=
  (TauCeti.regularSingular_solution (z₀ := 0) (r := ‖z‖ + 1) (f := fun z => (b - z) / z)
    (g := fun z => -a / z) (fun _ hz _ => hasSum_kummer_fs b hz)
    (fun _ _ _ => hasSum_kummer_gs a _) (by simp [kummerFs, kummerGs]; ring)
    (fun s _ => kummer_recursion_one_sub a b s)
    (cpow_mul_regularizedHGFun_singleton_eq_frobenius a b)).2.2 z (by simpa using hz) (by simp)

/-! ### The shifted solution and uniqueness -/

/-- The shifted function `z^{1−b} 𝐌(a − b + 1, 2 − b, z)` is holomorphic on the slit plane. -/
theorem differentiableOn_cpow_mul_regularizedHGFun_singleton (a b : ℂ) :
    DifferentiableOn ℂ (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w)
      slitPlane :=
  (differentiableOn_id.cpow_const fun _ hz => hz).mul
    (differentiable_regularizedHGFun_of_card_le (by simp)).differentiableOn

/-- The shifted solution: `w = z^{1−b} 𝐌(a − b + 1, 2 − b, z)` satisfies Kummer's equation
`z w'' + (b − z) w' − a w = 0` on the slit plane, for all `a` and `b` (DLMF 13.2.1). -/
theorem cpow_mul_regularizedHGFun_singleton_ode (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * deriv^[2] (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z +
        (b - z) * deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z -
      a * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) = 0 := by
  have h := frobenius_shifted a b hz
  have hz0 := slitPlane_ne_zero hz
  rw [Function.iterate_succ_apply, Function.iterate_one]
  field_simp at h
  linear_combination h

/-- **Uniqueness for Kummer's equation.** On a preconnected open set `U`, two holomorphic
functions whose Kummer operators `z w'' + (b − z) w' − a w` agree near a point `z₀ ≠ 0` of `U`,
and which have the same value and derivative at `z₀`, agree on `U`. -/
theorem _root_.IsOpen.eqOn_of_kummerEquation {a b z₀ : ℂ} {U : Set ℂ} {w₁ w₂ : ℂ → ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U) (hz₀' : z₀ ≠ 0)
    (hw₁ : DifferentiableOn ℂ w₁ U) (hw₂ : DifferentiableOn ℂ w₂ U)
    (he : ∀ᶠ z in 𝓝 z₀, z * deriv^[2] w₁ z + (b - z) * deriv w₁ z - a * w₁ z =
      z * deriv^[2] w₂ z + (b - z) * deriv w₂ z - a * w₂ z)
    (h₀ : w₁ z₀ = w₂ z₀) (h₁ : deriv w₁ z₀ = deriv w₂ z₀) : EqOn w₁ w₂ U := by
  refine TauCeti.eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq (f := fun z => (b - z) / z)
    (g := fun z => -a / z) hU hUc hz₀ (by fun_prop (disch := exact hz₀'))
    (by fun_prop (disch := exact hz₀')) hw₁ hw₂ ?_ h₀ h₁
  filter_upwards [he, eventually_ne_nhds hz₀'] with z e hz0
  rw [Function.iterate_succ_apply, Function.iterate_one, Function.iterate_succ_apply,
    Function.iterate_one] at e
  field_simp
  linear_combination e

/-- Kummer's equation in the form `P w'' + Q w' + R w = 0` of the second-order linear API. -/
private theorem kummer_secondOrder {a b : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, z * deriv^[2] f z + (b - z) * deriv f z - a * f z = 0) (z : ℂ)
    (hz : z ∈ U ∩ univ) : z * deriv (deriv f) z + (b - z) * deriv f z + -a * f z = 0 := by
  have h := hf z hz.1
  rw [Function.iterate_succ_apply, Function.iterate_one] at h
  linear_combination h

/-! ### Wronskians -/

/-- **Abel's identity for Kummer's equation.** On a preconnected open subset `U` of the slit
plane, for two holomorphic solutions `f`, `g` of `z w'' + (b − z) w' − a w = 0`, the function
`z^b e^{−z} 𝒲{f, g}(z)`, with `𝒲{f, g} = f g' − f' g`, is constant. -/
theorem _root_.IsOpen.exists_cpow_mul_exp_neg_mul_wronskian_eq_of_kummerEquation {a b : ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfe : ∀ z ∈ U, z * deriv^[2] f z + (b - z) * deriv f z - a * f z = 0)
    (hge : ∀ z ∈ U, z * deriv^[2] g z + (b - z) * deriv g z - a * g z = 0) :
    ∃ C : ℂ, ∀ z ∈ U, z ^ b * exp (-z) * (f z * deriv g z - deriv f z * g z) = C := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, fun z hz => hz.elim⟩
  -- the weight `p(z) = z^b e^{−z}` has `p′ = p (b − z) / z`
  have hp (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => z ^ b * exp (-z)) (z ^ b * exp (-z) * (b - z) / z) z := by
    have hz0 := slitPlane_ne_zero (hUs hz)
    have h := hasDerivAt_add_cpow_mul_exp_mul b 0 (-1) (z := z) (by simpa using hUs hz)
    simp only [add_zero, neg_one_mul] at h
    refine h.congr_deriv ?_
    field_simp
    ring
  -- Kummer's equation times `p / z` is the Sturm–Liouville equation `(p w′)′ − (a p / z) w = 0`
  have hSL {w : ℂ → ℂ} (hw : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0)
      (z : ℂ) (hz : z ∈ U) : z ^ b * exp (-z) * deriv (deriv w) z +
        z ^ b * exp (-z) * (b - z) / z * deriv w z + -a * (z ^ b * exp (-z)) / z * w z = 0 := by
    have hz0 := slitPlane_ne_zero (hUs hz)
    have h := hw z hz
    rw [Function.iterate_succ_apply, Function.iterate_one] at h
    field_simp
    linear_combination z ^ b * exp (-z) * h
  exact ⟨_, fun z hz => TauCeti.mul_wronskian_eq_of_sturmLiouville
    (p' := fun z => z ^ b * exp (-z) * (b - z) / z) (q := fun z => -a * (z ^ b * exp (-z)) / z)
    hU hUc hp hf (hf.deriv hU) hg (hg.deriv hU) (hSL hfe) (hSL hge) hz hz₀⟩

/-- **The Wronskian of the regularized pair of Kummer's equation** (DLMF 13.2.33): on the slit
plane, for all `a` and `b`,
`𝒲{𝐌(a, b, z), z^{1−b} 𝐌(a − b + 1, 2 − b, z)} = sin(πb) z^{−b} e^z / π`. -/
theorem wronskian_regularizedHGFun_singleton_cpow_mul (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z *
          deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z -
        deriv (regularizedHGFun {a} {b}) z *
          (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) =
      sin (π * b) * z ^ (-b) * exp z / π := by
  have h := TauCeti.regularSingular_wronskian (z₀ := 0) (α₁ := 0) (α₂ := 1 - b) (r := ‖z‖ + 1)
    (f := fun z => (b - z) / z) (g := fun z => -a / z) (fun _ hz _ => hasSum_kummer_fs b hz)
    (fun _ _ _ => hasSum_kummer_gs a _) (fun α => by simp [kummerFs, kummerGs]; ring)
    (fun s _ => kummer_recursion_zero a b s) (fun s _ => kummer_recursion_one_sub a b s)
    (regularizedHGFun_singleton_eq_frobenius a b)
    (cpow_mul_regularizedHGFun_singleton_eq_frobenius a b) (by simpa using hz) (by simp)
  -- the exponential factor: only the first coefficient `−1` of `b − z` beyond the constant term
  have hexp : ∑' s : ℕ, kummerFs b (s + 1) / (s + 1) * (z - 0) ^ (s + 1) = -z := by
    rw [tsum_eq_single 0 fun s hs => by simp [kummerFs, hs]]
    simp [kummerFs]
  rw [hexp] at h
  simp only [kummerFs, neg_neg, sub_zero, regularizedHGFunCoeff_singleton_zero, ↓reduceIte,
    one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub] at h
  rw [h]
  ring

/-! ### The solution space -/

/-- The Wronskian of the regularized pair does not vanish at a point of the slit plane exactly when
`b ∉ ℤ`. -/
theorem wronskian_regularizedHGFun_singleton_cpow_mul_ne_zero_iff (a : ℂ) {b z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z *
          deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z -
        deriv (regularizedHGFun {a} {b}) z *
          (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) ≠ 0 ↔ ∀ n : ℤ, b ≠ n := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [wronskian_regularizedHGFun_singleton_cpow_mul a b hz, Ne, div_eq_zero_iff, mul_eq_zero,
    mul_eq_zero, sin_eq_zero_iff]
  simp only [cpow_eq_zero_iff, slitPlane_ne_zero hz, false_and, exp_ne_zero, hπ, or_false,
    not_exists]
  exact forall_congr' fun n => not_congr (by rw [mul_comm, mul_left_inj' hπ])

/-- **The regularized pair spans the solutions of Kummer's equation** for `b ∉ ℤ`: on a
preconnected open subset `U` of the slit plane, every holomorphic solution of
`z w'' + (b − z) w' − a w = 0` is `c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)` with
constants `c₁`, `c₂`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_of_kummerEquation {a b : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hb : ∀ n : ℤ, b ≠ n) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane)
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    ∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z = c₁ * regularizedHGFun {a} {b} z +
      c₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ (P := fun z => z)
    (Q := fun z => b - z) (R := fun _ => -a) (fun z hz => slitPlane_ne_zero (hUs hz.1))
    (differentiable_regularizedHGFun_of_card_le (by simp)).differentiableOn
    ((differentiableOn_cpow_mul_regularizedHGFun_singleton a b).mono hUs) hw
    (kummer_secondOrder fun z _ => regularizedHGFun_singleton_ode a b z)
    (kummer_secondOrder fun z hz => cpow_mul_regularizedHGFun_singleton_ode a b (hUs hz))
    (kummer_secondOrder hwe) hz₀
    ((wronskian_regularizedHGFun_singleton_cpow_mul_ne_zero_iff a (hUs hz₀)).2 hb)

/-- **The coefficients in the regularized pair are unique** for `b ∉ ℤ`: on a nonempty open
set `U`, if `c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)` and
`d₁ 𝐌(a, b, z) + d₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)` agree on `U`, then `c₁ = d₁` and
`c₂ = d₂`. -/
theorem _root_.IsOpen.eq_and_eq_of_kummer_pair_combination_eq {a b : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hb : ∀ n : ℤ, b ≠ n) (hne : U.Nonempty) {c₁ c₂ d₁ d₂ : ℂ}
    (h : ∀ z ∈ U, c₁ * regularizedHGFun {a} {b} z +
        c₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) =
      d₁ * regularizedHGFun {a} {b} z +
        d₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z)) :
    c₁ = d₁ ∧ c₂ = d₂ := by
  obtain ⟨z₀, hz₀s, hz₀⟩ := dense_slitPlane.exists_mem_open hU hne
  set u := regularizedHGFun {a} {b}
  set v := fun w : ℂ => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w
  have hW : u z₀ * deriv v z₀ - deriv u z₀ * v z₀ ≠ 0 :=
    (wronskian_regularizedHGFun_singleton_cpow_mul_ne_zero_iff a hz₀s).2 hb
  -- `(c₁ - d₁) u + (c₂ - d₂) v` vanishes near `z₀`, and so does its derivative
  have hzero : (fun z => (c₁ - d₁) * u z + (c₂ - d₂) * v z) =ᶠ[𝓝 z₀] fun _ => 0 :=
    eventually_of_mem (hU.mem_nhds hz₀) fun z hz => by
      linear_combination h z hz
  have hD : HasDerivAt (fun z => (c₁ - d₁) * u z + (c₂ - d₂) * v z)
      ((c₁ - d₁) * deriv u z₀ + (c₂ - d₂) * deriv v z₀) z₀ :=
    ((differentiable_regularizedHGFun_of_card_le (by simp) z₀).hasDerivAt.const_mul _).add
      (((differentiableOn_cpow_mul_regularizedHGFun_singleton a b).differentiableAt
        (isOpen_slitPlane.mem_nhds hz₀s)).hasDerivAt.const_mul _)
  have hd : (c₁ - d₁) * deriv u z₀ + (c₂ - d₂) * deriv v z₀ = 0 := by
    rw [← hD.deriv, hzero.deriv_eq, deriv_const]
  have h0 : (c₁ - d₁) * u z₀ + (c₂ - d₂) * v z₀ = 0 := hzero.eq_of_nhds
  -- the Wronskian system `[u v; u' v'] (c - d) = 0` forces `c = d`
  have e₁ : (c₁ - d₁) * (u z₀ * deriv v z₀ - deriv u z₀ * v z₀) = 0 := by
    linear_combination deriv v z₀ * h0 - v z₀ * hd
  have e₂ : (c₂ - d₂) * (u z₀ * deriv v z₀ - deriv u z₀ * v z₀) = 0 := by
    linear_combination u z₀ * hd - deriv u z₀ * h0
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_right hW),
    sub_eq_zero.1 ((mul_eq_zero.1 e₂).resolve_right hW)⟩

/-- Where `log` is continuous within `S` at `z₀`, it maps `S ∖ {z₀}` near `z₀` to points near
`log z₀` other than `log z₀`, since `exp ∘ log` is the identity on nonzero numbers. -/
private theorem tendsto_log_nhdsWithin_inter_compl {z₀ : ℂ} {S : Set ℂ}
    (hS : ContinuousWithinAt log S z₀) : Tendsto log (𝓝[S ∩ {z₀}ᶜ] z₀) (𝓝[≠] (log z₀)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(hS.mono inter_subset_left).tendsto, ?_⟩
  -- near `z₀` and off it, `z` avoids every given point, in particular `0` and `exp (log z₀)`
  have hne (w : ℂ) : ∀ᶠ z in 𝓝[S ∩ {z₀}ᶜ] z₀, z ≠ w := by
    rcases eq_or_ne w z₀ with rfl | hw
    · exact eventually_nhdsWithin_of_forall fun z hz => mem_compl_singleton_iff.1 hz.2
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hw.symm)
  filter_upwards [hne 0, hne (exp (log z₀))] with z hz0 hz
  exact mem_compl_singleton_iff.2 fun hlog => hz (by rw [← hlog, exp_log hz0])

/-- **The coefficients in the regularized pair are unique** for `b ∉ ℤ`, from an accumulation
point: if `c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)` and
`d₁ 𝐌(a, b, z) + d₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)` agree on a set `U` that accumulates at a
point `z₀ ≠ 0`, then `c₁ = d₁` and `c₂ = d₂`. The point `z₀` may lie on the negative real axis,
where `z^{1−b}` is discontinuous: the proof lifts both combinations along `z = exp ζ` to entire
functions of `ζ`, which agree on the principal logarithms of the points of `U`. -/
theorem _root_.AccPt.eq_and_eq_of_kummer_pair_combination_eq {a b z₀ : ℂ} {U : Set ℂ}
    (hacc : AccPt z₀ (𝓟 U)) (hz₀ : z₀ ≠ 0) (hb : ∀ n : ℤ, b ≠ n) {c₁ c₂ d₁ d₂ : ℂ}
    (h : ∀ z ∈ U, c₁ * regularizedHGFun {a} {b} z +
        c₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) =
      d₁ * regularizedHGFun {a} {b} z +
        d₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z)) :
    c₁ = d₁ ∧ c₂ = d₂ := by
  -- the combinations lifted along `z = exp ζ`, with `z^{1−b}` replaced by `exp (ζ (1 − b))`
  set Λ : ℂ → ℂ → ℂ → ℂ := fun e₁ e₂ ζ => e₁ * regularizedHGFun {a} {b} (exp ζ) +
    e₂ * (exp (ζ * (1 - b)) * regularizedHGFun {a - b + 1} {2 - b} (exp ζ)) with hΛ
  have hlift (e₁ e₂ : ℂ) {z : ℂ} (hz : z ≠ 0) : Λ e₁ e₂ (log z) =
      e₁ * regularizedHGFun {a} {b} z +
        e₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) := by
    simp only [hΛ]
    rw [exp_log hz, cpow_def_of_ne_zero hz]
  have han (e₁ e₂ : ℂ) : AnalyticOnNhd ℂ (Λ e₁ e₂) univ := fun ζ _ =>
    Differentiable.analyticAt (f := Λ e₁ e₂)
      ((((differentiable_regularizedHGFun_of_card_le (by simp)).comp differentiable_exp).const_mul
        e₁).add (((differentiable_exp.comp (differentiable_id.mul_const _)).mul
          ((differentiable_regularizedHGFun_of_card_le (by simp)).comp
            differentiable_exp)).const_mul e₂)) ζ
  -- if `log` maps the points of `U` near `z₀` to a set accumulating at some `ζ₀`, the lifts agree
  -- by the identity theorem, hence so do the combinations on the slit plane
  have key {S : Set ℂ} {ζ₀ : ℂ} (hS : Tendsto log (𝓝[S] z₀) (𝓝[≠] ζ₀))
      (hU : ∃ᶠ z in 𝓝[S] z₀, z ∈ U) : c₁ = d₁ ∧ c₂ = d₂ := by
    have hΛeq : Λ c₁ c₂ = Λ d₁ d₂ := (han c₁ c₂).eq_of_frequently_eq (han d₁ d₂) <|
      hS.frequently <| (hU.and_eventually (eventually_nhdsWithin_of_eventually_nhds
        (eventually_ne_nhds hz₀))).mono fun z hz => by
          rw [hlift _ _ hz.2, hlift _ _ hz.2]
          exact h z hz.1
    exact isOpen_slitPlane.eq_and_eq_of_kummer_pair_combination_eq hb ⟨1, one_mem_slitPlane⟩
      fun z hz => by
        rw [← hlift _ _ (slitPlane_ne_zero hz), ← hlift _ _ (slitPlane_ne_zero hz), hΛeq]
  by_cases hs : z₀ ∈ slitPlane
  · refine key (tendsto_log_nhdsWithin_inter_compl (S := univ)
      (continuousAt_clog hs).continuousWithinAt) ?_
    rw [Set.univ_inter]
    exact accPt_iff_frequently_nhdsNE.1 hacc
  -- on the negative real axis, `U` accumulates at `z₀` from above or from below
  have him : z₀.im = 0 := im_eq_zero_of_notMem_slitPlane hs
  have hre : z₀.re < 0 := lt_of_le_of_ne (not_lt.1 fun h => hs (mem_slitPlane_iff.2 (Or.inl h)))
    fun h => hz₀ (Complex.ext (by simpa using h) (by simpa using him))
  have hsplit : {z₀}ᶜ ⊆ ({z : ℂ | 0 ≤ z.im} ∩ {z₀}ᶜ) ∪ {z : ℂ | z.im < 0} := fun z hz =>
    (le_or_gt 0 z.im).imp (fun h => ⟨h, hz⟩) id
  have hfreq := (accPt_iff_frequently_nhdsNE.1 hacc).filter_mono (nhdsWithin_mono _ hsplit)
  rw [nhdsWithin_union, frequently_sup] at hfreq
  rcases hfreq with hU | hU
  · exact key (tendsto_log_nhdsWithin_inter_compl
      (continuousWithinAt_log_of_re_neg_of_im_zero hre him)) hU
  -- from below, `log z → log ‖z₀‖ - π i`, which `log` never reaches since `arg z > -π`
  refine key (tendsto_nhdsWithin_iff.2 ⟨tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him,
    .of_forall fun z => mem_compl_singleton_iff.2 fun hz => ?_⟩) hU
  have h := neg_pi_lt_log_im z
  rw [hz] at h
  simp at h

end Complex
