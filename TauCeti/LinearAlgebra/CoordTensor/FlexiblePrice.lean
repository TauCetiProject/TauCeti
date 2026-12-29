/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.IntegralRestriction
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Order.AbsoluteValue.Basic

/-!
# Flexible prices of tensors over a valued field

Let `K` be a field, `v` a nonarchimedean absolute value on `K` with valuation ring
`O_v = {x : v x ≤ 1}`, and `X` a set of sites. A tensor with its legs placed at the sites of a
finite set `S ⊆ X`, grouped at their sites, is a coordinate tensor `T : CoordTensor K S`. A
*flexible price* for `v` on `X`, `TauCeti.IsFlexiblePrice v F`, assigns to every such tensor a
value `F S T` in `ℝ ∪ {-∞}` (`WithBot ℝ`) such that

* `F S T = -∞` exactly when `T` is a zero tensor, that is `T.coeff = 0`;
* `F S (T * U) = F S T + F S U` for the Kronecker product;
* `F S ⟨T.dim, c • T.coeff⟩ = log₂ v(c) + F S T` for `c ≠ 0`: multiplying every coordinate of `T`
  by `c` adds `log₂ v(c)`;
* `F S U ≤ F S T` whenever `U` is an integral restriction of `T` (restriction by matrices over
  `O_v`, `TauCeti.CoordTensor.IsIntegralRestriction`);
* `F` is unchanged by padding with sites of dimension `1` (`TauCeti.CoordTensor.pad`).

The entry size `e_v(T) = log₂ max_x v(T_x)` (`TauCeti.CoordTensor.entrySize`) is a flexible price.
Every flexible price lies above it, and agrees with it on simple tensors and on tensors with all
legs at one site. For the trivial absolute value, a flexible price is monotone under all
restrictions, invariant under nonzero scaling, nonnegative on nonzero tensors and zero on nonzero
tensors with all legs at one site. Adding it to a flexible price for `v` gives another flexible
price for `v`.

Flexible prices are the common frame of the local prices of tensors over a valued field, which
add a direct-sum law on block families; over a number field they are compared across the places
through the product formula.

## Main definitions

* `TauCeti.IsFlexiblePrice`: flexible prices for an absolute value on a set of sites.

## Main results

* `TauCeti.isFlexiblePrice_entrySize`: the entry size is a flexible price.
* `TauCeti.IsFlexiblePrice.apply_one`, `TauCeti.IsFlexiblePrice.apply_smul_one`: the value of a
  scalar `c` is `log₂ v(c)`.
* `TauCeti.IsFlexiblePrice.entrySize_le`: the entry bound `e_v(T) ≤ F(T)`.
* `TauCeti.IsFlexiblePrice.apply_of_coeff_eq_prod`: a simple tensor `⊗_s u_s` has the value
  `Σ_s log₂ max_i v(u_s(i))`.
* `TauCeti.IsFlexiblePrice.apply_of_coeff_eq_ite`: a tensor with one nonzero coordinate `c` has the
  value `log₂ v(c)`.
* `TauCeti.IsFlexiblePrice.apply_eq_entrySize_of_subsingleton`: a tensor with all legs at one
  site has the value `e_v(T)`.
* `TauCeti.IsFlexiblePrice.mono_of_trivial`, `TauCeti.IsFlexiblePrice.map_smul_of_trivial`,
  `TauCeti.IsFlexiblePrice.nonneg_of_trivial`,
  `TauCeti.IsFlexiblePrice.coeff_eq_zero_of_trivial_of_add_le_nsmul`,
  `TauCeti.IsFlexiblePrice.apply_eq_zero_of_trivial_of_subsingleton`:
  the case of the trivial absolute value.
* `TauCeti.IsFlexiblePrice.add_of_trivial`: a flexible price for the trivial absolute value plus a
  flexible price for `v` is a flexible price for `v`.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The laws of a
  flexible price are among the rules of Theorem A.1 (1)–(2), p. 6; the values on scalars, on simple
  tensors and at one site are in Theorem A.1 (2) and the paragraph after it, p. 7. That paper uses
  natural logarithms.
-/

public section

namespace TauCeti

open CoordTensor

variable {K X : Type*} [Field K] [DecidableEq X]

/-- A flexible price for a nonarchimedean absolute value `v` on the set `X` of sites: a value in
`ℝ ∪ {-∞}` for every tensor on every finite set of sites, `-∞` exactly at zero tensors, additive
under `⊗`, moving by `log₂ v(c)` under scaling by `c ≠ 0`, not increased by integral restrictions
(restrictions by matrices over `O_v`), and unchanged by padding. -/
structure IsFlexiblePrice (v : AbsoluteValue K ℝ)
    (F : (S : Finset X) → CoordTensor K S → WithBot ℝ) : Prop where
  /-- The absolute value is nonarchimedean. -/
  nonarchimedean : IsNonarchimedean v
  /-- The value `-∞` is taken exactly at zero tensors. -/
  eq_bot_iff : ∀ (S : Finset X) (T : CoordTensor K S), F S T = ⊥ ↔ T.coeff = 0
  /-- Additivity under the Kronecker product. -/
  map_mul : ∀ (S : Finset X) (T U : CoordTensor K S), F S (T * U) = F S T + F S U
  /-- Scaling by `c ≠ 0` adds `log₂ v(c)`. -/
  map_smul : ∀ (S : Finset X) (T : CoordTensor K S) (c : K), c ≠ 0 →
    F S ⟨T.dim, c • T.coeff⟩ = ((Real.logb 2 (v c) : ℝ) : WithBot ℝ) + F S T
  /-- Monotonicity under integral restrictions. -/
  mono : ∀ (S : Finset X) (U T : CoordTensor K S), U.IsIntegralRestriction v T → F S U ≤ F S T
  /-- Invariance under padding. -/
  map_pad : ∀ {S S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S), F S' (pad h T) = F S T

variable {v : AbsoluteValue K ℝ}

/-- The entry size `e_v(T) = log₂ max_x v(T_x)` is a flexible price for every nonarchimedean
absolute value `v`. -/
theorem isFlexiblePrice_entrySize (hv : IsNonarchimedean v) :
    IsFlexiblePrice (X := X) v fun _ T => T.entrySize v where
  nonarchimedean := hv
  eq_bot_iff _ _ := entrySize_eq_bot_iff
  map_mul _ T U := entrySize_mul T U
  map_smul _ T _ hc := entrySize_smul T hc
  mono _ _ _ h := h.entrySize_le hv
  map_pad h T := entrySize_pad h T

namespace IsFlexiblePrice

variable {F : (S : Finset X) → CoordTensor K S → WithBot ℝ} (hF : IsFlexiblePrice v F)
include hF

/-- A flexible price vanishes at the unit tensor. -/
theorem apply_one (S : Finset X) : F S 1 = 0 := by
  have hne : F S 1 ≠ ⊥ := (hF.eq_bot_iff S 1).not.2 coeff_one_ne_zero
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne
  have := hF.map_mul S 1 1
  rw [mul_one, ← hr, ← WithBot.coe_add, WithBot.coe_inj] at this
  rw [← hr, WithBot.coe_eq_zero]
  linarith

/-- The scalar tensor `c ≠ 0` (dimension `1` at every site) has the value `log₂ v(c)`. -/
theorem apply_smul_one (S : Finset X) {c : K} (hc : c ≠ 0) :
    F S ⟨(1 : CoordTensor K S).dim, c • (1 : CoordTensor K S).coeff⟩ =
      ((Real.logb 2 (v c) : ℝ) : WithBot ℝ) := by
  rw [hF.map_smul S 1 c hc, hF.apply_one, add_zero]

/-- The entry bound: a flexible price lies above the entry size `e_v(T) = log₂ max_x v(T_x)`. -/
theorem entrySize_le (S : Finset X) (T : CoordTensor K S) : T.entrySize v ≤ F S T :=
  entrySize_le_iff.mpr fun x hx =>
    hF.apply_smul_one S hx ▸ hF.mono S _ T (isIntegralRestriction_coeff_smul_one v T x)

/-- If `T_x = c · ∏_s u_s(x_s)` with every `v(u_s(i)) ≤ 1`, and `c ≠ 0` is an entry of `T`, then
`T` has the value `log₂ v(c)`. -/
theorem apply_eq_of_coeff_eq_mul_prod (S : Finset X) (T : CoordTensor K S) {c : K} (hc : c ≠ 0)
    (u : ∀ s, Fin (T.dim s) → K) (hu : ∀ s i, v (u s i) ≤ 1)
    (hT : ∀ x, T.coeff x = c * ∏ s, u s (x s)) {x₀ : ∀ s, Fin (T.dim s)} (hx₀ : T.coeff x₀ = c) :
    F S T = ((Real.logb 2 (v c) : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · exact (hF.apply_smul_one S hc) ▸
      hF.mono S T _ (isIntegralRestriction_of_coeff_eq_mul_prod T c u hu hT)
  · have := hF.mono S _ T (isIntegralRestriction_coeff_smul_one v T x₀)
    rwa [hx₀, hF.apply_smul_one S hc] at this

/-- The tensor `c · ⊗_s e_(x₀ s)`, whose coordinate is `c ≠ 0` at the index tuple `x₀` and `0`
elsewhere, has the value `log₂ v(c)`. -/
theorem apply_of_coeff_eq_ite (S : Finset X) (T : CoordTensor K S) {c : K} (hc : c ≠ 0)
    (x₀ : ∀ s, Fin (T.dim s)) (hT : ∀ x, T.coeff x = if ∀ s, x s = x₀ s then c else 0) :
    F S T = ((Real.logb 2 (v c) : ℝ) : WithBot ℝ) :=
  hF.apply_eq_of_coeff_eq_mul_prod S T hc (fun s i => if i = x₀ s then 1 else 0)
    (fun _ i => by split_ifs <;> simp)
    (fun x => by rw [hT, Fintype.prod_boole, mul_ite, mul_one, mul_zero]) (x₀ := x₀)
    (by simp [hT])

/-- A simple tensor `⊗_s u_s`, with one nonzero factor `u_s` at each site, has the value
`Σ_s log₂ max_i v(u_s(i))`. -/
theorem apply_of_coeff_eq_prod (S : Finset X) (T : CoordTensor K S) (u : ∀ s, Fin (T.dim s) → K)
    (hu : ∀ s, u s ≠ 0) (hT : ∀ x, T.coeff x = ∏ s, u s (x s)) :
    F S T = ((∑ s, Real.logb 2 (⨆ i, v (u s i)) : ℝ) : WithBot ℝ) := by
  choose i hi0 hsup using fun s => v.exists_ne_zero_and_apply_eq_ciSup (hu s)
  have hc : ∏ s, u s (i s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hi0 s
  have hiv (s : S) (j) : v (u s j) ≤ v (u s (i s)) :=
    hsup s ▸ Finite.le_ciSup (fun j => v (u s j)) j
  rw [hF.apply_eq_of_coeff_eq_mul_prod S T hc (fun s j => u s j / u s (i s))
    (fun s j => by rw [map_div₀]; exact div_le_one_of_le₀ (hiv s j) (v.nonneg _))
    (fun x => by rw [hT, Finset.prod_div_distrib, mul_div_cancel₀ _ hc]) (hT i)]
  simp_rw [← hsup, map_prod]
  rw [Real.logb_prod _ _ fun s _ => (v.pos (hi0 s)).ne']

/-- A tensor with all legs at one site, that is a tensor on a set of at most one site, has the
value `e_v(T) = log₂ max_x v(T_x)`. -/
theorem apply_eq_entrySize_of_subsingleton (S : Finset X) [Subsingleton S] (T : CoordTensor K S) :
    F S T = T.entrySize v := by
  by_cases hT : T.coeff = 0
  · rw [entrySize_of_coeff_eq_zero hT, hF.eq_bot_iff]
    exact hT
  obtain ⟨x₀, hx₀, hmax, hes⟩ := exists_entrySize_eq (v := v) hT
  rw [hes]
  refine hF.apply_eq_of_coeff_eq_mul_prod S T hx₀
    (fun s j => T.coeff (fun t => Fin.cast (congrArg T.dim (Subsingleton.elim s t)) j) /
      T.coeff x₀)
    (fun s j => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax _) (v.nonneg _))
    (fun x => ?_) rfl
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀, hs₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg T.coeff (funext fun s => isEmptyElim s)
  · rw [Fintype.prod_subsingleton _ ⟨s₀, hs₀⟩, mul_div_cancel₀ _ hx₀]
    refine congrArg T.coeff (funext fun t => ?_)
    obtain rfl := Subsingleton.elim (⟨s₀, hs₀⟩ : S) t
    exact Fin.cast_eq_self _

section Trivial

variable [DecidableEq K]

omit hF in
/-- For the trivial absolute value, a flexible price is monotone under all restrictions. -/
theorem mono_of_trivial (hF : IsFlexiblePrice AbsoluteValue.trivial F) {S : Finset X}
    {U T : CoordTensor K S} (h : U.restrictLE T) : F S U ≤ F S T :=
  hF.mono S U T (isIntegralRestriction_trivial_iff.mpr h)

omit hF in
/-- For the trivial absolute value, a flexible price is invariant under nonzero scaling. -/
theorem map_smul_of_trivial (hF : IsFlexiblePrice AbsoluteValue.trivial F) {S : Finset X}
    (T : CoordTensor K S) {c : K} (hc : c ≠ 0) : F S ⟨T.dim, c • T.coeff⟩ = F S T := by
  rw [hF.map_smul S T c hc, AbsoluteValue.trivial_apply hc, Real.logb_one, WithBot.coe_zero,
    zero_add]

omit hF in
/-- For the trivial absolute value, a flexible price is nonnegative on nonzero tensors. -/
theorem nonneg_of_trivial (hF : IsFlexiblePrice AbsoluteValue.trivial F) {S : Finset X}
    {T : CoordTensor K S} (hT : T.coeff ≠ 0) : 0 ≤ F S T :=
  (entrySize_trivial hT).symm.le.trans (hF.entrySize_le S T)

omit hF in
/-- For the trivial absolute value and a tensor `T` with `F(T) = 0`, every tensor `U` with
`F(U) + c ≤ k F(T)` for some `c > 0` is zero. -/
theorem coeff_eq_zero_of_trivial_of_add_le_nsmul (hF : IsFlexiblePrice AbsoluteValue.trivial F)
    {S : Finset X} {T U : CoordTensor K S} (hT : F S T = 0) {k : ℕ} {c : ℝ} (hc : 0 < c)
    (h : F S U + (c : WithBot ℝ) ≤ k • F S T) : U.coeff = 0 := by
  by_contra hU
  rw [hT, nsmul_zero] at h
  have h0 : (c : WithBot ℝ) ≤ 0 := (le_add_of_nonneg_left (hF.nonneg_of_trivial hU)).trans h
  exact hc.not_ge (WithBot.coe_le_zero.mp h0)

omit hF in
/-- For the trivial absolute value, a flexible price vanishes on nonzero tensors with all legs at
one site. -/
theorem apply_eq_zero_of_trivial_of_subsingleton (hF : IsFlexiblePrice AbsoluteValue.trivial F)
    {S : Finset X} [Subsingleton S] {T : CoordTensor K S} (hT : T.coeff ≠ 0) : F S T = 0 :=
  (hF.apply_eq_entrySize_of_subsingleton S T).trans (entrySize_trivial hT)

omit hF in
/-- **Adding a flexible price for the trivial absolute value.** If `H` is a flexible price for the
trivial absolute value and `F` a flexible price for `v`, then `H + F` is a flexible price for `v`:
an integral restriction for `v` is a restriction, which does not raise `H`, and `H` is invariant
under nonzero scaling. -/
theorem add_of_trivial {H : (S : Finset X) → CoordTensor K S → WithBot ℝ}
    (hH : IsFlexiblePrice AbsoluteValue.trivial H) (hF : IsFlexiblePrice v F) :
    IsFlexiblePrice v fun S T => H S T + F S T where
  nonarchimedean := hF.nonarchimedean
  eq_bot_iff S T := by rw [WithBot.add_eq_bot, hH.eq_bot_iff, hF.eq_bot_iff, or_self]
  map_mul S T U := by rw [hH.map_mul, hF.map_mul, add_add_add_comm]
  map_smul S T c hc := by rw [hH.map_smul_of_trivial T hc, hF.map_smul S T c hc, add_left_comm]
  mono S U T h := add_le_add (hH.mono_of_trivial h.restrictLE) (hF.mono S U T h)
  map_pad h T := by rw [hH.map_pad, hF.map_pad]

end Trivial

end IsFlexiblePrice

end TauCeti
