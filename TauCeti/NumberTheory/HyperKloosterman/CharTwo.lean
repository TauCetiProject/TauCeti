/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.NumberTheory.HyperKloosterman.OrthogonalSum
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.CharP.Two
import TauCeti.NumberTheory.AddCharacter.Binary
import TauCeti.NumberTheory.AddCharacter.LiftTrace
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Carlitz's identity and the characteristic-two orthogonal identity

Let `F` be a finite field of characteristic two with `q` elements, `ψ₀` a nontrivial additive
character of `ZMod 2` with values in a domain `K`, and `ψ = ψ₀ ∘ Tr` the trace character of `F`,
where `Tr` is the trace to `ZMod 2`. For a unit `a` of `F`, Carlitz's identity relates the
classical Kloosterman sum `Kl₂(ψ, a) = ∑_{x ∈ Fˣ} ψ (x + a x⁻¹)` to the hyper-Kloosterman sum of
rank three,

  `Kl₂(ψ, a)² - q = Kl₃(ψ, a)`.

Together with the convolution identity for the even orthogonal sums
(`TauCeti.orthogonalSum_sub_card_eq_hyperKloosterman_of_one`) it gives, for every `n ≥ 1`,

  `U_n(ψ, a) - q = Kl_{2n+1}(ψ, a)`,

where

  `U_n(ψ, a) = ∑_{x₁, …, x_{2n} ∈ Fˣ} ψ (x₁ + ⋯ + x_{2n} + a (x₁ + x₂) / (x₁ ⋯ x_{2n}))`.

This is the trace identity of the isomorphism, found by Xu and Zhu, between the Bessel
F-isocrystal of rank `2n + 1` and the standard representation of the odd orthogonal Bessel
F-isocrystal in characteristic two.

The proof of Carlitz's identity is elementary. Write `Kl₂(ψ, a)²` as the sum over pairs of units
of `ψ (x + y + a (x + y) / (x y))` and extend it to all pairs `(x, y)` of elements of `F`, with
`0⁻¹ = 0`; the pairs with a zero entry contribute `-1`, so the extended sum is `Kl₂(ψ, a)² - 1`.
Substituting `y = x + s` and then `x = s z` for `s ≠ 0` turns the summand into
`ψ (s + a / (s (z² + z)))`, since `x (x + s) = s² (z² + z)` in characteristic two; the terms with
`s = 0` are all `ψ 0 = 1` and add up to `q`. The fiber of
`z ↦ z² + z` over `w` has `1 + ψ w` elements (`TauCeti.FiniteField.sum_comp_sq_add_self`), so the
sum over `z` becomes a sum over `w` weighted by `1 + ψ w`; the weight `1` contributes nothing, and
the weight `ψ w` gives the sum `∑_{s, w} ψ (w + s + a / (s w))` over `s ∈ Fˣ` and `w ∈ F`. Its
terms with `w = 0` add up to `∑_{s ∈ Fˣ} ψ s = -1` and the others to `Kl₃(ψ, a)`, so it is
`Kl₃(ψ, a) - 1`. The two boundary contributions `-1` cancel, leaving
`Kl₂(ψ, a)² - 1 = q + Kl₃(ψ, a) - 1`.

## Main statements

* `TauCeti.sq_hyperKloosterman_two_sub_card_eq_hyperKloosterman_three`: Carlitz's identity
  `Kl₂(ψ, a)² - q = Kl₃(ψ, a)` for the trace character.
* `TauCeti.orthogonalSum_sub_card_eq_hyperKloosterman`: `U_n(ψ, a) - q = Kl_{2n+1}(ψ, a)` for
  `n ≥ 1` and the trace character.

## References

* L. Carlitz, *A note on exponential sums*, Pacific J. Math. 30 (1969), 35–37, identity (4).
* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, §1.2.9 and Corollary 5.3.11.
-/

public section

open Finset

namespace TauCeti

section Field

variable {F : Type*} [Field F] [Fintype F] {K : Type*} [CommRing K]
  {ψ : AddChar F K}

/-- The square of the classical Kloosterman sum, extended to all pairs of elements of `F` with
`0⁻¹ = 0`: the pairs with a zero entry contribute `-1`. -/
private theorem sum_sum_add_mul_add_mul_inv [IsDomain K] (hψ : ψ ≠ 1) (a : Fˣ) :
    ∑ x : F, ∑ y : F, ψ (x + y + a * (x + y) * (x * y)⁻¹) =
      hyperKloosterman F 2 ψ a ^ 2 - 1 := by
  classical
  have hu : ∑ x : Fˣ, ψ x = -1 := by simpa using AddChar.sum_units_mul_eq_neg_one ψ hψ 1
  simp only [Fintype.sum_eq_add_sum_units, zero_add, add_zero, zero_mul, mul_zero, inv_zero,
    AddChar.map_zero_eq_one, sum_add_distrib, hu, sq_hyperKloosterman_two, Units.val_mul,
    Units.val_inv_eq_inv_val]
  ring

/-- The sum `∑_{s ∈ Fˣ} ∑_{w ∈ F} ψ (w + s + a / (s w))` is `Kl₃(ψ, a) - 1`: the terms with
`w = 0` add up to `∑_{s ∈ Fˣ} ψ s = -1`. -/
private theorem sum_units_sum_add_add_mul_inv [DecidableEq F] [IsDomain K] (hψ : ψ ≠ 1) (a : Fˣ) :
    ∑ s : Fˣ, ∑ w : F, ψ (w + s + a * (s * w)⁻¹) = hyperKloosterman F 3 ψ a - 1 := by
  have hu : ∑ x : Fˣ, ψ x = -1 := by simpa using AddChar.sum_units_mul_eq_neg_one ψ hψ 1
  simp only [Fintype.sum_eq_add_sum_units, zero_add, mul_zero, inv_zero, add_zero,
    sum_add_distrib, hu]
  rw [← sum_add_mul_prod_inv_eq_hyperKloosterman 2, ← (finTwoArrowEquiv Fˣ).symm.sum_comp,
    Fintype.sum_prod_type]
  -- a pair `(s, w)` of units is the tuple `![s, w]`
  rw [neg_add_eq_sub]
  congr 1
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun w _ ↦ congrArg ψ ?_
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
  ring

variable [CharP F 2]

/-- In characteristic two, the substitutions `y = x + s` and `x = s z` (for `s ≠ 0`) write the
extended sum as `q + ∑_{s ∈ Fˣ} ∑_{z ∈ F} ψ (s + a / (s (z² + z)))`; the terms with `s = 0` are
all `ψ 0 = 1`. -/
private theorem sum_sum_add_mul_add_mul_inv_eq_card_add [DecidableEq F] (a : Fˣ) :
    ∑ x : F, ∑ y : F, ψ (x + y + a * (x + y) * (x * y)⁻¹) =
      Fintype.card F + ∑ s : Fˣ, ∑ z : F, ψ (s + a * (s * (z ^ 2 + z))⁻¹) := by
  -- substitute `y = x + s`, so that `x + y = s`
  have h₁ (x : F) : ∑ y : F, ψ (x + y + a * (x + y) * (x * y)⁻¹) =
      ∑ s : F, ψ (s + a * s * (x * (x + s))⁻¹) :=
    (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun s ↦ by
      simp only [Equiv.coe_addLeft, CharTwo.add_cancel_left]).symm
  -- for `s ≠ 0`, substitute `x = s z`, so that `x (x + s) = s² (z² + z)`
  have h₂ (s : Fˣ) : ∑ x : F, ψ (s + a * s * (x * (x + s))⁻¹) =
      ∑ z : F, ψ (s + a * (s * (z ^ 2 + z))⁻¹) := by
    refine (Fintype.sum_equiv (Units.mulLeft s) (fun z ↦ ψ (s + a * (s * (z ^ 2 + z))⁻¹))
      (fun x ↦ ψ (s + a * s * (x * (x + s))⁻¹)) fun z ↦ congrArg ψ ?_).symm
    rw [Units.mulLeft_apply, show (s : F) * z * (s * z + s) = s * (s * (z ^ 2 + z)) by ring]
    simp only [mul_inv]
    linear_combination (-(a * (s : F)⁻¹ * (z ^ 2 + z)⁻¹)) * mul_inv_cancel₀ s.ne_zero
  simp_rw [h₁]
  rw [sum_comm, Fintype.sum_eq_add_sum_units]
  simp only [h₂, zero_add, mul_zero, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
    nsmul_one]

end Field

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] {K : Type*} [CommRing K]
  [IsDomain K] {ψ₀ : AddChar (ZMod 2) K}

/-- **Carlitz's identity.** Over a finite field `F` of characteristic two with `q` elements, for
the trace character `ψ = ψ₀ ∘ Tr` of a nontrivial character `ψ₀` of `ZMod 2` with values in a
domain, and for every unit `a`, `Kl₂(ψ, a)² - q = Kl₃(ψ, a)`. -/
theorem sq_hyperKloosterman_two_sub_card_eq_hyperKloosterman_three (hψ₀ : ψ₀ ≠ 1) (a : Fˣ) :
    hyperKloosterman F 2 (ψ₀.compAddMonoidHom (Algebra.trace (ZMod 2) F).toAddMonoidHom) a ^ 2 -
        Nat.card F =
      hyperKloosterman F 3 (ψ₀.compAddMonoidHom (Algebra.trace (ZMod 2) F).toAddMonoidHom) a := by
  classical
  have := Fintype.ofFinite F
  have := charP_two_of_algebra_zmod_two F
  set ψ := ψ₀.compAddMonoidHom (Algebra.trace (ZMod 2) F).toAddMonoidHom with hψ_def
  have hψ : ψ ≠ 1 := by
    have hlift : ψ = ψ₀.liftTrace F := AddChar.ext _ _ fun x ↦ by simp [hψ_def]
    exact hlift ▸ AddChar.liftTrace_eq_one_iff.not.mpr hψ₀
  have hψ_apply (w : F) : ψ w = ψ₀ (Algebra.trace (ZMod 2) F w) := by simp [hψ_def]
  -- the sum over the fiber of `z ↦ z² + z` over `w` is weighted by `1 + ψ w`; the weight `1`
  -- gives `ψ s ∑_w ψ (a / (s w)) = 0`
  have h₃ (s : Fˣ) : ∑ z : F, ψ (s + a * (s * (z ^ 2 + z))⁻¹) =
      ∑ w : F, ψ (w + s + a * (s * w)⁻¹) := by
    rw [FiniteField.sum_comp_sq_add_self hψ₀ fun w : F ↦ ψ (s + a * (s * w)⁻¹)]
    have h₀ : ∑ w : F, ψ (a * (s * w)⁻¹) = 0 := by
      rw [← AddChar.sum_eq_zero_of_ne_one hψ]
      refine Fintype.sum_equiv ((Equiv.inv F).trans (Units.mulLeft (a * s⁻¹))) _ _ fun w ↦ ?_
      simp only [Equiv.trans_apply, Equiv.inv_apply, Units.mulLeft_apply, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_inv]
      ring_nf
    simp only [add_mul, one_mul, sum_add_distrib, AddChar.map_add_eq_mul (ψ := ψ) (s : F),
      ← mul_sum, h₀, mul_zero, zero_add]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [add_assoc, AddChar.map_add_eq_mul ψ w, hψ_apply w, AddChar.map_add_eq_mul ψ (s : F)]
  have h := sum_sum_add_mul_add_mul_inv_eq_card_add (ψ := ψ) a
  rw [sum_sum_add_mul_add_mul_inv hψ, sum_congr rfl fun s _ ↦ h₃ s,
    sum_units_sum_add_add_mul_inv hψ, ← Nat.card_eq_fintype_card] at h
  linear_combination h

/-- **The characteristic-two orthogonal identity.** Over a finite field `F` of characteristic two
with `q` elements, for the trace character `ψ = ψ₀ ∘ Tr` of a nontrivial character `ψ₀` of
`ZMod 2` with values in a domain, every `n ≥ 1` and every unit `a`,
`U_n(ψ, a) - q = Kl_{2n+1}(ψ, a)`. At `n = 1` this is Carlitz's identity. -/
theorem orthogonalSum_sub_card_eq_hyperKloosterman (hψ₀ : ψ₀ ≠ 1) {n : ℕ} (hn : 1 ≤ n)
    (a : Fˣ) :
    orthogonalSum F n (ψ₀.compAddMonoidHom (Algebra.trace (ZMod 2) F).toAddMonoidHom) a -
        Nat.card F =
      hyperKloosterman F (2 * n + 1)
        (ψ₀.compAddMonoidHom (Algebra.trace (ZMod 2) F).toAddMonoidHom) a :=
  orthogonalSum_sub_card_eq_hyperKloosterman_of_one (fun u ↦ by
    rw [orthogonalSum_one]
    exact sq_hyperKloosterman_two_sub_card_eq_hyperKloosterman_three hψ₀ u) hn a

end TauCeti
