/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Cartan
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.Algebra.QuadraticAlgebra.Split

/-!
# Orders and normalizers of Cartan subgroups over small rings

Over `𝔽₅`, the split algebra `ω² = ω`, the ramified algebra `ω² = 0` and the field `ω² = 2` give
Cartan subgroups of orders `16`, `20` and `24`, strictly increasing: `(p - 1)² < p(p - 1) < p² - 1`.
Over `𝔽₂` the same three algebras (with `ω² = 1 + ω` for the field) give orders `1`, `2` and `3`.
In characteristic two the involution `!![1, b; 0, -1]` is still not the identity when `b = 1`:
the extended split Cartan subgroup over `𝔽₂` has order `2` although the Cartan subgroup is
trivial, and the extended Cartan subgroup of the field `𝔽₄` over `𝔽₂` is all of `GL₂(𝔽₂)`.

The normalizer of the split Cartan subgroup is the extended Cartan subgroup over `ℤ₂`, a local
domain, although over its residue field `𝔽₂` the split Cartan subgroup is trivial and normalized by
everything. Over `ℤ/4`, which is not a domain, the involution `!![3, 2; 2, 3]` centralizes the split
Cartan subgroup without lying in the extended one.
-/

public noncomputable section

open QuadraticAlgebra

namespace TauCeti.QuadraticAlgebraCartanExamples

/-- The order of a Cartan subgroup over a prime field counts the pairs of nonzero norm. -/
private theorem natCard_cartan_eq_card {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Nat.card (cartan a b) =
      Nat.card {q : ZMod p × ZMod p // q.1 ^ 2 + b * q.1 * q.2 - a * q.2 ^ 2 ≠ 0} := by
  rw [natCard_cartan, ← card_periodMatrixGroup, card_periodMatrixGroup_eq_card_norm_units]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isUnit_iff_ne_zero)

local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

example : Nat.card (cartan (0 : ZMod 5) 1) = 16 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (0 : ZMod 5) 0) = 20 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (2 : ZMod 5) 0) = 24 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (0 : ZMod 2) 1) = 1 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (0 : ZMod 2) 0) = 2 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (1 : ZMod 2) 1) = 3 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

/-- The extended split Cartan subgroup over `𝔽₂` has order `2`, although the Cartan subgroup is
trivial. -/
example : Nat.card (extendedCartan (0 : ZMod 2) 1) = 2 := by
  have h : ¬((2 : ZMod 2) = 0 ∧ (1 : ZMod 2) = 0) := by decide
  rw [natCard_extendedCartan h, ← natCard_cartan, natCard_cartan_eq_card, Nat.card_eq_fintype_card]
  decide

/-- The extended non-split Cartan subgroup over `𝔽₂` is all of `GL₂(𝔽₂)`. -/
example : extendedCartan (1 : ZMod 2) 1 = ⊤ := by
  have h : ¬((2 : ZMod 2) = 0 ∧ (1 : ZMod 2) = 0) := by decide
  have hGL : Nat.card (GL (Fin 2) (ZMod 2)) = 6 :=
    (Matrix.card_GL_field (𝔽 := ZMod 2) 2).trans (by simp [Fin.prod_univ_two])
  apply Subgroup.eq_top_of_card_eq
  rw [natCard_extendedCartan h, ← natCard_cartan, natCard_cartan_eq_card, Nat.card_eq_fintype_card,
    hGL]
  decide

/-- Over `ℤ₂` the normalizer of the split Cartan subgroup is the extended Cartan subgroup. -/
example :
    Subgroup.normalizer (cartan (0 : ℤ_[2]) 1 : Set (GL (Fin 2) ℤ_[2])) = extendedCartan 0 1 :=
  normalizer_cartan_eq_extendedCartan_of_isLocalRing (IsDiscreteValuationRing.not_isField _)
    (by norm_num [discr_def])

/-- Over `𝔽₂` the split Cartan subgroup is trivial, so its normalizer is all of `GL₂(𝔽₂)`. -/
example : Subgroup.normalizer (cartan (0 : ZMod 2) 1 : Set (GL (Fin 2) (ZMod 2))) = ⊤ := by
  have h : cartan (0 : ZMod 2) 1 = ⊥ := by
    refine Subgroup.eq_bot_of_card_eq _ ?_
    rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]
    decide
  rw [h, Subgroup.normalizer_eq_top_iff]
  exact Subgroup.normal_bot

/-- The involution `!![3, 2; 2, 3]` of `GL₂(ℤ/4)`. -/
private def involutionZModFour : GL (Fin 2) (ZMod 4) :=
  ⟨!![3, 2; 2, 3], !![3, 2; 2, 3], by decide, by decide⟩

/-- Over `ℤ/4`, which is not a domain, the normalizer of the split Cartan subgroup is not the
extended Cartan subgroup: `!![3, 2; 2, 3]` centralizes the split Cartan subgroup, whose elements
`!![x, 0; y, x + y]` have `y` even, but lies outside the extended Cartan subgroup. -/
example :
    Subgroup.normalizer (cartan (0 : ZMod 4) 1 : Set (GL (Fin 2) (ZMod 4))) ≠
      extendedCartan 0 1 := by
  set g := involutionZModFour
  have hgv : (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) = !![3, 2; 2, 3] := rfl
  have hcg (c : GL (Fin 2) (ZMod 4)) (hc : c ∈ cartan 0 1) :
      Commute (c : Matrix (Fin 2) (Fin 2) (ZMod 4)) g := by
    obtain ⟨h01, h11⟩ := mem_cartan_iff.1 hc
    obtain ⟨w, hw⟩ := ((Matrix.isUnit_iff_isUnit_det _).1 c.isUnit).exists_right_inv
    rw [Matrix.det_fin_two, h01, h11] at hw
    -- The lower-left entry of an element of the split Cartan subgroup over `ℤ/4` is even.
    have h2 : 2 * c 1 0 = 0 := by
      have key : ∀ x y w : ZMod 4, (x * (x + 1 * y) - 0 * y * y) * w = 1 → 2 * y = 0 := by decide
      exact key _ _ _ hw
    rw [commute_fin_two_iff_entries, hgv]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    exact ⟨by linear_combination 2 * h01 - h2, by linear_combination 2 * h11 + h2,
      by linear_combination 2 * h11 + h2⟩
  have hgN : g ∈ Subgroup.normalizer (cartan (0 : ZMod 4) 1 : Set (GL (Fin 2) (ZMod 4))) :=
    Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.2 fun c hc ↦
      Units.ext (by rw [Units.val_mul, Units.val_mul]; exact (hcg c hc).eq))
  intro h
  rcases mem_extendedCartan_iff.1 (h ▸ hgN) with h1 | h1
  · rw [mem_cartan_iff, hgv] at h1
    revert h1
    decide
  · rw [mem_cartan_iff, Units.val_mul, hgv, coe_starGL] at h1
    revert h1
    decide

/-! Over `ℤ/pʳ` the order is read off from the reduction modulo `p`. Modulo `25`, the algebra
`ω² = 2`, whose reduction modulo `5` is the field `𝔽₂₅`, the split algebra `ω² = ω` and the
ramified algebra `ω² = 0` give Cartan subgroups of orders `25 · 24 = 600`, `φ(25)² = 400` and
`φ(25) · 25 = 500`; over `ℤ/8` the algebra `ω² = 1 + ω`, unramified at `2`, gives `2⁴ · 3 = 48`.
The extended non-split Cartan subgroup of `GL₂(𝔽₁₃)` has order `2 · (13² - 1) = 336`, and so
index `26208 / 336 = 78`. -/

example : Nat.card (cartan (2 : ZMod (5 ^ 2)) 0) = 600 :=
  natCard_cartan_zmod_prime_pow_of_no_root two_ne_zero (by simp only [map_ofNat, map_zero]; decide)

example : Nat.card (extendedCartan (2 : ZMod (5 ^ 2)) 0) = 1200 :=
  natCard_extendedCartan_zmod_prime_pow_of_no_root two_ne_zero
    (by simp only [map_ofNat, map_zero]; decide)

example : Nat.card (cartan (0 : ZMod (5 ^ 2)) 1) = 400 := by
  rw [natCard_cartan_zmod_pow_of_algEquiv_prod two_ne_zero
    (by rw [map_zero, map_one]; exact algEquivProdOfIdempotent)]
  decide

example : Nat.card (cartan (0 : ZMod (5 ^ 2)) 0) = 500 := by
  rw [natCard_cartan_zmod_pow_of_double_root two_ne_zero 0 (by simp) (by simp)]
  decide

local instance instPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

example : Nat.card (cartan (1 : ZMod (2 ^ 3)) 1) = 48 :=
  natCard_cartan_zmod_prime_pow_of_no_root three_ne_zero (by simp only [map_one]; decide)

local instance instPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

example : Nat.card (extendedCartan (2 : ZMod (13 ^ 1)) 0) = 336 :=
  natCard_extendedCartan_zmod_prime_pow_of_no_root one_ne_zero
    (by simp only [map_ofNat, map_zero]; decide)

end TauCeti.QuadraticAlgebraCartanExamples
