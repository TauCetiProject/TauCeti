/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Charpoly.ZModThree
public import TauCeti.NumberTheory.WeilPolynomial.Quartic.Basic

/-!
# The ordinary Weil quartics at `2` modulo `3`

If an abelian surface over `ℚ₂` has good ordinary reduction, the characteristic polynomial of
Frobenius on its `3`-torsion is the reduction modulo `3` of its Frobenius polynomial, one of the
sixteen ordinary Weil quartics `X⁴ + a X³ + b X² + 2 a X + 4` of
`TauCeti.setOf_isOrdinaryWeilQuartic_two`. Since `2 ≡ -1` and `4 ≡ 1` modulo `3`, this reduction
is `X⁴ + a X³ + b X² - a X + 1` (`TauCeti.map_symmetricQuartic_two_zmod_three`), the shape of
the characteristic polynomial of a similitude of multiplier `-1` in `GSp₄(𝔽₃)`
(`TauCeti.GSp.setOf_charpoly_multiplier_eq_neg_one`), as it must be since the multiplier of
Frobenius at `2` is `2 ≡ -1` modulo `3`.

We show that the reductions of the sixteen quartics are exactly the nine characteristic
polynomials of the similitudes of multiplier `-1` in `GSp₄(𝔽₃)`
(`TauCeti.image_map_setOf_isOrdinaryWeilQuartic_two`), and we compute the fibres of the
reduction, grouped up to `X ↦ -X` as in [BCGP25, Table 9.2.5]. Replacing `a` by `-a` replaces
both the quartic and its reduction `f` by their composites with `-X`
(`TauCeti.symmetricQuartic_neg`), and preserves ordinarity
(`TauCeti.isOrdinaryWeilQuartic_neg_iff`), so for a reduction `f` with nonzero `X³` coefficient
we list only the fibre over one of `f` and `f(-X)`:

* `X⁴ - X² + 1 = (X² + 1)²`: `X⁴ - X² + 4` and `X⁴ ∓ 3 X³ + 5 X² ∓ 6 X + 4`;
* `X⁴ + X² + 1 = (X² - 1)²`: `X⁴ + X² + 4`;
* `(X² - X + 2)²`: `(X² - X + 2)²` and `X⁴ + X³ - X² + 2 X + 4`;
* `X⁴ + 1`: `X⁴ - 3 X² + 4` and `(X² + X + 2) (X² - X + 2) = X⁴ + 3 X² + 4`;
* `X⁴ + X³ + X² - X + 1`: `X⁴ + X³ + X² + 2 X + 4`;
* `X⁴ + X³ - X + 1`: `X⁴ - 2 X³ + 3 X² - 4 X + 4` and `X⁴ + X³ + 3 X² + 2 X + 4`.

So the reduction modulo `3` determines neither the quartic nor the conjugacy class of Frobenius
in `PGSp₄(𝔽₃)`: by [BCGP25, Lemma 9.1.3], the polynomial `(X² + 1)²` is the characteristic
polynomial of lifts of elements of each of the three classes `2C`, `6G` and `6H`.

## Main results

* `TauCeti.map_symmetricQuartic_two_zmod_three`: the reduction modulo `3` of
  `X⁴ + a X³ + b X² + 2 a X + 4`.
* `TauCeti.map_symmetricQuartic_two_zmod_three_eq_iff`: the reduction is
  `X⁴ + α X³ + β X² - α X + 1` exactly when `a ≡ α` and `b ≡ β` modulo `3`.
* `TauCeti.image_map_setOf_isOrdinaryWeilQuartic_two`: the reductions modulo `3` of the ordinary
  Weil quartics at `2` are the characteristic polynomials of the similitudes of multiplier `-1`
  in `GSp₄(𝔽₃)`.
* `TauCeti.setOf_isOrdinaryWeilQuartic_two_map_eq_X_pow_four_sub_X_sq_add_one` and its five
  companions: the fibres of the reduction.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645 (2025), §9.2.4 and Table 9.2.5, and Lemma 9.1.3.
-/

public section

open Matrix Polynomial

namespace TauCeti

/-- **The reduction modulo `3` of a symmetric `2`-quartic.** Modulo `3`, the quartic
`X⁴ + a X³ + b X² + 2 a X + 4` becomes `X⁴ + a X³ + b X² - a X + 1`. -/
theorem map_symmetricQuartic_two_zmod_three (a b : ℤ) :
    (symmetricQuartic 2 a b).map (Int.castRingHom (ZMod 3)) =
      X ^ 4 + C (a : ZMod 3) * X ^ 3 + C (b : ZMod 3) * X ^ 2 - C (a : ZMod 3) * X + 1 := by
  have h₂ : ((2 : ℕ) : ZMod 3) = -1 := by decide
  rw [map_symmetricQuartic, h₂]
  simp only [eq_intCast, neg_mul, one_mul, map_neg, even_two, Even.neg_pow, one_pow, map_one]
  ring

/-- The reduction modulo `3` of `X⁴ + a X³ + b X² + 2 a X + 4` is `X⁴ + α X³ + β X² - α X + 1`
exactly when `a ≡ α` and `b ≡ β` modulo `3`. -/
theorem map_symmetricQuartic_two_zmod_three_eq_iff {a b : ℤ} {α β : ZMod 3} :
    (symmetricQuartic 2 a b).map (Int.castRingHom (ZMod 3)) =
        X ^ 4 + C α * X ^ 3 + C β * X ^ 2 - C α * X + 1 ↔
      (a : ZMod 3) = α ∧ (b : ZMod 3) = β := by
  rw [map_symmetricQuartic_two_zmod_three]
  constructor
  · intro h
    have h₃ := congrArg (fun f : (ZMod 3)[X] ↦ f.coeff 3) h
    have h₂ := congrArg (fun f : (ZMod 3)[X] ↦ f.coeff 2) h
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one] at h₃ h₂
    exact ⟨by simpa using h₃, by simpa using h₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The sixteen pairs `(a, b)` of `setOf_isOrdinaryWeilQuartic_two`, as a finite set. -/
private def ordinaryWeilQuarticsTwo : Finset (ℤ × ℤ) :=
  {(0, -1), (3, 5), (-3, 5), (0, 1), (2, 5), (-2, 5), (1, -1), (-1, -1), (0, -3), (0, 3), (1, 1),
    (-1, 1), (2, 3), (-2, 3), (1, 3), (-1, 3)}

/-- The ordinary Weil quartics at `2` satisfying a decidable condition, as a finite set. -/
private lemma setOf_isOrdinaryWeilQuartic_two_and (P : ℤ × ℤ → Prop) [DecidablePred P] :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧ P x} =
      ↑(ordinaryWeilQuarticsTwo.filter P) := by
  ext x
  have h := Set.ext_iff.mp setOf_isOrdinaryWeilQuartic_two x
  simp only [Set.mem_ofPred_eq] at h
  simp [h, ordinaryWeilQuarticsTwo]

/-- **The reductions modulo `3` of the ordinary Weil quartics at `2`** are exactly the nine
characteristic polynomials `X⁴ + a X³ + b X² - a X + 1` of the similitudes of multiplier `-1` in
`GSp₄(𝔽₃)`. -/
theorem image_map_setOf_isOrdinaryWeilQuartic_two :
    (fun x : ℤ × ℤ ↦ (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3))) ''
        {x | IsOrdinaryWeilQuartic 2 x.1 x.2} =
      {f : (ZMod 3)[X] | ∃ M : GSp (Fin 2) (ZMod 3), GSp.multiplier (Fin 2) (ZMod 3) M = -1 ∧
        ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly = f} := by
  rw [GSp.setOf_charpoly_multiplier_eq_neg_one, ← Set.image_univ]
  have hcomp : (fun x : ℤ × ℤ ↦ (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3))) =
      (fun ab : ZMod 3 × ZMod 3 ↦ X ^ 4 + C ab.1 * X ^ 3 + C ab.2 * X ^ 2 - C ab.1 * X + 1) ∘
        fun x : ℤ × ℤ ↦ ((x.1 : ZMod 3), (x.2 : ZMod 3)) :=
    funext fun x ↦ map_symmetricQuartic_two_zmod_three x.1 x.2
  rw [hcomp, Set.image_comp]
  congr 1
  -- Every pair of residues modulo `3` is the reduction of one of the sixteen pairs `(a, b)`.
  have h := setOf_isOrdinaryWeilQuartic_two_and fun _ ↦ True
  simp only [and_true, Finset.filter_true] at h
  rw [h, ← Finset.coe_image, ← Finset.coe_univ, Finset.coe_inj]
  decide +kernel

/-- The ordinary Weil quartics at `2` with a given reduction modulo `3`, written as
`X⁴ + α X³ + β X² - α X + 1`, are those with `(a, b) ≡ (α, β)` modulo `3`. -/
private lemma setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq {f : (ZMod 3)[X]} {α β : ZMod 3}
    (hf : f = X ^ 4 + C α * X ^ 3 + C β * X ^ 2 - C α * X + 1) {s : Finset (ℤ × ℤ)}
    (hs : ordinaryWeilQuarticsTwo.filter
        (fun x ↦ (x.1 : ZMod 3) = α ∧ (x.2 : ZMod 3) = β) = s) :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
      (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) = f} = ↑s := by
  subst hf hs
  simp_rw [map_symmetricQuartic_two_zmod_three_eq_iff]
  exact setOf_isOrdinaryWeilQuartic_two_and _

/-- The ordinary Weil quartics at `2` reducing modulo `3` to `X⁴ - X² + 1 = (X² + 1)²` are
`X⁴ - X² + 4` and `X⁴ ∓ 3 X³ + 5 X² ∓ 6 X + 4`. -/
theorem setOf_isOrdinaryWeilQuartic_two_map_eq_X_pow_four_sub_X_sq_add_one :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
        (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) = X ^ 4 - X ^ 2 + 1} =
      {(0, -1), (3, 5), (-3, 5)} := by
  rw [setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq (α := 0) (β := -1)
    (s := {(0, -1), (3, 5), (-3, 5)}) (by simp only [map_zero, map_neg, map_one]; ring)
    (by decide +kernel)]
  simp

/-- The ordinary Weil quartic at `2` reducing modulo `3` to `X⁴ + X² + 1 = (X² - 1)²` is
`X⁴ + X² + 4`. -/
theorem setOf_isOrdinaryWeilQuartic_two_map_eq_X_pow_four_add_X_sq_add_one :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
        (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) = X ^ 4 + X ^ 2 + 1} =
      {(0, 1)} := by
  rw [setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq (α := 0) (β := 1)
    (s := {(0, 1)}) (by simp only [map_zero, map_one]; ring)
    (by decide +kernel)]
  simp

/-- The ordinary Weil quartics at `2` reducing modulo `3` to `(X² - X + 2)²` are
`(X² - X + 2)²` and `X⁴ + X³ - X² + 2 X + 4`. Their twists by `X ↦ -X` reduce to
`(X² + X + 2)²`. -/
theorem setOf_isOrdinaryWeilQuartic_two_map_eq_X_sq_sub_X_add_two_sq :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
        (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) = (X ^ 2 - X + 2) ^ 2} =
      {(-2, 5), (1, -1)} := by
  rw [setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq (α := 1) (β := -1)
    (s := {(-2, 5), (1, -1)}) (by
    simp only [map_neg, map_one]
    linear_combination (-X ^ 3 + 2 * X ^ 2 - X + 1) * CharP.ofNat_eq_zero (ZMod 3)[X] 3)
    (by decide +kernel)]
  simp

/-- The ordinary Weil quartics at `2` reducing modulo `3` to `X⁴ + 1` are `X⁴ - 3 X² + 4` and
`(X² + X + 2) (X² - X + 2) = X⁴ + 3 X² + 4`. -/
theorem setOf_isOrdinaryWeilQuartic_two_map_eq_X_pow_four_add_one :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
        (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) = X ^ 4 + 1} =
      {(0, -3), (0, 3)} := by
  rw [setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq (α := 0) (β := 0)
    (s := {(0, -3), (0, 3)}) (by simp only [map_zero]; ring)
    (by decide +kernel)]
  simp

/-- The ordinary Weil quartic at `2` reducing modulo `3` to `X⁴ + X³ + X² - X + 1` is
`X⁴ + X³ + X² + 2 X + 4`. Its twist by `X ↦ -X` reduces to `X⁴ - X³ + X² + X + 1`. -/
theorem setOf_isOrdinaryWeilQuartic_two_map_eq_X_pow_four_add_X_pow_three_add_X_sq_sub_X_add_one :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
        (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) =
          X ^ 4 + X ^ 3 + X ^ 2 - X + 1} =
      {(1, 1)} := by
  rw [setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq (α := 1) (β := 1)
    (s := {(1, 1)}) (by simp only [map_one]; ring)
    (by decide +kernel)]
  simp

/-- The ordinary Weil quartics at `2` reducing modulo `3` to `X⁴ + X³ - X + 1` are
`X⁴ - 2 X³ + 3 X² - 4 X + 4` and `X⁴ + X³ + 3 X² + 2 X + 4`. Their twists by `X ↦ -X` reduce to
`X⁴ - X³ + X + 1`. -/
theorem setOf_isOrdinaryWeilQuartic_two_map_eq_X_pow_four_add_X_pow_three_sub_X_add_one :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2 ∧
        (symmetricQuartic 2 x.1 x.2).map (Int.castRingHom (ZMod 3)) = X ^ 4 + X ^ 3 - X + 1} =
      {(-2, 3), (1, 3)} := by
  rw [setOf_isOrdinaryWeilQuartic_two_map_eq_of_eq (α := 1) (β := 0)
    (s := {(-2, 3), (1, 3)}) (by simp only [map_zero, map_one]; ring)
    (by decide +kernel)]
  simp

end TauCeti
