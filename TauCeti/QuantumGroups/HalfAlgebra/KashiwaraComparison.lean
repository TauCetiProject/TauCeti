/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Bar
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

/-!
# Kashiwara's and Lusztig's normalizations of the half quantum algebra

The half quantum algebra `f` carries two normalizations of its skew derivatives and of its form.
Lusztig's are those of `Half χ hχ` for the bicharacter `χ = q^((αᵢ, αⱼ))`. Kashiwara's are those of
`Half χ' hχ'` for the inverse bicharacter `χ' = q^(-(αᵢ, αⱼ))`. The two algebras are identified by
`TauCeti.halfEquivInv`, which fixes the generators.

The bar map `v ↦ v⁻¹` exchanges the two normalizations. If `ᵢr` and `e'ᵢ` are the left skew
derivatives for `χ` and `χ'`, then `e'ᵢ (bar x) = bar (ᵢr x)`. If `(·, ·)` is Kashiwara's form and
`(·, ·)_L` is Lusztig's, which has the norms `(1 - vᵢ⁻²)⁻¹` on the generators, then
`(x, y)_L = ∏ᵢ (1 - vᵢ⁻²)^(-νᵢ) · bar (bar x, bar y)` for `x` of degree `ν`.

## Main results

* `TauCeti.halfRemove_halfEquivInv_halfBar`, `TauCeti.halfRemoveRight_halfEquivInv_halfBar`: the
  bar map exchanges the skew derivatives.
* `TauCeti.halfRemove_eq_halfBar_halfRemove_halfBar`: `ᵢr = bar ∘ e'ᵢ ∘ bar`, and
  `TauCeti.halfRemoveRight_eq_halfBar_halfRemoveRight_halfBar` for the right skew derivatives.
* `TauCeti.halfPairing_halfEquivInv_halfBar`: the bar map exchanges the forms of unit norms.
* `TauCeti.CartanDatum.lusztigHalfPairing_eq_mul_halfPairing_halfBar`: Lusztig's form in terms of
  Kashiwara's.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ χ' : I → I → R}
  (hχ : ∀ i j, χ i j = χ j i) (hχ' : ∀ i j, χ' i j = χ' j i) (hinv : ∀ i j, χ' i j * χ i j = 1)
  (τ : R →+* R) (hτ : ∀ i j, τ (χ i j) * χ i j = 1)

omit [DecidableEq I] in
include hinv hτ in
/-- A second inverse of the braiding is its image under `τ`. -/
private theorem eq_map_braiding : χ' = fun i j => τ (χ i j) :=
  funext₂ fun i j => left_inv_eq_right_inv (hinv i j) ((mul_comm _ _).trans (hτ i j))

/-- **The bar map exchanges the left skew derivatives** of the two normalizations:
`e'ᵢ (bar x) = bar (ᵢr x)`. -/
theorem halfRemove_halfEquivInv_halfBar (i : I) (x : Half χ hχ) :
    halfRemove χ' hχ' i (halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ x)) =
      halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ (halfRemove χ hχ i x)) := by
  obtain rfl := eq_map_braiding hinv τ hτ
  rw [halfEquivInv_halfBar, halfEquivInv_halfBar, halfRemove_halfMapRingHom]

/-- **The bar map exchanges the right skew derivatives** of the two normalizations. -/
theorem halfRemoveRight_halfEquivInv_halfBar (i : I) (x : Half χ hχ) :
    halfRemoveRight χ' hχ' i (halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ x)) =
      halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ (halfRemoveRight χ hχ i x)) := by
  obtain rfl := eq_map_braiding hinv τ hτ
  rw [halfEquivInv_halfBar, halfEquivInv_halfBar, halfRemoveRight_halfMapRingHom]

/-- **The bar map exchanges the forms** of the two normalizations, with unit norms on the
generators. -/
theorem halfPairing_halfEquivInv_halfBar (x y : Half χ hχ) :
    halfPairing χ' hχ' (halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ x))
        (halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ y)) = τ (halfPairing χ hχ x y) := by
  obtain rfl := eq_map_braiding hinv τ hτ
  rw [halfEquivInv_halfBar, halfEquivInv_halfBar, halfPairing_halfMapRingHom]

/-- **The left skew derivative for `χ` is the bar conjugate of the one for `χ'`**:
`ᵢr = bar ∘ e'ᵢ ∘ bar`, for an involution `τ`. -/
theorem halfRemove_eq_halfBar_halfRemove_halfBar (hinvol : Function.Involutive τ) (i : I)
    (x : Half χ hχ) :
    halfRemove χ hχ i x = halfBar χ hχ τ hτ ((halfEquivInv hχ hχ' hinv).symm
      (halfRemove χ' hχ' i (halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ x)))) := by
  rw [halfRemove_halfEquivInv_halfBar, AlgEquiv.symm_apply_apply, halfBar_halfBar _ _ _ _ hinvol]

/-- **The right skew derivative for `χ` is the bar conjugate of the one for `χ'`**, for an
involution `τ`. -/
theorem halfRemoveRight_eq_halfBar_halfRemoveRight_halfBar (hinvol : Function.Involutive τ) (i : I)
    (x : Half χ hχ) :
    halfRemoveRight χ hχ i x = halfBar χ hχ τ hτ ((halfEquivInv hχ hχ' hinv).symm
      (halfRemoveRight χ' hχ' i (halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ x)))) := by
  rw [halfRemoveRight_halfEquivInv_halfBar, AlgEquiv.symm_apply_apply,
    halfBar_halfBar _ _ _ _ hinvol]

namespace CartanDatum

variable {K X Y : Type*} [Field K] [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y)
  {q : K} (hq : q ≠ 0) (τ : K →+* K)
  (hτ : ∀ i j, τ (cartanBraiding D q i j) * cartanBraiding D q i j = 1)

/-- **Lusztig's form in terms of Kashiwara's**: for `x` of degree `ν`,
`(x, y)_L = ∏ᵢ (1 - qᵢ⁻²)^(-νᵢ) · bar (bar x, bar y)`. The form on the right is that of the half
algebra at `q⁻¹`, with unit norms on the generators. -/
theorem lusztigHalfPairing_eq_mul_halfPairing_halfBar (hinvol : Function.Involutive τ)
    {ν : I →₀ ℕ} {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) ν)
    (y : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    let bar := fun z => halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
      (cartanBraiding_inv_mul_cancel D hq) (halfBar _ (cartanBraiding_symm D q) τ hτ z)
    D.lusztigHalfPairing q x y = (ν.prod fun i n => (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ ^ n) *
      τ (halfPairing (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) (bar x) (bar y)) := by
  intro bar
  rw [halfPairing_halfEquivInv_halfBar, hinvol,
    lusztigHalfPairing_eq_mul_of_mem_halfGradedPiece _ _ hx]

end CartanDatum

end TauCeti
