/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Bicharacter
public import TauCeti.Algebra.Bialgebra.Coquasitriangular

/-!
# The coquasitriangular structure of a bicharacter

A bicharacter `χ : G × G → kˣ` of a commutative monoid `G` gives a coquasitriangular structure on
the monoid algebra `k[G]`, with `r(g, h) = χ(g, h)` on the basis. It is cotriangular exactly when
`χ(g, h) χ(h, g) = 1` for all `g` and `h`.

## Main definitions

* `TauCeti.CoquasitriangularStructure.ofBicharacter`: the coquasitriangular structure on `k[G]` of
  a bicharacter.

## Main statements

* `TauCeti.CoquasitriangularStructure.isCotriangular_ofBicharacter_iff`: the criterion for a
  cotriangular structure.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.5
  (cobraided bialgebras).
-/

public noncomputable section

open Coalgebra MonoidAlgebra TensorProduct WithConv

namespace TauCeti.CoquasitriangularStructure

variable {k G : Type*} [CommSemiring k]

variable [CommMonoid G]

/-- The coquasitriangular structure on `k[G]` of a bicharacter `χ` of a commutative monoid `G`, with
`r(g, h) = χ(g, h)`. -/
def ofBicharacter (χ : G →* G →* kˣ) : CoquasitriangularStructure k (MonoidAlgebra k G) where
  r := bicharacterForm (fun g h ↦ (χ g h : k))
  isUnit_toConv := by
    refine isUnit_iff_exists.2 ⟨toConv (bicharacterForm (fun g h ↦ (↑((χ g h)⁻¹) : k))), ?_, ?_⟩
    · rw [toConv_bicharacterForm_mul]
      ext g h
      simp [← Units.val_mul]
    · rw [toConv_bicharacterForm_mul]
      ext g h
      simp [← Units.val_mul]
  mul_left := bicharacterForm_mul_left _ (by intro g g' h; simp)
  mul_right y z := by
    let f := fun g h ↦ (χ g h : k)
    have hflip (x : MonoidAlgebra k G) :
        bicharacterForm f ∘ₗ (TensorProduct.mk k _ _).flip x =
          bicharacterForm (fun a b ↦ f b a) ∘ₗ TensorProduct.mk k _ _ x := by
      rw [← bicharacterForm_comp_comm]
      ext g
      simp [f]
    rw [hflip, hflip, hflip, mul_comm y z]
    exact bicharacterForm_mul_left _ (by intro g g' h; simp [f]) z y
  comm := by
    ext g h
    simp [bicharacterForm_single, single_mul_single, mul_comm]

/-- The form of the structure is the bilinear extension of the bicharacter. -/
theorem ofBicharacter_r (χ : G →* G →* kˣ) :
    (ofBicharacter χ).r = bicharacterForm (fun g h ↦ (χ g h : k)) :=
  (rfl)

/-- Evaluation on two basis elements with coefficients. -/
@[simp]
theorem ofBicharacter_r_single_tmul_single (χ : G →* G →* kˣ) (g h : G) (a b : k) :
    (ofBicharacter χ).r (single g a ⊗ₜ single h b) = a * b * χ g h :=
  bicharacterForm_single (fun g h ↦ (χ g h : k)) g h a b

/-- The coquasitriangular structure of `χ` is cotriangular exactly when `χ(g, h) χ(h, g) = 1` for
all `g` and `h`. -/
theorem isCotriangular_ofBicharacter_iff (χ : G →* G →* kˣ) :
    (ofBicharacter χ).IsCotriangular ↔ ∀ g h, χ g h * χ h g = 1 := by
  rw [isCotriangular_def, ofBicharacter_r, bicharacterForm_comp_comm,
    toConv_bicharacterForm_mul]
  constructor
  · intro h g g'
    have := congr($h (single g' 1 ⊗ₜ single g 1))
    simpa [← Units.val_mul] using this
  · intro h
    ext g g'
    simp [← Units.val_mul, h g' g]

end TauCeti.CoquasitriangularStructure
