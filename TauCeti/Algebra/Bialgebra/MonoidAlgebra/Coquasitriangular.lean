/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.Coquasitriangular

import TauCeti.Algebra.MonoidAlgebra.Basis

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

section Monoid

variable [Monoid G]

/-- The bilinear extension of a bicharacter to `k[G] ⊗ k[G]`. -/
private def bicharacterForm (χ : G →* G →* kˣ) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k :=
  TensorProduct.lift ((basis G k).constr k fun g ↦ (basis G k).constr k fun h ↦ (χ g h : k))

private theorem bicharacterForm_single (χ : G →* G →* kˣ) (g h : G) (a b : k) :
    bicharacterForm χ (single g a ⊗ₜ single h b) = a * b * χ g h := by
  simp [bicharacterForm, mul_assoc]

private theorem toConv_bicharacterForm_mul (χ ψ : G →* G →* kˣ) :
    toConv (bicharacterForm χ) * toConv (bicharacterForm ψ) =
      toConv (bicharacterForm (χ * ψ)) := by
  ext g h
  simp [bicharacterForm_single]

private theorem toConv_bicharacterForm_one :
    toConv (bicharacterForm (1 : G →* G →* kˣ)) = 1 := by
  ext g h
  simp [bicharacterForm_single]

private theorem bicharacterForm_comp_comm (χ : G →* G →* kˣ) :
    bicharacterForm χ ∘ₗ (TensorProduct.comm k _ _).toLinearMap = bicharacterForm χ.flip := by
  ext g h
  simp [bicharacterForm_single]

end Monoid

variable [CommMonoid G]

/-- The coquasitriangular structure on `k[G]` of a bicharacter `χ` of a commutative monoid `G`, with
`r(g, h) = χ(g, h)`. -/
def ofBicharacter (χ : G →* G →* kˣ) : CoquasitriangularStructure k (MonoidAlgebra k G) where
  r := bicharacterForm χ
  isUnit_toConv := isUnit_iff_exists.2 ⟨toConv (bicharacterForm χ⁻¹),
    by rw [toConv_bicharacterForm_mul, mul_inv_cancel, toConv_bicharacterForm_one],
    by rw [toConv_bicharacterForm_mul, inv_mul_cancel, toConv_bicharacterForm_one]⟩
  mul_left x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.comp_add, toConv_add, hx, hx']
    | single g a =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.comp_add, toConv_add, hy, hy']
      | single g' a' =>
        ext h
        simp [bicharacterForm_single, single_mul_single, mul_mul_mul_comm]
  mul_right y z := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [add_mul, mul_add, map_add, LinearMap.comp_add, toConv_add,
        hy, hy']
    | single g a =>
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [add_mul, mul_add, map_add, LinearMap.comp_add, toConv_add,
          hz, hz']
      | single g' a' =>
        ext h
        simp [bicharacterForm_single, single_mul_single, mul_mul_mul_comm, mul_comm]
  comm := by
    ext g h
    simp [bicharacterForm_single, single_mul_single, mul_comm]

@[simp]
theorem ofBicharacter_r_single_tmul_single (χ : G →* G →* kˣ) (g h : G) (a b : k) :
    (ofBicharacter χ).r (single g a ⊗ₜ single h b) = a * b * χ g h :=
  bicharacterForm_single χ g h a b

/-- The coquasitriangular structure of `χ` is cotriangular exactly when `χ(g, h) χ(h, g) = 1` for
all `g` and `h`. -/
theorem isCotriangular_ofBicharacter_iff (χ : G →* G →* kˣ) :
    (ofBicharacter χ).IsCotriangular ↔ ∀ g h, χ g h * χ h g = 1 := by
  have h : (ofBicharacter χ).IsCotriangular ↔ toConv (bicharacterForm (χ.flip * χ)) = 1 := by
    rw [isCotriangular_def, ← toConv_bicharacterForm_mul, ← bicharacterForm_comp_comm]
    rfl
  rw [h]
  refine ⟨fun h g g' ↦ ?_, fun h ↦ ?_⟩
  · have := congr($h (single g 1 ⊗ₜ single g' 1))
    simpa [bicharacterForm_single, ← Units.val_mul, mul_comm] using this
  · rw [← toConv_bicharacterForm_one]
    congr
    ext g g'
    simp [h g' g]

end TauCeti.CoquasitriangularStructure
