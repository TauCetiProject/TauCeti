/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Bicharacter forms on a monoid algebra

The bilinear extension `bicharacterForm` sends multiplication of bicharacters to convolution.
The exchange of tensor factors corresponds to flipping the bicharacter.
-/

public noncomputable section

open Coalgebra MonoidAlgebra TensorProduct WithConv

namespace TauCeti

variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- The bilinear extension of a bicharacter to `k[G] ⊗ k[G]`. -/
def bicharacterForm (χ : G →* G →* kˣ) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k :=
  TensorProduct.lift ((basis G k).constr k fun g ↦ (basis G k).constr k fun h ↦ (χ g h : k))

/-- The value of the form on two basis elements with coefficients. -/
@[simp]
theorem bicharacterForm_single (χ : G →* G →* kˣ) (g h : G) (a b : k) :
    bicharacterForm χ (single g a ⊗ₜ single h b) = a * b * χ g h := by
  simp [bicharacterForm, mul_assoc]

/-- Pointwise multiplication induces convolution. -/
theorem toConv_bicharacterForm_mul (χ ψ : G →* G →* kˣ) :
    toConv (bicharacterForm χ) * toConv (bicharacterForm ψ) =
      toConv (bicharacterForm (χ * ψ)) := by
  ext g h
  simp [bicharacterForm_single]

/-- The trivial bicharacter gives the convolution unit. -/
theorem toConv_bicharacterForm_one :
    toConv (bicharacterForm (1 : G →* G →* kˣ)) = 1 := by
  ext g h
  simp [bicharacterForm_single]

/-- Exchanging the factors flips the bicharacter. -/
theorem bicharacterForm_comp_comm (χ : G →* G →* kˣ) :
    bicharacterForm χ ∘ₗ (TensorProduct.comm k _ _).toLinearMap = bicharacterForm χ.flip := by
  ext g h
  simp [bicharacterForm_single]

end TauCeti
