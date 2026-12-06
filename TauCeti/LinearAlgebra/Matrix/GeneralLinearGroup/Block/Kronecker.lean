/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Kronecker powers of Levi matrices

The tensor-power matrix representation of the Levi subgroup after coefficient change.
-/

public noncomputable section

open Matrix

namespace TauCeti.GeneralLinear

variable {n α W R : Type*} [Fintype n] [DecidableEq n] [CommRing W] [CommSemiring R]

/-- The Levi action on the tensor power over `R`, with words of length `d` indexing the
basis, after mapping coefficients along `ι`. -/
def leviKroneckerPower (w : n → α) (ι : W →+* R) (d : ℕ) :
    TauCeti.leviSubgroup w W →* Matrix (Fin d → n) (Fin d → n) R :=
  ({ toFun := fun A ↦ A.kroneckerPower (Fin d)
     map_one' := kroneckerPower_one
     map_mul' := kroneckerPower_mul } : Matrix n n R →* Matrix (Fin d → n) (Fin d → n) R).comp
    ((RingHom.mapMatrix ι).toMonoidHom.comp
      ((Units.coeHom (Matrix n n W)).comp (TauCeti.leviSubgroup w W).subtype))

/-- The action matrix is the Kronecker power of the entrywise image of the Levi matrix. -/
theorem leviKroneckerPower_apply (w : n → α) (ι : W →+* R) (d : ℕ)
    (g : TauCeti.leviSubgroup w W) :
    leviKroneckerPower w ι d g = ((g.val : Matrix n n W).map ι).kroneckerPower (Fin d) := (rfl)

/-- An entry of the tensor-power action is the product of the corresponding entries of
the Levi matrix after coefficient change. -/
@[simp] theorem leviKroneckerPower_apply_apply (w : n → α) (ι : W →+* R) (d : ℕ)
    (g : TauCeti.leviSubgroup w W) (a b : Fin d → n) :
    leviKroneckerPower w ι d g a b = ∏ i, ι ((g.val : Matrix n n W) (a i) (b i)) := by
  rw [leviKroneckerPower_apply, kroneckerPower_apply]
  rfl

end TauCeti.GeneralLinear
