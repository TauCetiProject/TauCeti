/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Kronecker products of invertible matrices

The Kronecker product gives the homomorphism from a product of general linear groups to the
one indexed by pairs (`Matrix.GeneralLinearGroup.kroneckerHom`), together with the induced
coordinate action on `m × n → R` (`Matrix.GeneralLinearGroup.kroneckerDistribMulAction`). It
expresses the action on a tensor product in product-basis coordinates.
-/

public section

open scoped Kronecker

namespace Matrix.GeneralLinearGroup

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The Kronecker product of two invertible matrices, as a group homomorphism. -/
def kroneckerHom : GL m R × GL n R →* GL (m × n) R :=
  { toFun := fun g ↦ g.1.kronecker g.2
    map_one' := Units.ext one_kronecker_one
    map_mul' := fun g h ↦ Units.ext <|
      mul_kronecker_mul (g.1 : Matrix m m R) (h.1 : Matrix m m R)
        (g.2 : Matrix n n R) (h.2 : Matrix n n R) }

/-- The underlying matrix of `kroneckerHom` is the Kronecker product of the underlying matrices. -/
@[simp]
theorem coe_kroneckerHom (g : GL m R × GL n R) :
    (kroneckerHom g : Matrix (m × n) (m × n) R) =
      (g.1 : Matrix m m R) ⊗ₖ (g.2 : Matrix n n R) := (rfl)

/-- Applying a ring homomorphism entrywise commutes with the Kronecker product. -/
@[simp]
theorem map_kroneckerHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL m R) (h : GL n R) :
    map f (kroneckerHom (g, h)) = kroneckerHom (map f g, map f h) := by
  apply Units.ext
  rw [val_map_apply, coe_kroneckerHom, coe_kroneckerHom, val_map_apply, val_map_apply,
    Matrix.map_kronecker]

/-- The distributive action of a monoid `G` on `m × n → R` induced by a pair of matrix
representations `σ : G →* GL m R` and `ρ : G →* GL n R` via `kroneckerHom`. -/
@[instance_reducible]
def kroneckerDistribMulAction {G : Type*} [Monoid G] (σ : G →* GL m R) (ρ : G →* GL n R) :
    DistribMulAction G (m × n → R) :=
  DistribMulAction.compHom (m × n → R)
    (Matrix.mulVecModuleEnd.comp
      ((Units.coeHom (Matrix (m × n) (m × n) R)).comp (kroneckerHom.comp (σ.prod ρ))))

/-- Evaluating `kroneckerDistribMulAction` applies the Kronecker product matrix by `mulVec`. -/
@[simp]
theorem kroneckerDistribMulAction_smul {G : Type*} [Monoid G] (σ : G →* GL m R) (ρ : G →* GL n R)
    (g : G) (w : m × n → R) :
    letI := kroneckerDistribMulAction σ ρ
    g • w = ((σ g : Matrix m m R) ⊗ₖ (ρ g : Matrix n n R)) *ᵥ w := by
  simp [MulAction.compHom_smul_def, Matrix.mulVecModuleEnd]

/-- The coordinate action `kroneckerDistribMulAction` commutes with scalar multiplication by
`R`. -/
theorem kroneckerDistribMulAction_smulCommClass {G : Type*} [Monoid G] (σ : G →* GL m R)
    (ρ : G →* GL n R) :
    letI := kroneckerDistribMulAction σ ρ
    SMulCommClass R G (m × n → R) := by
  let := kroneckerDistribMulAction σ ρ
  exact ⟨fun _ _ _ ↦ by simp [Matrix.mulVec_smul]⟩

end Matrix.GeneralLinearGroup
