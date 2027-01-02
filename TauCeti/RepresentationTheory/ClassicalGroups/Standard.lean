/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.OfGL

/-!
# The standard representation of the general linear group

This file defines the tautological representation of `GL n k` on column vectors, together with
its finite-dimensional and dual forms. Over a commutative ring, the standard and dual characters
are the traces of the matrix and its inverse, respectively.

## Main definitions

* `TauCeti.stdRep`: the standard representation of `GL n k`.
* `TauCeti.stdFDRep`: the standard representation as a finite-dimensional representation.
* `TauCeti.stdDualRep`: the contragredient of the standard representation.

## Main results

* `MonoidHom.stdRep_comp_eq_ofGL`: the composite of the standard representation with a homomorphism
  `f` to `GL n k` is `Representation.ofGL f`.
-/

public section

open Matrix

universe u

namespace TauCeti

variable (k : Type u) (n : ℕ)

section CommSemiring

variable [CommSemiring k]

/-- The standard representation of `GL n k` on column vectors. -/
def stdRep : Representation k (GL (Fin n) k) (Fin n → k) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := k) (n := Fin n))).comp
    (Units.coeHom _)

/-- The standard representation acts by matrix-vector multiplication. -/
@[simp]
theorem stdRep_apply (g : GL (Fin n) k) :
    stdRep k n g = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) k) :=
  LinearMap.ext (Matrix.toLinAlgEquiv'_apply (g : Matrix (Fin n) (Fin n) k))

/-- Evaluation of the standard action is matrix-vector multiplication. -/
theorem stdRep_apply_apply (g : GL (Fin n) k) (v : Fin n → k) :
    stdRep k n g v = (g : Matrix (Fin n) (Fin n) k) *ᵥ v := by
  rw [stdRep_apply, Matrix.mulVecLin_apply]

variable {k n} in
/-- Composing the standard representation of `GL n k` with a homomorphism `f` to `GL n k` gives the
representation of `f` on column vectors. -/
theorem _root_.MonoidHom.stdRep_comp_eq_ofGL {G : Type*} [Monoid G] (f : G →* GL (Fin n) k) :
    (stdRep k n).comp f = Representation.ofGL f :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by simp [Matrix.toLin'_apply']

/-- The standard representation is faithful. -/
theorem stdRep_injective : Function.Injective (stdRep k n) :=
  fun _ _ h => Units.ext (Matrix.toLinAlgEquiv'.injective h)

/-- The dual, or contragredient, of the standard representation. -/
noncomputable def stdDualRep :
    Representation k (GL (Fin n) k) (Module.Dual k (Fin n → k)) :=
  (stdRep k n).dual

/-- The dual standard action is the transpose of the inverse standard action. -/
@[simp]
theorem stdDualRep_apply (g : GL (Fin n) k) :
    stdDualRep k n g =
      Module.Dual.transpose (R := k)
        (Matrix.mulVecLin ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) := by
  rw [stdDualRep, Representation.dual_apply, stdRep_apply]

end CommSemiring

section CommRing

variable [CommRing k]

/-- The standard representation of `GL n k`, bundled as an object of `FDRep`. -/
noncomputable abbrev stdFDRep : FDRep k (GL (Fin n) k) :=
  FDRep.of (stdRep k n)

/-- The dual standard representation, bundled as an object of `FDRep`. -/
noncomputable abbrev stdDualFDRep : FDRep k (GL (Fin n) k) :=
  FDRep.of (stdDualRep k n)

/-- The character of the standard representation is the matrix trace. -/
@[simp]
theorem char_stdRep (g : GL (Fin n) k) :
    (stdRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  rw [Representation.character, stdRep_apply, Matrix.trace_mulVecLin_eq]

/-- The character of the dual standard representation is the trace at the inverse matrix. -/
@[simp]
theorem char_stdDualRep (g : GL (Fin n) k) : (stdDualRep k n).character g =
      Matrix.trace ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  rw [stdDualRep, Representation.char_dual, char_stdRep]

end CommRing

section Field

variable [Field k]

/-- The character of the bundled standard representation is the matrix trace. -/
@[simp]
theorem char_stdFDRep (g : GL (Fin n) k) :
    (stdFDRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using
    char_stdRep k n g

/-- The character of the bundled dual standard representation is the inverse matrix trace. -/
@[simp]
theorem char_stdDualFDRep (g : GL (Fin n) k) : (stdDualFDRep k n).character g =
      Matrix.trace ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using
    char_stdDualRep k n g

end Field

end TauCeti
