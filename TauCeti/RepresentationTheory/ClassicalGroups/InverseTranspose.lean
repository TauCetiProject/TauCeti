/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RepresentationTheory.Semisimple

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Inverse transpose and the dual representation of a general linear group

A matrix over a field is conjugate to its transpose. Thus pulling a representation back by
inverse transpose gives the same characteristic polynomials as taking its linear dual.
The Brauer–Nesbitt theorem identifies these two operations up to equivalence on
finite-dimensional semisimple representations, in arbitrary characteristic.
-/

public section

open Matrix

namespace Representation

variable {n F k V : Type*} [Fintype n] [DecidableEq n] [Field F] [Field k]
  [AddCommGroup V] [Module k V]

/-- For a finite-dimensional semisimple representation, pulling back by inverse transpose is
equivalent to taking the contragredient. -/
theorem nonempty_equiv_comp_inverseTranspose_dual [FiniteDimensional k V]
    (ρ : Representation k (GL n F) V) [ρ.IsSemisimpleRepresentation] :
    Nonempty (Equiv (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom) ρ.dual) := by
  have := (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff
    GeneralLinearGroup.inverseTranspose.toMonoidHom
    GeneralLinearGroup.inverseTranspose.surjective ρ).mpr ‹ρ.IsSemisimpleRepresentation›
  refine nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _ fun g ↦ ?_
  obtain ⟨h, hh⟩ := isConj_iff.mp (GeneralLinearGroup.isConj_transpose g⁻¹)
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, inv_inv] at hh
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hh,
    charpoly_apply_conj, charpoly_dual_apply]

end Representation
