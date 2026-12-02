/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.IntegralLattice.Basic

/-!
# Comparison with completed symmetric integer lattices

`IntegralQuadraticLattice.toIntegralLattice` equips the same carrier with the associated
rational pairing when that pairing is integral on the carrier. Its restriction is computed by
`IntegralLattice.integralForm_cast` and `IntegralQuadraticLattice.toIntegralLattice_form`.

For a symmetric integral lattice, `IntegralLattice.toIntegralQuadraticLattice` uses the
diagonal of its pairing. Converting back recovers the original pairing and embedded carrier,
since `QuadraticMap.associated_left_inverse` recovers the pairing over `ℚ`.
No evenness hypothesis or division over `ℤ` is needed.
-/

public section

namespace TauCeti

open LinearMap.BilinForm (dualSubmodule)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace IntegralQuadraticLattice

variable {Q : QuadraticForm ℚ V}

/-- Equip the carrier with the symmetric bilinear form associated to `Q`, provided this
pairing takes integer values on pairs of carrier vectors. -/
def toIntegralLattice (L : IntegralQuadraticLattice ℤ Q)
    (h : L.carrier ≤ dualSubmodule (QuadraticMap.associated (R := ℚ) Q) L.carrier) :
    IntegralLattice V :=
  IntegralLattice.ofSubmodule L.carrier (QuadraticMap.associated (R := ℚ) Q)
    ⟨QuadraticMap.associated_isSymm ℚ Q⟩ h

/-- Conversion to a symmetric lattice keeps the embedded integer carrier. -/
@[simp]
theorem toIntegralLattice_carrier (L : IntegralQuadraticLattice ℤ Q)
    (h : L.carrier ≤ dualSubmodule (QuadraticMap.associated (R := ℚ) Q) L.carrier) :
    (L.toIntegralLattice h).carrier = L.carrier :=
  IntegralLattice.ofSubmodule_carrier ..

/-- The converted lattice carries the rational pairing associated to `Q`. -/
@[simp]
theorem toIntegralLattice_form (L : IntegralQuadraticLattice ℤ Q)
    (h : L.carrier ≤ dualSubmodule (QuadraticMap.associated (R := ℚ) Q) L.carrier) :
    (L.toIntegralLattice h).form = QuadraticMap.associated (R := ℚ) Q :=
  IntegralLattice.ofSubmodule_form ..

end IntegralQuadraticLattice

namespace IntegralLattice

/-- Regard the carrier of a symmetric lattice as an integral quadratic lattice for the diagonal
quadratic form `L.form.toQuadraticMap`. -/
def toIntegralQuadraticLattice (L : IntegralLattice V) :
    IntegralQuadraticLattice ℤ L.form.toQuadraticMap :=
  IntegralQuadraticLattice.ofCarrier L.carrier fun x hx ↦ by
    have h : L.form x x ∈ (1 : Submodule ℤ ℚ) := L.form_mem_one ⟨x, hx⟩ ⟨x, hx⟩
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp h
    exact ⟨n, hn.trans (LinearMap.BilinMap.toQuadraticMap_apply L.form x).symm⟩

/-- The quadratic lattice of the diagonal form has the same embedded integer carrier. -/
@[simp]
theorem toIntegralQuadraticLattice_carrier (L : IntegralLattice V) :
    L.toIntegralQuadraticLattice.carrier = L.carrier :=
  IntegralQuadraticLattice.carrier_ofCarrier _ _

/-- The diagonal lattice pairing is integral on its carrier. -/
theorem toIntegralQuadraticLattice_le_dual (L : IntegralLattice V) :
    L.toIntegralQuadraticLattice.carrier ≤
      dualSubmodule (QuadraticMap.associated (R := ℚ) L.form.toQuadraticMap)
        L.toIntegralQuadraticLattice.carrier := by
  rw [QuadraticMap.associated_left_inverse ℚ L.isSymm.eq]
  exact L.le_dual

/-- Passing to the lattice for the diagonal form and restoring its pairing gives back the
original symmetric lattice. -/
@[simp]
theorem toIntegralQuadraticLattice_toIntegralLattice (L : IntegralLattice V) :
    L.toIntegralQuadraticLattice.toIntegralLattice
      L.toIntegralQuadraticLattice_le_dual = L := by
  apply IntegralLattice.ext
  · simp only [IntegralQuadraticLattice.toIntegralLattice_carrier,
      toIntegralQuadraticLattice_carrier]
  · simp only [IntegralQuadraticLattice.toIntegralLattice_form,
      QuadraticMap.associated_left_inverse ℚ L.isSymm.eq]
end IntegralLattice

end TauCeti
