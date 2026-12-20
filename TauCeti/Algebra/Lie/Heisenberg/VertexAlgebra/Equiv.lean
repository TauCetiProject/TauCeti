/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! # Isometric equivalences of Heisenberg vertex algebras

An isometric equivalence of generating spaces induces an equivalence of their
actual Fock vertex algebras. The inverse is the map induced by the inverse
isometry. Vacuum and every state-field coefficient are preserved, so the
existing formal-vertex equivalence also preserves translation. No basis,
finite dimension, nondegeneracy or positive-rank condition is imposed.

This supplies the form-isometry comparison of the oscillator model in
VertexOperatorAlgebrasAndTensorCategories target 0.3b. The polynomial field
comparison and conformal data are separate suppliers.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H H' : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup H'] [Module R H']
variable (B : LinearMap.BilinForm R H) (B' : LinearMap.BilinForm R H')
  [HasUniqueDiv (HeisenbergFockSpace R H)]
  (hB : B.IsSymm)

/-- An isometric equivalence induces an equivalence of the reconstructed Fock vertex
algebras, preserving every state-field coefficient. -/
def formalVertexAxiomsEquiv (f : B.IsometryEquiv B') :
    let e := SymmetricAlgebra.mapEquiv R (Finsupp.mapRange.linearEquiv (α := ℕ) f.toLinearEquiv)
    letI : HasUniqueDiv (HeisenbergFockSpace R H') :=
      Function.Injective.hasUniqueDiv
        e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom e.symm.injective
    (formalVertexAxioms B hB).Equiv
      (formalVertexAxioms B' ⟨fun x y => by
        simpa only [f.symm.map_app] using hB.eq (f.symm x) (f.symm y)⟩) := by
  let e := SymmetricAlgebra.mapEquiv R (Finsupp.mapRange.linearEquiv (α := ℕ) f.toLinearEquiv)
  letI : HasUniqueDiv (HeisenbergFockSpace R H') :=
    Function.Injective.hasUniqueDiv
      e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom e.symm.injective
  let hB' : B'.IsSymm := ⟨fun x y => by
    simpa only [f.symm.map_app] using hB.eq (f.symm x) (f.symm y)⟩
  have hleft : f.symm.toIsometry.comp f.toIsometry = .id B := by
    ext x
    exact f.toLinearEquiv.symm_apply_apply x
  have hright : f.toIsometry.comp f.symm.toIsometry = .id B' := by
    ext x
    exact f.toLinearEquiv.apply_symm_apply x
  exact FormalVertexAxioms.Equiv.ofHom
    (formalVertexAxiomsHom B B' hB hB' f.toIsometry)
    (formalVertexAxiomsHom B' B hB' hB f.symm.toIsometry)
    (by rw [formalVertexAxiomsHom_comp, hleft, formalVertexAxiomsHom_id])
    (by rw [formalVertexAxiomsHom_comp, hright, formalVertexAxiomsHom_id])

/-- The induced equivalence acts by the canonical map of symmetric algebras. -/
@[simp]
theorem coe_formalVertexAxiomsEquiv (f : B.IsometryEquiv B') :
    let e := SymmetricAlgebra.mapEquiv R (Finsupp.mapRange.linearEquiv (α := ℕ) f.toLinearEquiv)
    letI : HasUniqueDiv (HeisenbergFockSpace R H') :=
      Function.Injective.hasUniqueDiv
        e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom e.symm.injective
    ⇑(formalVertexAxiomsEquiv B B' hB f) =
      SymmetricAlgebra.map R (Finsupp.mapRange.linearMap f.toIsometry.toLinearMap) := by
  let e := SymmetricAlgebra.mapEquiv R (Finsupp.mapRange.linearEquiv (α := ℕ) f.toLinearEquiv)
  let : HasUniqueDiv (HeisenbergFockSpace R H') :=
    Function.Injective.hasUniqueDiv
      e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom e.symm.injective
  simp [formalVertexAxiomsEquiv]

end TauCeti.HeisenbergFockSpace
