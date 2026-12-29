/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-! # Isometric equivalences of Heisenberg vertex algebras

An isometric equivalence of generating spaces induces an equivalence of their
Fock vertex algebras. The inverse is the map induced by the inverse
isometry. Vacuum and every state-field coefficient are preserved, so the
existing formal-vertex equivalence also preserves translation. No basis,
finite dimension, nondegeneracy or positive-rank condition is imposed.

-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H H' : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup H'] [Module R H']
variable (B : LinearMap.BilinForm R H) (B' : LinearMap.BilinForm R H')
  [HasUniqueDiv (HeisenbergFockSpace R H)]
  (hB : B.IsSymm)

/-- Transfer unique divisibility to the target Fock space through the inverse carrier map. -/
abbrev hasUniqueDivOfIsometryEquiv (f : B.IsometryEquiv B') :
    HasUniqueDiv (HeisenbergFockSpace R H') :=
  let e := SymmetricAlgebra.mapEquiv R (Finsupp.mapRange.linearEquiv (α := ℕ) f.toLinearEquiv)
  Function.Injective.hasUniqueDiv
    e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom e.symm.injective

/-- An isometric equivalence induces an equivalence of the reconstructed Fock vertex
algebras, preserving every state-field coefficient. -/
def formalVertexAxiomsEquiv (f : B.IsometryEquiv B') :
    letI := hasUniqueDivOfIsometryEquiv B B' f
    (formalVertexAxioms B hB).Equiv (formalVertexAxioms B' (f.isSymm_iff.mpr hB)) := by
  letI := hasUniqueDivOfIsometryEquiv B B' f
  have hleft : f.symm.toIsometry.comp f.toIsometry = .id B := by
    ext x
    exact f.toLinearEquiv.symm_apply_apply x
  have hright : f.toIsometry.comp f.symm.toIsometry = .id B' := by
    ext x
    exact f.toLinearEquiv.apply_symm_apply x
  exact FormalVertexAxioms.Equiv.ofHom
    (formalVertexAxiomsHom B B' hB (f.isSymm_iff.mpr hB) f.toIsometry)
    (formalVertexAxiomsHom B' B (f.isSymm_iff.mpr hB) hB f.symm.toIsometry)
    (by rw [formalVertexAxiomsHom_comp, hleft, formalVertexAxiomsHom_id])
    (by rw [formalVertexAxiomsHom_comp, hright, formalVertexAxiomsHom_id])

/-- The induced equivalence acts by the canonical map of symmetric algebras. -/
@[simp]
theorem coe_formalVertexAxiomsEquiv (f : B.IsometryEquiv B') :
    let := hasUniqueDivOfIsometryEquiv B B' f
    ⇑(formalVertexAxiomsEquiv B B' hB f) =
      SymmetricAlgebra.map R (Finsupp.mapRange.linearMap f.toIsometry.toLinearMap) := by
  let := hasUniqueDivOfIsometryEquiv B B' f
  simp [formalVertexAxiomsEquiv]

/-- The morphism underlying the equivalence is the existing isometry-induced morphism. -/
@[simp]
theorem toHom_formalVertexAxiomsEquiv (f : B.IsometryEquiv B') :
    let := hasUniqueDivOfIsometryEquiv B B' f
    (formalVertexAxiomsEquiv B B' hB f).toHom =
      formalVertexAxiomsHom B B' hB (f.isSymm_iff.mpr hB) f.toIsometry := by
  let := hasUniqueDivOfIsometryEquiv B B' f
  exact FormalVertexAxioms.Equiv.toHom_ofHom ..

/-- The inverse equivalence is induced by the inverse isometry. -/
@[simp]
theorem formalVertexAxiomsEquiv_symm (f : B.IsometryEquiv B') :
    let := hasUniqueDivOfIsometryEquiv B B' f
    (formalVertexAxiomsEquiv B B' hB f).symm =
      formalVertexAxiomsEquiv B' B (f.isSymm_iff.mpr hB) f.symm := by
  let := hasUniqueDivOfIsometryEquiv B B' f
  have hf : f.symm.symm = f := DFunLike.ext _ _ fun _ ↦ rfl
  simp only [formalVertexAxiomsEquiv, FormalVertexAxioms.Equiv.symm_ofHom, hf]

/-- The identity isometry induces the identity vertex algebra equivalence. -/
@[simp]
theorem formalVertexAxiomsEquiv_refl :
    formalVertexAxiomsEquiv B B hB (.refl B) =
      FormalVertexAxioms.Equiv.refl (formalVertexAxioms B hB) := by
  apply FormalVertexAxioms.Equiv.toHom_injective
  simp only [toHom_formalVertexAxiomsEquiv, FormalVertexAxioms.Equiv.toHom_refl]
  exact formalVertexAxiomsHom_id B hB

/-- Composing isometries composes the induced vertex algebra equivalences. -/
theorem formalVertexAxiomsEquiv_trans {H'' : Type*} [AddCommGroup H''] [Module R H'']
    (B'' : LinearMap.BilinForm R H'') (f : B.IsometryEquiv B') (g : B'.IsometryEquiv B'') :
    let := hasUniqueDivOfIsometryEquiv B B' f
    let := hasUniqueDivOfIsometryEquiv B' B'' g
    (formalVertexAxiomsEquiv B B' hB f).trans
        (formalVertexAxiomsEquiv B' B'' (f.isSymm_iff.mpr hB) g) =
      formalVertexAxiomsEquiv B B'' hB (f.trans g) := by
  let := hasUniqueDivOfIsometryEquiv B B' f
  let := hasUniqueDivOfIsometryEquiv B' B'' g
  apply FormalVertexAxioms.Equiv.toHom_injective
  simp only [FormalVertexAxioms.Equiv.toHom_trans, toHom_formalVertexAxiomsEquiv]
  exact formalVertexAxiomsHom_comp B B' hB (f.isSymm_iff.mpr hB) B''
    (g.isSymm_iff.mpr (f.isSymm_iff.mpr hB)) f.toIsometry g.toIsometry

end TauCeti.HeisenbergFockSpace
