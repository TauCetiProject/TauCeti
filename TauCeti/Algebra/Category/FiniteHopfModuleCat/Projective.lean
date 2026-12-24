/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Abelian
public import Mathlib.Algebra.Module.Projective

/-!
# Enough projectives for finite-dimensional modules over a finite-dimensional algebra

Let `H` be an algebra over a field `k` that is finite-dimensional over `k`. A finite-dimensional
`H`-module `M` is finitely generated over `H`, so it is a quotient of a finite free module
`Hⁿ`, which is again finite-dimensional over `k`. A free module bundled in
`FiniteHopfModuleCat k H` is a projective object
(`TauCeti.FiniteHopfModuleCat.projective_ofShrink_of_projective`): epimorphisms of
`FiniteHopfModuleCat k H` are surjective (`TauCeti.FiniteHopfModuleCat.epi_iff_surjective`), and
a projective module lifts along surjections. Hence `FiniteHopfModuleCat k H` has enough
projectives (`TauCeti.FiniteHopfModuleCat.enoughProjectives`), with the explicit projective
presentation `TauCeti.FiniteHopfModuleCat.freePresentation`.

No Hopf structure is used, only the algebra structure, as for the abelian structure of
`FiniteHopfModuleCat k H`.
-/

public section

open CategoryTheory

namespace TauCeti

namespace FiniteHopfModuleCat

universe u v w

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]

/-- A finite-dimensional module that is projective over `H`, bundled in
`FiniteHopfModuleCat k H`, is a projective object. -/
theorem projective_ofShrink_of_projective (V : Type w) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [Module.Finite k V] [Module.Projective H V] :
    Projective (ofShrink k H V) where
  factors {A B} g e he := by
    have hsurj := (epi_iff_surjective e).1 he
    obtain ⟨h, hh⟩ := Module.projective_lifting_property e.hom.hom
      (g.hom.hom ∘ₗ (ofShrinkEquiv k H V).symm.toLinearMap) hsurj
    refine ⟨ObjectProperty.homMk
      (ModuleCat.ofHom (h ∘ₗ (ofShrinkEquiv k H V).toLinearMap)), ?_⟩
    ext x
    have := congrArg (fun φ : V →ₗ[H] B ↦ φ (ofShrinkEquiv k H V x)) hh
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at this
    exact this

variable (k H) [Module.Finite k H]

/-- The projective presentation of a finite-dimensional module `M` by a finite free module `Hⁿ`,
for a finite generating family of `M` over `H`. -/
noncomputable def freePresentation (M : FiniteHopfModuleCat k H) : ProjectivePresentation M :=
  have : Module.Finite H M := Module.Finite.of_restrictScalars_finite k H M
  let n := (Module.Finite.exists_fin' H M).choose
  let f := (Module.Finite.exists_fin' H M).choose_spec.choose
  have hf : Function.Surjective f := (Module.Finite.exists_fin' H M).choose_spec.choose_spec
  { p := ofShrink k H (Fin n → H)
    projective := projective_ofShrink_of_projective (Fin n → H)
    f := ObjectProperty.homMk
      (ModuleCat.ofHom (f ∘ₗ (ofShrinkEquiv k H (Fin n → H)).toLinearMap))
    epi := (epi_iff_surjective _).2 (hf.comp (ofShrinkEquiv k H (Fin n → H)).surjective) }

/-- Finite-dimensional modules over a finite-dimensional algebra have enough projectives. -/
instance enoughProjectives : EnoughProjectives (FiniteHopfModuleCat k H) where
  presentation M := ⟨freePresentation k H M⟩

end FiniteHopfModuleCat

end TauCeti
