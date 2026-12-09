/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties

/-!
# Isogenies on the fibres of abelian schemes

A homomorphism of abelian schemes over `S` is an isogeny if and only if each of its residue-field
base changes is an isogeny. The same holds for étale isogenies. These criteria allow one to pass
from multiplication isogenies over fields to multiplication isogenies over a general base.

Properness of the homomorphism lets finiteness be tested on the fibres. Fibrewise surjectivity
then makes it an isogeny by the finite-surjective criterion. For étaleness, formal unramifiedness
is likewise detected on the fibres, and flatness comes from the isogeny criterion.
The residue-fibre rank criterion in `CategoryTheory.Over.Hom` then applies to the isogeny.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} {A B : AbelianScheme S}

/-- A homomorphism of abelian schemes is an isogeny exactly when its base change to each
residue field of the base is an isogeny. -/
theorem isIsogeny_iff_forall_baseChange_fromSpecResidueField (f : A ⟶ B) :
    IsIsogeny f ↔ ∀ s : S, IsIsogeny ((baseChangeFunctor (S.fromSpecResidueField s)).map f) := by
  refine ⟨fun hf s ↦ hf.baseChange (S.fromSpecResidueField s), ?_⟩
  intro h
  have hcomp : IsProper ((toOverHom f).left ≫ B.toOver.hom) := by
    rw [Over.w]
    infer_instance
  have : IsProper (toOverHom f).left := IsProper.of_comp _ B.toOver.hom
  have hf s := (isIsogeny_iff_isFinite_and_surjective _).mp (h s)
  simp only [toOverHom_baseChangeFunctor_map] at hf
  exact (isIsogeny_iff_isFinite_and_surjective f).mpr
    ⟨(toOverHom f).isFinite_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ (hf s).1,
     (toOverHom f).surjective_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ (hf s).2⟩

/-- A homomorphism of abelian schemes is an étale isogeny exactly when its base change to each
residue field of the base is an étale isogeny. -/
theorem isIsogeny_and_etale_iff_forall_baseChange_fromSpecResidueField (f : A ⟶ B) :
    IsIsogeny f ∧ Etale (toOverHom f).left ↔
      ∀ s : S, IsIsogeny ((baseChangeFunctor (S.fromSpecResidueField s)).map f) ∧
        Etale (toOverHom ((baseChangeFunctor (S.fromSpecResidueField s)).map f)).left := by
  simp only [toOverHom_baseChangeFunctor_map]
  constructor
  · rintro ⟨hf, he⟩ s
    have : Flat (toOverHom f).left := hf.flat
    exact ⟨(isIsogeny_iff_forall_baseChange_fromSpecResidueField f).mp hf s,
      (toOverHom f).etale_left_iff_forall_pullback_fromSpecResidueField.mp he s⟩
  · intro h
    have hf := (isIsogeny_iff_forall_baseChange_fromSpecResidueField f).mpr fun s ↦ (h s).1
    have : Flat (toOverHom f).left := hf.flat
    exact ⟨hf,
      (toOverHom f).etale_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ (h s).2⟩

end TauCeti.AlgebraicGeometry.AbelianScheme
