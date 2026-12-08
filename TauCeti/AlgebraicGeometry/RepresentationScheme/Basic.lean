/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.RepresentationAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Limits.Affine.SpecIndexedTensorProduct
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Affine representation schemes

The spectrum of the representation algebra represents homomorphisms of the presented
group into the points of an affine group scheme. Evaluating the generators identifies
this scheme with a closed subscheme of the product of copies of the affine group scheme.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite WithConv
open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti
namespace AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
variable {ι : Type u} (rels : Set (FreeGroup ι))

/-- The affine scheme over `Spec R` defined by the relators on the generator images. -/
abbrev representationScheme : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (RepresentationAlgebra R A rels)))

namespace RepresentationScheme

variable {A rels}
variable {B B' : CommAlgCat.{u} R}

/-- The points of the representation scheme are the group homomorphisms into the
points of the target affine group. -/
def pointsEquiv [Finite ι] :
    ((algSpec (CommRingCat.of R)).obj (op B) ⟶ representationScheme (R := R) A rels) ≃
      (PresentedGroup rels →* WithConv (A →ₐ[R] B)) :=
  (algSpecHomEquivAlgHom (R := CommRingCat.of R)
    (CommAlgCat.of R (RepresentationAlgebra R A rels)) B).trans
      (RepresentationAlgebra.pointsEquiv (R := R) (A := A) (rels := rels) (B := B))

/-- The point correspondence commutes with homomorphisms of value algebras. -/
@[simp]
theorem pointsEquiv_map_comp [Finite ι] (f : B ⟶ B')
    (p : (algSpec (CommRingCat.of R)).obj (op B) ⟶ representationScheme (R := R) A rels) :
    pointsEquiv ((algSpec (CommRingCat.of R)).map f.op ≫ p) =
      (AlgHom.mapValue f.hom).comp (pointsEquiv p) := by
  simp only [pointsEquiv, Equiv.trans_apply, RepresentationAlgebra.pointsEquiv_apply]
  rw [algSpecHomEquivAlgHom_map_comp (R := CommRingCat.of R)
    (A := CommAlgCat.of R (RepresentationAlgebra R A rels)) f p]
  exact RepresentationAlgebra.specialize_comp _ _

variable (A rels)

/-- Evaluation on all the generators, with the ambient product presented as the
spectrum of the indexed tensor product. -/
def generatorEval :
    representationScheme (R := R) A rels ⟶
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (⨂[R] _ : ι, A))) :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom
    (RepresentationAlgebra.quotient (R := R) (A := A) (rels := rels))).op

/-- Generator evaluation is a closed immersion into the spectrum of the tensor product. -/
instance : IsClosedImmersion (generatorEval (R := R) A rels).left := by
  rw [generatorEval, algSpec_map_left]
  exact IsClosedImmersion.spec_of_surjective _ RepresentationAlgebra.quotient_surjective

/-- The free presentation has representation scheme the product of one copy of the
target group for each generator. -/
def freeIsoProduct [Finite ι] :
    representationScheme (R := R) A (∅ : Set (FreeGroup ι)) ≅
      ∏ᶜ fun _ : ι ↦ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) := by
  classical
  exact (algSpec (CommRingCat.of R)).mapIso
      (CommAlgCat.isoMk (RepresentationAlgebra.freeAlgEquiv (R := R) (A := A)).symm).op ≪≫
    algSpecTensorIsoProduct (CommRingCat.of R) (fun _ : ι ↦ CommAlgCat.of R A)

variable {A rels}
variable {κ : Type u} {rels' : Set (FreeGroup κ)}

/-- Precomposition with a group homomorphism induces a morphism of representation schemes. -/
def mapGroup [Finite ι] (φ : PresentedGroup rels →* PresentedGroup rels') :
    representationScheme (R := R) A rels' ⟶ representationScheme (R := R) A rels :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom
    (RepresentationAlgebra.mapGroup (R := R) (A := A) φ)).op

/-- On scheme points the group map gives the original representation precomposed with
the group homomorphism. -/
@[simp]
theorem pointsEquiv_comp_mapGroup [Finite ι] [Finite κ]
    (p : (algSpec (CommRingCat.of R)).obj (op B) ⟶ representationScheme (R := R) A rels')
    (φ : PresentedGroup rels →* PresentedGroup rels') :
    pointsEquiv (p ≫ mapGroup (R := R) (A := A) φ) = (pointsEquiv p).comp φ := by
  simp only [pointsEquiv, Equiv.trans_apply, RepresentationAlgebra.pointsEquiv_apply, mapGroup]
  rw [algSpecHomEquivAlgHom_comp (R := CommRingCat.of R)
    (CommAlgCat.ofHom (RepresentationAlgebra.mapGroup (R := R) (A := A) φ)) p]
  exact RepresentationAlgebra.specialize_mapGroup _ _

/-- For a surjective group homomorphism the induced morphism is a closed immersion. -/
theorem isClosedImmersion_mapGroup [Finite ι] [Finite κ]
    (φ : PresentedGroup rels →* PresentedGroup rels') (hφ : Function.Surjective φ) :
    IsClosedImmersion (mapGroup (R := R) (A := A) φ).left := by
  rw [mapGroup, algSpec_map_left]
  exact IsClosedImmersion.spec_of_surjective _
    (RepresentationAlgebra.mapGroup_surjective (R := R) (A := A) φ hφ)

end RepresentationScheme
end AlgebraicGeometry
end TauCeti
