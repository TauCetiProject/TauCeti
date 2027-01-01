/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Graphs and pairs of affine points

In tensor-product coordinates the graph of an affine point is the spectrum of its
evaluation map. In the same way a pair of morphisms `Spec C ⟶ Spec A` and `Spec C ⟶ Spec B` is the
spectrum of `A ⊗[R] B → C`, so it is a closed immersion if the images of `A` and `B` generate `C`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

/-- In tensor-product coordinates, the graph of an affine point is the spectrum of
the ring map `z ⊗ a ↦ z * φ a`. -/
theorem graphSection_specOverMap_comp_pullbackSpecIso_hom
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) :
    graphSection (specOverMap φ) ≫ (pullbackSpecIso R B A).hom =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom) := by
  rw [← Iso.eq_comp_inv]
  refine pullback.hom_ext (f := Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap R A))) ?_ ?_
  · rw [Category.assoc, pullbackSpecIso_inv_fst]
    refine (graphSection_fst (specOverMap φ)).trans ?_
    simp only [Over.mk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id, ← CommRingCat.ofHom_id]
    congr 2
    have h := congrArg (fun f : B →ₐ[R] B ↦ (f : B →+* B))
      (Algebra.TensorProduct.productMap_left (AlgHom.id R B) φ)
    simp only [AlgHom.comp_toRingHom, AlgHom.id_toRingHom] at h
    exact h.symm
  · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine (graphSection_snd (specOverMap φ)).trans ?_
    rw [specOverMap_left]
    congr 2
    have h := congrArg (fun f : A →ₐ[R] B ↦ (f : A →+* B))
      (Algebra.TensorProduct.productMap_right (AlgHom.id R B) φ)
    simp only [AlgHom.comp_toRingHom] at h
    exact h.symm

/-- The morphism `Spec C ⟶ Spec A × Spec B` of two algebra homomorphisms `f : A → C` and
`g : B → C` is a closed immersion if `a ⊗ b ↦ f a * g b` is surjective. -/
theorem isClosedImmersion_lift_algSpec_map {R A B C : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] C)
    (g : B →ₐ[R] C) (h : Function.Surjective (Algebra.TensorProduct.productMap f g)) :
    IsClosedImmersion (CartesianMonoidalCategory.lift
      ((algSpec (.of R)).map (CommAlgCat.ofHom f).op)
      ((algSpec (.of R)).map (CommAlgCat.ofHom g).op)).left := by
  let : (algSpec (.of R)).Braided := braidedAlgSpec
  have hL := Functor.Monoidal.lift_μ (algSpec (.of R)) (CommAlgCat.ofHom f).op
    (CommAlgCat.ofHom g).op
  -- The product in `(CommAlgCat R)ᵒᵖ` is the tensor product, so the pair is `productMap f g`.
  have hp : CartesianMonoidalCategory.lift (CommAlgCat.ofHom f).op (CommAlgCat.ofHom g).op =
      (CommAlgCat.ofHom (Algebra.TensorProduct.productMap f g)).op :=
    Quiver.Hom.unop_inj <| CommAlgCat.hom_ext <|
      (CommAlgCat.lift_unop_hom _ _).trans (Algebra.TensorProduct.ext' fun a b ↦ by simp)
  have : IsClosedImmersion ((algSpec (.of R)).map (CommAlgCat.ofHom
      (Algebra.TensorProduct.productMap f g)).op).left := by
    rw [algSpec_map_left_ofAlgHom]
    exact .spec_of_surjective _ h
  rw [← hp, ← hL, Over.comp_left] at this
  exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ _).1 this

end TauCeti.AlgebraicGeometry
