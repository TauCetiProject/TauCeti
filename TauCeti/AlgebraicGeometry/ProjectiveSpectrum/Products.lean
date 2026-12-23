/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Segre
import TauCeti.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite products of projective embeddings

Iterating the Segre closed immersion embeds a finite product of schemes with polynomial
projective embeddings into a polynomial projective spectrum over the same coefficient ring.
The empty product is the affine base, represented by the projective spectrum on one coordinate.

The construction retains the closed embedding and its compatibility with the coefficient
morphism, so the product can be used as a projective ambient scheme in the graph construction
of Chow's lemma.

Over a base scheme `S`, the polynomial projective space `ℙ^σ_S` is the base change
`Proj ℤ[σ] ×_ℤ S`. Base changing the Segre embedding over `ℤ` along `S ⟶ Spec ℤ`, which preserves
products, embeds a finite product over `S` of closed subschemes of such spaces into one of them.
Both statements come from one closure argument over a family of ambient objects.

## Main results

* `AlgebraicGeometry.Proj.exists_isClosedImmersion_finite_product`: finite products over
  `Spec R` of closed subschemes of polynomial projective spaces `Proj R[σ]`.
* `TauCeti.AlgebraicGeometry.exists_isClosedImmersion_pullback_finite_product`: finite products
  over `S` of closed subschemes of polynomial projective spaces `ℙ^σ_S`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An object of `Over B` has a closed immersion over `B` into a member of the family `A` of
ambient objects indexed by finite coordinate types. -/
private def HasClosedEmbedding {B : Scheme.{u}} (A : Type u → Over B) : ObjectProperty (Over B) :=
  fun X ↦ ∃ (σ : Type u) (_ : Finite σ) (f : X ⟶ A σ), IsClosedImmersion f.left

private instance {B : Scheme.{u}} (A : Type u → Over B) :
    (HasClosedEmbedding A).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨σ, hσ, f, hf⟩ := hX
    refine ⟨σ, hσ, e.inv ≫ f, ?_⟩
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    -- Forgetting `Over` gives the scheme composite required by closed-immersion composition.
    change IsClosedImmersion (e.inv.left ≫ f.left)
    infer_instance

/-- The closure argument behind the finite products of projective embeddings: if the ambient
object on one coordinate is terminal and the product of two ambient objects embeds into the
ambient object on the product coordinates, then every finite product of objects with closed
immersions into ambient objects has a closed immersion into one. -/
private theorem hasClosedEmbedding_finite_product {B : Scheme.{u}} (A : Type u → Over B)
    (hA : IsTerminal (A PUnit.{u + 1}))
    (hprod : ∀ σ τ : Type u, ∃ f : A σ ⨯ A τ ⟶ A (σ × τ), IsClosedImmersion f.left)
    {ι : Type*} [Finite ι] (X : ι → Over B) (hX : ∀ i, HasClosedEmbedding A (X i)) :
    HasClosedEmbedding A (∏ᶜ X) := by
  have : (HasClosedEmbedding A).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := ⟨by
    intro X hX
    obtain ⟨t⟩ := (ObjectProperty.limitsOfShape_isEmpty_iff _ _ _).mp hX
    refine ⟨PUnit.{u + 1}, inferInstance, (t.uniqueUpToIso hA).hom, ?_⟩
    have : IsIso (t.uniqueUpToIso hA).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (t.uniqueUpToIso hA).hom))
    infer_instance⟩
  have hprod' (X Y : Over B) (hX : HasClosedEmbedding A X) (hY : HasClosedEmbedding A Y) :
      HasClosedEmbedding A (X ⨯ Y) := by
    obtain ⟨σ, hσ, f, hf⟩ := hX
    obtain ⟨τ, hτ, g, hg⟩ := hY
    obtain ⟨s, hs⟩ := hprod σ τ
    -- Instance search does not reach composition stability through `IsMultiplicative` here.
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : IsClosedImmersion (prod.map f g).left :=
      MorphismProperty.prod_map_left (P := @IsClosedImmersion) f g hf hg
    refine ⟨σ × τ, inferInstance, prod.map f g ≫ s, ?_⟩
    -- The composition instance applies to the product embedding and `s` as scheme maps.
    change IsClosedImmersion ((prod.map f g).left ≫ s.left)
    infer_instance
  have : (HasClosedEmbedding A).IsClosedUnderBinaryProducts := by
    refine .mk' ?_
    rintro _ ⟨F, hF⟩
    exact (HasClosedEmbedding A).prop_of_iso (HasLimit.isoOfNatIso (diagramIsoPair F)).symm
      (hprod' _ _ (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩))
  have : (HasClosedEmbedding A).IsClosedUnderFiniteProducts := .mk'
  exact (HasClosedEmbedding A).prop_product hX

namespace Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

private noncomputable def segreOver (σ τ : Type u) :
    (Over.mk (toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)) ⨯
      Over.mk (toSpecCoeff (MvPolynomial.homogeneousSubmodule τ R)) : Over (Spec (.of R))) ⟶
      Over.mk (toSpecCoeff (MvPolynomial.homogeneousSubmodule (σ × τ) R)) :=
  Over.homMk ((Over.prodLeftIsoPullback _ _).hom ≫ segre (σ := σ) (τ := τ) R) (by
    simp only [Over.mk_hom, Category.assoc, segre_toSpecCoeff]
    exact (Over.prodLeftIsoPullback_hom_fst_assoc _ _ _).trans (Over.w prod.fst))

private theorem segreOver_left (σ τ : Type u) :
    (segreOver R σ τ).left = (Over.prodLeftIsoPullback _ _).hom ≫
      segre (σ := σ) (τ := τ) R := rfl

private instance isClosedImmersion_segreOver (σ τ : Type u) :
    IsClosedImmersion (segreOver R σ τ).left := by
  rw [segreOver_left]
  infer_instance

/-- A finite product of schemes admitting finite polynomial projective embeddings admits such
an embedding over the same coefficient ring. -/
theorem exists_isClosedImmersion_finite_product {ι : Type*} [Finite ι]
    (X : ι → Over (Spec (.of R)))
    (hX : ∀ i, ∃ (σ : Type u) (_ : Finite σ)
      (f : X i ⟶ Over.mk (toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))),
      IsClosedImmersion f.left) :
    ∃ (σ : Type u) (_ : Finite σ)
      (f : (∏ᶜ X) ⟶ Over.mk (toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R))),
      IsClosedImmersion f.left :=
  hasClosedEmbedding_finite_product
    (fun σ ↦ Over.mk (toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)))
    (Over.mkIdTerminal.ofIso
      (Over.isoMk (asIso (toSpecCoeff (MvPolynomial.homogeneousSubmodule PUnit.{u + 1} R)))
        (by rfl)).symm)
    (fun σ τ ↦ ⟨segreOver R σ τ, inferInstance⟩) X hX

end Proj

end AlgebraicGeometry

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry

/-- A finite product over `S` of `S`-schemes with closed immersions over `S` into polynomial
projective spaces `ℙ^σ_S = Proj ℤ[σ] ×_ℤ S` has a closed immersion over `S` into such a projective
space. The Segre embedding over `ℤ` is base changed along `S ⟶ Spec ℤ`, which preserves
products. -/
theorem exists_isClosedImmersion_pullback_finite_product {S : Scheme.{u}} {ι : Type*} [Finite ι]
    (X : ι → Over S)
    (hX : ∀ i, ∃ (σ : Type u) (_ : Finite σ)
      (e : X i ⟶ (Over.pullback (specULiftZIsTerminal.from S)).obj
        (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ))))),
      IsClosedImmersion e.left) :
    ∃ (τ : Type u) (_ : Finite τ)
      (e : ∏ᶜ X ⟶ (Over.pullback (specULiftZIsTerminal.from S)).obj
        (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ))))),
      IsClosedImmersion e.left := by
  let t := specULiftZIsTerminal.from S
  let P (σ : Type u) : Over (Spec (.of (ULift.{u} ℤ))) :=
    Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
  refine hasClosedEmbedding_finite_product (fun σ ↦ (Over.pullback t).obj (P σ)) ?_ ?_ X hX
  · have : IsIso ((Over.pullback t).obj (P PUnit.{u + 1})).hom :=
      inferInstanceAs (IsIso (pullback.snd
        (Proj.toSpecCoeff (homogeneousSubmodule PUnit.{u + 1} (ULift.{u} ℤ))) t))
    exact Over.mkIdTerminal.ofIso
      (Over.isoMk (asIso ((Over.pullback t).obj (P PUnit.{u + 1})).hom) (by simp)).symm
  · intro σ τ
    have : IsIso (PreservesLimitPair.iso (Over.pullback t) (P σ) (P τ)).inv.left :=
      inferInstanceAs (IsIso ((Over.forget _).map
        (PreservesLimitPair.iso (Over.pullback t) (P σ) (P τ)).inv))
    have : IsClosedImmersion ((Over.pullback t).map (Proj.segreOver (ULift.{u} ℤ) σ τ)).left :=
      MorphismProperty.overPullbackMap (P := @IsClosedImmersion) t _ inferInstance
    refine ⟨(PreservesLimitPair.iso (Over.pullback t) (P σ) (P τ)).inv ≫
      (Over.pullback t).map (Proj.segreOver (ULift.{u} ℤ) σ τ), ?_⟩
    -- The composition instance applies to the underlying scheme morphisms.
    change IsClosedImmersion (_ ≫ ((Over.pullback t).map (Proj.segreOver _ σ τ)).left)
    infer_instance

end TauCeti.AlgebraicGeometry
