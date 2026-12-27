/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal

/-!
# Reconstruction carries the standard fusion basis to the given one

Let `S` be a split simple family with a fusion basis `φ`, and let `P` be the F-symbols of `φ`. The
reconstruction functor from the model of `P` is a linear monoidal equivalence that sends `simple a`
to an object isomorphic to `S a`. This file shows that it also carries the standard fusion basis of
the model to `φ`.

## Main results

* `TauCeti.FusionBasis.congrIso_map_reconstructionFunctor`: the reconstruction functor carries the
  standard fusion basis to `φ`.
* `TauCeti.FusionBasis.exists_equivalence_map_standardFusionBasis`: every fusion basis of a split
  simple family is the image of a standard one under a linear monoidal equivalence.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w z

namespace TauCeti.FusionBasis

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- **The reconstruction functor carries the standard fusion basis to the given one.** Let `S` be a
split simple family with a fusion basis `φ`. Along the isomorphisms
`TauCeti.FSymbols.Reconstruction.simpleIso` of the images of the simple objects with the members of
`S`, the image of the standard fusion basis under the reconstruction functor, with the monoidal
structure extracted from `φ`, is `φ`. -/
theorem congrIso_map_reconstructionFunctor {S : ι → C} (φ : FusionBasis R S N)
    (hS : IsSplitSimpleFamily R S) :
    letI := FSymbols.Reconstruction.extractedMonoidal S φ hS
    haveI : (FSymbols.Reconstruction.functor (φ.fSymbols hS).toPreFSymbols S).IsEquivalence :=
      (FSymbols.Reconstruction.equivalence
        (φ.fSymbols hS).toPreFSymbols S hS).isEquivalence_functor
    ((φ.fSymbols hS).standardFusionBasis.map
        (FSymbols.Reconstruction.functor (φ.fSymbols hS).toPreFSymbols S)).congrIso
      (FSymbols.Reconstruction.simpleIso _ S) = φ := by
  let F := FSymbols.Reconstruction.functor (φ.fSymbols hS).toPreFSymbols S
  let : F.Monoidal := FSymbols.Reconstruction.extractedMonoidal S φ hS
  have : F.IsEquivalence :=
    (FSymbols.Reconstruction.equivalence (φ.fSymbols hS).toPreFSymbols S hS).isEquivalence_functor
  -- `F` abbreviates the reconstruction functor, so the lemmas about that functor apply to it.
  change ((φ.fSymbols hS).standardFusionBasis.map F).congrIso _ = φ
  refine FusionBasis.ext (Iso.ext ?_)
    (funext fun a ↦ funext fun b ↦ funext fun c ↦ Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · have h := FSymbols.Reconstruction.extractedMonoidal_ε S φ hS
    simp only [congrIso_unitIso, Iso.trans_hom, map_unitIso_hom,
      FSymbols.standardFusionBasis_unitIso, Iso.refl_hom, F.map_id, Category.comp_id]
    refine (congrArg (· ≫ _) h).trans ?_
    rw [FSymbols.Reconstruction.simpleIso_hom]
    exact FSymbols.Reconstruction.unitComparisonIso_hom_comp_proj _ S φ
  · have h := FSymbols.Reconstruction.extractedMonoidal_μ S φ hS
      (FSymbols.Model.simple _ a) (FSymbols.Model.simple _ b)
    have h' := FSymbols.Reconstruction.tensorator_comp_simpleTensorBasis
      (φ.fSymbols hS).toPreFSymbols S φ a b c i
    rw [congrIso_basis, map_basis, FSymbols.standardFusionBasis_basis, Category.assoc]
    refine (congrArg (fun x ↦ _ ≫ x ≫ _) h).trans ?_
    refine (congrArg (_ ≫ ·) h').trans ?_
    rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp]

/-- **Every fusion basis with F-symbols `P` is the image of the standard one.** Let `S` be a split
simple family with a fusion basis `φ` whose F-symbols are `P`. There is a linear monoidal
equivalence `F` from the model of `P` and isomorphisms `F (simple a) ≅ S a` that carry the image of
the standard fusion basis of the model to `φ`. The proof takes the reconstruction functor
(`TauCeti.FusionBasis.congrIso_map_reconstructionFunctor`). -/
theorem exists_equivalence_map_standardFusionBasis {S : ι → C} (φ : FusionBasis R S N)
    (hS : IsSplitSimpleFamily R S) {P : FSymbols R N} (h : φ.fSymbols hS = P) :
    ∃ (F : FSymbols.Model P.toPreFSymbols ⥤ C) (_ : F.Monoidal) (_ : F.IsEquivalence)
      (_ : F.Additive) (_ : F.Linear R)
      (e : ∀ a, F.obj (FSymbols.Model.simple P.toPreFSymbols a) ≅ S a),
        (P.standardFusionBasis.map F).congrIso e = φ := by
  subst h
  exact ⟨FSymbols.Reconstruction.functor (φ.fSymbols hS).toPreFSymbols S,
    FSymbols.Reconstruction.extractedMonoidal S φ hS,
    (FSymbols.Reconstruction.equivalence (φ.fSymbols hS).toPreFSymbols S hS).isEquivalence_functor,
    inferInstance, inferInstance, FSymbols.Reconstruction.simpleIso _ S,
    φ.congrIso_map_reconstructionFunctor hS⟩

end TauCeti.FusionBasis
