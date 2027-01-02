/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic

/-!
# Chains of modifications with an extension of the last bundle

Let `g : Y ⟶ X` be a morphism of schemes, for instance an infinitesimal thickening. To extend a
chain of modifications `E₀ ⤳ ⋯ ⤳ E_k` from `Y` to `X` with a prescribed last bundle, one starts from
the chain on `Y` and a vector bundle `B` on `X` with an isomorphism `E_k ≅ g^* B`. Such data are the
objects of the category `TauCeti.AlgebraicGeometry.ModificationChain.LastBundleExtension`. The
functor `TauCeti.AlgebraicGeometry.ModificationChain.pullbackWithLast` sends a chain on `X` to its
pullback and its last bundle, so that its fibres are the extensions of a chain with fixed last
bundle.

If `X` is the product of a curve with a test scheme and the prescribed last bundle is trivialized,
which in general is possible only locally, the extensions of a chain with this last bundle are
deformations of a point of an iterated Beilinson--Drinfeld Grassmannian.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.LastBundleExtension`: chains on `Y` with an extension
  of the last bundle to `X`;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullbackWithLast`: the pullback of a chain together
  with its last bundle.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 2.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {X Y : Scheme.{u}} {n k : ℕ} {U : Fin k → X.Opens} {V : Fin k → Y.Opens}

variable (n V) in
/-- The category of chains of modifications on `Y` with an extension of the last bundle along
`g : Y ⟶ X`: an object is a chain `C` on `Y`, a vector bundle `B` on `X` and an isomorphism from the
last bundle of `C` to `g^* B`. -/
abbrev LastBundleExtension (g : Y ⟶ X) :=
  CategoricalPullback (bundleFunctor n V (Fin.last k) ⋙ FixedRank.toFiniteLocallyFree Y n)
    (FiniteLocallyFreeSheaf.pullback g)

variable (g : Y ⟶ X) (h : ∀ j, V j ≤ g ⁻¹ᵁ U j)

/-- The functor sending a chain of modifications on `X` to its pullback along `g : Y ⟶ X` and its
last bundle. -/
-- Exposed, since the components of its values are used as chains and bundles in other files.
@[expose]
def pullbackWithLast : ModificationChain n U ⥤ LastBundleExtension n V g :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    { fst := pullback g h
      snd := bundleFunctor n U (Fin.last k) ⋙ FixedRank.toFiniteLocallyFree X n
      -- The last bundle of the pullback of a chain is the pullback of its last bundle, by
      -- definition.
      iso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm }

@[simp] theorem pullbackWithLast_obj_fst (C : ModificationChain n U) :
    ((pullbackWithLast g h).obj C).fst = (pullback g h).obj C := (rfl)

@[simp] theorem pullbackWithLast_obj_snd (C : ModificationChain n U) :
    ((pullbackWithLast g h).obj C).snd = (C.bundle (Fin.last k)).obj := (rfl)

@[simp] theorem pullbackWithLast_obj_iso (C : ModificationChain n U) :
    ((pullbackWithLast g h).obj C).iso =
      Iso.refl ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (Fin.last k)).obj) := (rfl)

@[simp] theorem pullbackWithLast_map_fst {C D : ModificationChain n U} (φ : C ⟶ D) :
    ((pullbackWithLast g h).map φ).fst = (pullback g h).map φ := (rfl)

@[simp] theorem pullbackWithLast_map_snd {C D : ModificationChain n U} (φ : C ⟶ D) :
    ((pullbackWithLast g h).map φ).snd = φ.app (Fin.last k) := (rfl)

end

end TauCeti.AlgebraicGeometry.ModificationChain
