/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
public import TauCeti.CategoryTheory.Exact.Product

import TauCeti.RingTheory.Patching.Projective

/-!
# Finitely generated projective modules over a product of rings

A finitely generated projective module `P` over a product `R × S` of possibly noncommutative rings
is the same as a pair of finitely generated projective modules, one over `R` and one over `S`: the
pair of its extensions of scalars `R ⊗ P` and `S ⊗ P` along the two projections. This file states
this as an equivalence of categories, and as an exact equivalence, where the pairs carry the
componentwise exact structure. It is the input for the product formula for the K-theory of rings.

The product `R × S` is the fibre product of `R` and `S` over the zero ring, over which every module
is zero, so that there is no gluing condition. The proofs are therefore Milnor's patching theorem
for this square, in the module-level form of `TauCeti/RingTheory/Patching/Projective.lean`.

## Main definitions

* `TauCeti.FiniteProjectiveModules.prodFunctor R S`: the functor `P ↦ (R ⊗ P, S ⊗ P)`.
* `TauCeti.FiniteProjectiveModules.prodExactEquiv R S`: the exact equivalence it forms.

## Main results

* `TauCeti.FiniteProjectiveModules.isEquivalence_prodFunctor`: the functor is an equivalence.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2
  (projective modules over a fibre product of rings).
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, for modules
  over a product of rings.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FiniteProjectiveModules

variable (R S : Type u) [Ring R] [Ring S]

/-! ### The product as a fibre product over the zero ring -/

/-- The homomorphism from a ring to the zero ring. -/
private abbrev toPUnit : R →+* PUnit.{u + 1} := RingHom.smulOneHom

private theorem toPUnit_comp_fst :
    (toPUnit R).comp (RingHom.fst R S) = (toPUnit S).comp (RingHom.snd R S) :=
  RingHom.ext fun _ ↦ Subsingleton.elim _ _

private theorem existsUnique_fst_eq_and_snd_eq (r : R) (s : S) :
    ∃! d : R × S, RingHom.fst R S d = r ∧ RingHom.snd R S d = s :=
  ⟨(r, s), ⟨rfl, rfl⟩, fun _ h ↦ Prod.ext h.1 h.2⟩

private instance (P : Type u) [AddCommGroup P] [Module R P] :
    Subsingleton (BalancedExtension (toPUnit R) P) :=
  Module.subsingleton PUnit.{u + 1} _

/-! ### The equivalence -/

/-- **Extension of scalars along the two projections of `R × S`.** The functor sending a finitely
generated projective `R × S`-module `P` to the pair of its extensions of scalars `R ⊗ P` and
`S ⊗ P`. -/
abbrev prodFunctor : (finiteProjectiveModules (R × S)).FullSubcategory ⥤
    (finiteProjectiveModules R).FullSubcategory × (finiteProjectiveModules S).FullSubcategory :=
  (RingHom.fst R S).finiteProjectiveModulesExtendScalars.prod'
    (RingHom.snd R S).finiteProjectiveModulesExtendScalars

variable {R S} in
/-- A map of finitely generated projective `R × S`-modules is determined by a pair of maps of the
extensions to `R` and `S`, and every pair occurs. -/
private theorem existsUnique_map_eq {P Q : (finiteProjectiveModules (R × S)).FullSubcategory}
    (g₁ : BalancedExtension (RingHom.fst R S) P.obj →ₗ[R] BalancedExtension (RingHom.fst R S) Q.obj)
    (g₂ : BalancedExtension (RingHom.snd R S) P.obj →ₗ[S]
      BalancedExtension (RingHom.snd R S) Q.obj) :
    ∃! g : P.obj →ₗ[R × S] Q.obj,
      BalancedExtension.map (RingHom.fst R S) g = g₁ ∧
        BalancedExtension.map (RingHom.snd R S) g = g₂ :=
  BalancedExtension.existsUnique_map_eq_and_map_eq (toPUnit_comp_fst R S)
    (fun r s _ ↦ existsUnique_fst_eq_and_snd_eq R S r s) g₁ g₂ fun _ ↦ Subsingleton.elim _ _

-- In the next three instances, the module underlying the extension of `P` along a projection `f` is
-- `BalancedExtension f P.obj` by definition, which is
-- `RingHom.finiteProjectiveModulesExtendScalars_obj_obj`. So a linear map underlying a morphism of
-- extensions is a map between these modules, and conversely.
instance faithful_prodFunctor : (prodFunctor R S).Faithful where
  map_injective {P Q} φ ψ h := by
    have h₁ := congr($(congrArg Prod.fst h).hom.hom)
    have h₂ := congr($(congrArg Prod.snd h).hom.hom)
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      ((existsUnique_map_eq _ _).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩))
    · exact (RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom _ ψ).symm.trans
        (h₁.symm.trans (RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom _ φ))
    · exact (RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom _ ψ).symm.trans
        (h₂.symm.trans (RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom _ φ))

instance full_prodFunctor : (prodFunctor R S).Full where
  map_surjective {P Q} φ := by
    -- The linear maps underlying `φ` go between the modules `BalancedExtension _ _.obj`, see above.
    obtain ⟨g, ⟨h₁, h₂⟩, -⟩ := existsUnique_map_eq (P := P) (Q := Q) φ.1.hom.hom φ.2.hom.hom
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), Prod.ext
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        ((RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom _ _).trans h₁)))
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        ((RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom _ _).trans h₂)))⟩

instance essSurj_prodFunctor : (prodFunctor R S).EssSurj where
  mem_essImage X := by
    -- Over the zero ring both extensions are zero, so the pair has exactly one gluing isomorphism.
    let α : BalancedExtension (toPUnit R) X.1.obj ≃ₗ[PUnit.{u + 1}]
      BalancedExtension (toPUnit S) X.2.obj := 0
    have hD (r : R) (s : S) (_ : toPUnit R r = toPUnit S s) :=
      existsUnique_fst_eq_and_snd_eq R S r s
    have hπ := Or.inl (b := Function.Surjective (toPUnit S))
      (Function.surjective_to_subsingleton (toPUnit R))
    -- The comparison maps start at `BalancedExtension _ (PatchedModule _ _)`, the module underlying
    -- the extension of the patched module, see above.
    exact ⟨⟨ModuleCat.of _ (PatchedModule (toPUnit_comp_fst R S) α.toLinearMap),
      finiteProjectiveModules_iff.2 ⟨finite_patchedModule _ α hD hπ,
        projective_patchedModule _ α hD hπ⟩⟩,
      ⟨Iso.prod (ObjectProperty.isoMk _ (PatchedModule.compareFstEquiv _ α hD hπ).toModuleIso)
        (ObjectProperty.isoMk _ (PatchedModule.compareSndEquiv _ α hD hπ).toModuleIso)⟩⟩

/-- **Finitely generated projective modules over a product of rings** are pairs of finitely
generated projective modules over the factors. -/
instance isEquivalence_prodFunctor : (prodFunctor R S).IsEquivalence where

/-- **The exact equivalence of finitely generated projective `R × S`-modules with pairs** of
finitely generated projective modules over `R` and over `S`, with the componentwise exact
structure. Its functor is `P ↦ (R ⊗ P, S ⊗ P)`. -/
def prodExactEquiv : ExactEquiv (finiteProjectiveModulesExactStructure (R × S))
    ((finiteProjectiveModulesExactStructure R).prod (finiteProjectiveModulesExactStructure S)) :=
  -- The functor of `(prodFunctor R S).asEquivalence` is `prodFunctor R S` by definition, which is
  -- `Functor.asEquivalence_functor`. It gives the additivity and the exactness of the functor.
  haveI : (prodFunctor R S).asEquivalence.functor.Additive :=
    inferInstanceAs (prodFunctor R S).Additive
  { equiv := (prodFunctor R S).asEquivalence
    isConflationExact :=
      (RingHom.fst R S).isConflationExact_finiteProjectiveModulesExtendScalars.prod'
        (RingHom.snd R S).isConflationExact_finiteProjectiveModulesExtendScalars
    inverse_isConflationExact := by
      -- All three exact structures are split, and additive functors preserve split sequences.
      rw [finiteProjectiveModulesExactStructure_eq_split,
        finiteProjectiveModulesExactStructure_eq_split,
        finiteProjectiveModulesExactStructure_eq_split, ExactStructure.split_prod_split]
      exact ExactStructure.isConflationExact_split _ }

/-- The equivalence underlying `FiniteProjectiveModules.prodExactEquiv` is that of
`FiniteProjectiveModules.prodFunctor`. -/
@[simp]
theorem prodExactEquiv_equiv : (prodExactEquiv R S).equiv = (prodFunctor R S).asEquivalence :=
  (rfl)

end TauCeti.FiniteProjectiveModules
