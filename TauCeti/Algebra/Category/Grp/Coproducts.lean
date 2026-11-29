/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Preadditive.LiftToFinset

/-!
# Coproducts of abelian groups

An element of a coproduct of abelian groups vanishes as soon as all of its projections to the
summands vanish: it already lies in a finite subcoproduct, where the projections are jointly
injective.

Consequently, for a functor `T` into abelian groups that preserves zero morphisms, the comparison
map `∐ T(Mᵢ) ⟶ T(∐ Mᵢ)` is a monomorphism. Hence `T` preserves the coproduct as soon as this
comparison is an epimorphism.

## Main results

* `TauCeti.AddCommGrpCat.eq_zero_of_forall_sigma_π_apply_eq_zero`: the projections of a coproduct
  of abelian groups are jointly injective.
* `TauCeti.AddCommGrpCat.mono_sigmaComparison`: the coproduct comparison of a functor into abelian
  groups preserving zero morphisms is a monomorphism.
-/

public section

open CategoryTheory Limits
open CategoryTheory.Limits.CoproductsFromFiniteFiltered

universe w

namespace TauCeti.AddCommGrpCat

variable {ι : Type w}

/-- The projections of a coproduct of abelian groups are jointly injective: an element whose
projections to all summands vanish is zero. -/
theorem eq_zero_of_forall_sigma_π_apply_eq_zero [DecidableEq ι] (A : ι → AddCommGrpCat.{w})
    {z : ↑(∐ A)} (h : ∀ i, Sigma.π A i z = 0) : z = 0 := by
  -- The element `z` comes from a finite subcoproduct.
  obtain ⟨s, t, ht⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget AddCommGrpCat) (isColimitFiniteSubproductsCocone A)) z
  let B := fun a : s ↦ A a.val.as
  let y : ↑(∐ B) := t
  let leg : ∐ B ⟶ ∐ A := (finiteSubcoproductsCocone A).ι.app s
  have hy : leg y = z := ht
  have hleg : leg = ∑ a ∈ s.attach, Sigma.π B a ≫ Sigma.ι A a.val.as :=
    finiteSubcoproductsCocone_ι_app_eq_sum A s
  have hcoord (a : s) : Sigma.π B a y = 0 := by
    have hπ : leg ≫ Sigma.π A a.val.as = Sigma.π B a := by
      rw [hleg, Preadditive.sum_comp, Finset.sum_eq_single a]
      · simp only [Category.assoc, Sigma.ι_π, ↓reduceDIte, eqToHom_refl]
        exact Category.comp_id _
      · intro b _ hba
        rw [Category.assoc, Sigma.ι_π_of_ne _ (fun he ↦ hba (Subtype.ext (Discrete.ext he))),
          comp_zero]
      · simp
    rw [← hπ, AddCommGrpCat.comp_apply, hy, h]
  rw [← hy, hleg]
  refine Finset.sum_induction _ (fun g : ∐ B ⟶ ∐ A ↦ g y = 0)
    (fun g g' hg hg' ↦ by rw [AddCommGrpCat.hom_add_apply, hg, hg', add_zero]) (by simp)
    fun a _ ↦ ?_
  rw [AddCommGrpCat.comp_apply, hcoord, map_zero]

/-- For a functor into abelian groups that preserves zero morphisms, the comparison map from the
coproduct of the images to the image of a coproduct is a monomorphism. -/
instance mono_sigmaComparison {A : Type*} [Category* A] [HasZeroMorphisms A]
    (T : A ⥤ AddCommGrpCat.{w}) [T.PreservesZeroMorphisms] (M : ι → A) [HasCoproduct M] :
    Mono (sigmaComparison T M) := by
  classical
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro z hz
  refine eq_zero_of_forall_sigma_π_apply_eq_zero _ fun i ↦ ?_
  have hπ : sigmaComparison T M ≫ T.map (Sigma.π M i) = Sigma.π _ i := by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    rw [ι_comp_sigmaComparison_assoc, ← T.map_comp, Sigma.ι_π, Sigma.ι_π]
    split
    · subst j
      simp
    · simp
  rw [← hπ, AddCommGrpCat.comp_apply, hz, map_zero]

end TauCeti.AddCommGrpCat
