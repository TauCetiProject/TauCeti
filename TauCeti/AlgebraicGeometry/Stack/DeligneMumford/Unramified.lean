/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.DeligneMumford.Diagonal
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Groupoid.Etale
import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid.Property
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology

/-!
# Deligne-Mumford stacks are the algebraic stacks with unramified diagonal

An algebraic stack `X` is a Deligne-Mumford stack exactly when its diagonal is unramified
(`TauCeti.AlgebraicGeometry.IsDeligneMumford.iff_unramified_diagonal`). The diagonal of a
Deligne-Mumford stack is unramified by
`TauCeti.AlgebraicGeometry.IsDeligneMumford.unramifiedSpace_diagonal`. For the converse, let
`U ⟶ X` be a smooth atlas. The groupoid `U ×_X U` is smooth over `U`, and unramified over `U × U`
since the diagonal of `X` is unramified. So there is an étale slice `W ⟶ U`: the space
`W ×_U (U ×_X U)`, which is the base change of `W ⟶ U ⟶ X` to `U`, is étale and surjective over `U`.
By descent, `W ⟶ X` is an étale atlas.

## Main results

* `TauCeti.AlgebraicGeometry.IsDeligneMumford.of_unramifiedSpace_diagonal`: an algebraic stack with
  unramified diagonal is a Deligne-Mumford stack.
* `TauCeti.AlgebraicGeometry.IsDeligneMumford.iff_unramified_diagonal`: the criterion.

## References

* [Stacks Project, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.IsDeligneMumford

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids.Hom

universe u

variable {X : StackInGroupoids.{u}}

/-- **Slicing a smooth atlas to an étale one.** An algebraic stack whose diagonal is unramified is a
Deligne-Mumford stack. -/
@[stacks 06N3 "an algebraic stack with unramified diagonal is a Deligne-Mumford stack"]
theorem of_unramifiedSpace_diagonal (hX : IsAlgebraicStack X)
    (h : RepresentableProperty Spaces.UnramifiedSpace (StackInGroupoids.diagonal X)) :
    IsDeligneMumford X := by
  obtain ⟨U, a, ha⟩ := hX.atlas
  have hR := isAlgebraicSpace_isomGroupoid_R ha.smooth.isRepresentableBySpaces (.yoneda_obj U)
  have hU : IsLimit (BinaryFan.mk (yoneda.map (prod.fst : U ⨯ U ⟶ U)) (yoneda.map prod.snd)) :=
    mapIsLimitOfPreservesOfIsLimit yoneda _ _ (prodIsProd U U)
  obtain ⟨β, hβ₁, hβ₂⟩ := BinaryFan.IsLimit.lift' hU (isomGroupoid a).s (isomGroupoid a).t
  rw [BinaryFan.mk_fst] at hβ₁
  rw [BinaryFan.mk_snd] at hβ₂
  -- The presheaf of objects of `isomGroupoid a` is `yoneda.obj U` by definition. The equation `he`
  -- is `Category.comp_id` up to this identification, which `simp` does not see.
  let e : (isomGroupoid a).X ≅ yoneda.obj U := Iso.refl _
  have he (f : (isomGroupoid a).R ⟶ (isomGroupoid a).X) : f ≫ e.hom = f := Category.comp_id f
  obtain ⟨W, i, hi, hi'⟩ := Spaces.exists_isEtaleSpace_snd_comp_t e
    (prop_isomGroupoid_s ha.smoothSpace) (hβ₁.trans (he _).symm) (hβ₂.trans (he _).symm)
    (prop_of_comp_eq_isomGroupoid h hβ₁ hβ₂)
  rw [he] at hi hi'
  obtain ⟨i, rfl⟩ := yoneda.map_surjective i
  -- The base change of `W ⟶ U ⟶ X` to `U` is étale and surjective.
  have hP := representableProperty_fst_ofSheafMap_comp
    (P := Spaces.IsEtaleSpace ⊓ Spaces.SurjectiveOnPoints) hR i ⟨hi, hi'⟩
  rw [representableProperty_inf_iff] at hP
  let f : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map i) :
      (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶
        (StackInGroupoids.ofScheme U).toSchPseudofunctor) ≫ a
  have hf : IsRepresentableBySpaces f :=
    hX.diagonal.of_diagonal_of_isRepresentableBySpace (isRepresentableBySpace_ofScheme W) f
  refine ⟨hX, W, f, ?_, ?_⟩
  · exact .of_fst_of_smoothSpace_inf_surjectiveOnPoints hf
      (smoothAtlas_iff_representableProperty.1 ha) hP.1
  · refine (SchPseudofunctor.pointSetMap_surjective_iff hf).1 fun q ↦ ?_
    obtain ⟨p, rfl⟩ := (SchPseudofunctor.pointSetMap_surjective_iff
      ha.surjective.isRepresentableBySpaces).2 ha.surjective q
    obtain ⟨r, rfl⟩ := (SchPseudofunctor.pointSetMap_surjective_iff
      hP.2.isRepresentableBySpaces).2 hP.2 p
    exact ⟨_, (SchPseudofunctor.pointSetMap_fst_eq_pointSetMap_snd a f r).symm⟩

/-- **Deligne-Mumford stacks and unramified diagonals.** A stack in groupoids is a Deligne-Mumford
stack exactly when it is an algebraic stack and its diagonal is unramified. -/
@[stacks 06N3]
theorem iff_unramified_diagonal :
    IsDeligneMumford X ↔ IsAlgebraicStack X ∧
      RepresentableProperty Spaces.UnramifiedSpace (StackInGroupoids.diagonal X) :=
  ⟨fun h ↦ ⟨h.isAlgebraic, h.unramifiedSpace_diagonal⟩,
    fun h ↦ of_unramifiedSpace_diagonal h.1 h.2⟩

end TauCeti.AlgebraicGeometry.IsDeligneMumford
