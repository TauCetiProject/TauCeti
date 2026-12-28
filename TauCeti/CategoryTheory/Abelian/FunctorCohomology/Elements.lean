/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Elements.FreeAbelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Cohomology over a space via its category of elements

For a set-valued functor `X : C ⥤ Type w`, let `π := Functor.Elements.π X : X.Elements ⥤ C` be the
projection from its category of elements. Combining the exact left adjoint
`CategoryTheory.Functor.elementsLeftKan X` (`TauCeti.CategoryTheory.Elements.Abelian`), the
free-abelian and tensor identifications (`TauCeti.CategoryTheory.Elements.FreeAbelian`), and the
general exact-adjunction comparison criterion
`CategoryTheory.Functor.isExtComparisonBijective_of_leftAdjoint_iso`
(`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison`), we obtain the slice and relative
cohomology comparison theorems over `X`:

* `CategoryTheory.Functor.bijective_extComparison_tensorTautologicalSection`: for any functors
  `N, F : C ⥤ AddCommGrpCat.{w}`, restricting along `π` and pulling back along `n ↦ n ⊗ₜ [x]`
  gives bijections `Extⁿ(N ⊗ ℤ[X], F) → Extⁿ(π ⋙ N, π ⋙ F)` in every degree `n`.
* `CategoryTheory.Functor.bijective_extComparison_tautologicalSection` and
  `CategoryTheory.Functor.bijective_extComparison_relTautologicalSection`: for any subfunctor
  `U : Subfunctor X` and coefficient `G : C ⥤ AddCommGrpCat.{w}`, restricting along `π` and pulling
  back along the tautological section `pt ⟶ π ⋙ X` gives bijections
  `Extⁿ(ℤ[X], G) → Extⁿ(ℤ[pt], π ⋙ G)` and `Extⁿ(ℤ[X] / ℤ[U], G) → Extⁿ(ℤ[pt] / ℤ[U'], π ⋙ G)`
  in every degree `n`, where `U'` is the preimage of `U` along the tautological section.

* `CategoryTheory.Functor.mk₀_whiskerRight_free_comp_eq_self`: an endomorphism of `X` that moves
  each point along an endomorphism of its object, natural on `X.Elements`, pulls back to the
  identity of `Extⁿ(ℤ[X], G)` when `G` sends those endomorphisms to identities.

* `CategoryTheory.Functor.bijective_postcomp_of_isIso_of_nonempty`: pushforward along
  `β : G ⟶ G'` is bijective on `Extⁿ(ℤ[X], -)` when `β.app c` is an isomorphism wherever
  `X.obj c` is nonempty.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/TorsionTheories.lean` (declarations `New.Variety.tautologicalSection`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations and
  proved uniformly via `elementsLeftKan` and `isExtComparisonBijective_of_leftAdjoint_iso`.
* `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, file `src/Lib/Shimura/CongruenceRelation/EichlerShimura.lean`, the proof of
  `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`; Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC.
  `mk₀_whiskerRight_free_comp_eq_self` isolates its argument for any coefficients.
-/

public section

open CategoryTheory Abelian Limits

universe t t' w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- **Slice comparison for `N ⊗ ℤ[X]`.** Restricting along `π : X.Elements ⥤ C` and pulling back
along `n ↦ n ⊗ₜ [x]` (`tensorTautologicalSection X N`) induces bijections
`Extⁿ(N ⊗ ℤ[X], F) → Extⁿ(π ⋙ N, π ⋙ F)` in every degree `n`. -/
theorem bijective_extComparison_tensorTautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ F))
        (tensorTautologicalSection X N) n) :=
  (isExtComparisonBijective_of_leftAdjoint_iso (Elements.π X) (elementsLeftKanAdjunction X)
    (elementsLeftKanCompIso X N) (α := tensorTautologicalSection X N)
    (NatTrans.ext (funext fun a ↦ by simp))).bijective n

/-- **Cohomology of `X` on its category of elements.** Restricting along `π : X.Elements ⥤ C` and
pulling back along `tautologicalSection X` induces bijections
`Extⁿ(ℤ[X], G) → Extⁿ(ℤ[pt], π ⋙ G)` in every degree `n`. -/
theorem bijective_extComparison_tautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G))
        (whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom) n) :=
  (isExtComparisonBijective_of_leftAdjoint_iso (Elements.π X) (elementsLeftKanAdjunction X)
    (elementsLeftKanFreeConstIso X)
    (unit_comp_whiskerLeft_elementsLeftKanFreeConstIso_hom X)).bijective n

/-- If `β : G ⟶ G'` is an isomorphism at every object where `X : C ⥤ Type w` is nonempty, then
pushforward along `β` induces bijections `Extⁿ(ℤ[X], G) → Extⁿ(ℤ[X], G')` in every degree `n`. -/
theorem bijective_postcomp_of_isIso_of_nonempty
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    {G G' : C ⥤ AddCommGrpCat.{w}} (β : G ⟶ G')
    (hβ : ∀ c : C, X.obj c → IsIso (β.app c)) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n)) := by
  have : ∀ a : X.Elements, IsIso (((Elements.π X).whiskerLeft β).app a) :=
    fun a ↦ hβ a.obj a.val
  have : IsIso ((Elements.π X).whiskerLeft β) := NatIso.isIso_of_isIso_app _
  let α := whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫ (Functor.associator _ _ _).hom
  have hsq : extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G')) α n ∘
      (Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n) =
    extComparison.{t', t'} (𝟭 X.Elements) ((Elements.π X).whiskerLeft β) (𝟙 _) n ∘
      extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G)) α n := funext fun x ↦ by
    simp only [Function.comp_apply, extComparison_id_apply, Ext.mk₀_id_comp]
    exact extComparison_comp_mk₀ (Elements.π X) (by simp) _ x
  rw [← (bijective_extComparison_tautologicalSection.{t, t'} X G' n).of_comp_iff', hsq]
  exact ((isExtComparisonBijective_id_of_isIso ((Elements.π X).whiskerLeft β)
      (𝟙 _)).bijective n).comp (bijective_extComparison_tautologicalSection.{t, t'} X G n)

/-- **Relative cohomology of `(X, U)` on the category of elements of `X`.** For a subfunctor
`U : Subfunctor X`, restricting along `π : X.Elements ⥤ C` and pulling back along
`relTautologicalSection X U` gives bijections
`Extⁿ(ℤ[X] / ℤ[U], G) → Extⁿ(ℤ[pt] / ℤ[U'], π ⋙ G)` in every degree `n`. -/
theorem bijective_extComparison_relTautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (U : Subfunctor X) (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G))
        (relTautologicalSection X U) n) := by
  let U' : Subfunctor ((Functor.const X.Elements).obj PUnit.{w + 1}) :=
    (U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)
  let L := elementsLeftKan X
  let eU := elementsLeftKanFreeSubfunctorIso X U
  let eX := elementsLeftKanFreeConstIso X
  have hsq : L.map (whiskerRight U'.ι AddCommGrpCat.free) ≫ eX.hom =
      eU.hom ≫ whiskerRight U.ι AddCommGrpCat.free := by
    refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
    simp only [L, eU, eX, U', NatTrans.comp_app, elementsLeftKan.ι_comp_map_app_assoc,
      ι_comp_elementsLeftKanFreeConstIso_hom_app,
      ι_comp_elementsLeftKanFreeSubfunctorIso_hom_app_assoc, whiskerRight_app, ← Functor.map_comp]
    refine congrArg AddCommGrpCat.free.map ?_
    ext ⟨p, hp⟩
    simp [Subfunctor.ι_app]
  let eQ : L.obj (cokernel (whiskerRight U'.ι AddCommGrpCat.free)) ≅
      cokernel (whiskerRight U.ι AddCommGrpCat.free) :=
    PreservesCokernel.iso L (whiskerRight U'.ι AddCommGrpCat.free) ≪≫
      cokernel.mapIso (L.map (whiskerRight U'.ι AddCommGrpCat.free))
        (whiskerRight U.ι AddCommGrpCat.free) eU eX hsq
  refine (isExtComparisonBijective_of_leftAdjoint_iso (Elements.π X) (elementsLeftKanAdjunction X)
    eQ ?_).bijective n
  apply (cancel_epi (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free))).mp
  have hnat := (elementsLeftKanAdjunction X).unit.naturality
    (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free))
  dsimp only [Functor.id_map, Functor.comp_map, whiskeringLeft_obj_map] at hnat
  have hπ : L.map (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free)) ≫ eQ.hom =
      eX.hom ≫ cokernel.π (whiskerRight U.ι AddCommGrpCat.free) := by
    simp [eQ]
  calc
    cokernel.π (whiskerRight U'.ι AddCommGrpCat.free) ≫
        (elementsLeftKanAdjunction X).unit.app (cokernel (whiskerRight U'.ι AddCommGrpCat.free)) ≫
        (Elements.π X).whiskerLeft eQ.hom
        = (elementsLeftKanAdjunction X).unit.app _ ≫
            (Elements.π X).whiskerLeft (L.map (cokernel.π _) ≫ eQ.hom) := by
          rw [← Category.assoc, hnat, Category.assoc, Functor.whiskerLeft_comp]
    _ = ((elementsLeftKanAdjunction X).unit.app _ ≫ (Elements.π X).whiskerLeft eX.hom) ≫
          (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)) := by
          rw [hπ, Functor.whiskerLeft_comp, Category.assoc]
    _ = cokernel.π _ ≫ relTautologicalSection X U := by
          rw [unit_comp_whiskerLeft_elementsLeftKanFreeConstIso_hom,
            cokernel_π_comp_relTautologicalSection, Category.assoc]

/-- **Endomorphisms that move points along the base act trivially.** Let `e` be an endomorphism of
`X : C ⥤ Type w` that moves each point `x ∈ X(c)` along an endomorphism `η_x` of `c`, natural in
`x` as an endomorphism `η` of the projection `π : X.Elements ⥤ C`. If the coefficient `G` sends
every `η_x` to the identity, then pulling back along `ℤ[e]` is the identity of
`Extⁿ(ℤ[X], G)`. -/
theorem mk₀_whiskerRight_free_comp_eq_self [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {e : X ⟶ X} (η : Elements.π X ⟶ Elements.π X)
    (he : ∀ a : X.Elements, e.app a.obj a.val = X.map (η.app a) a.val)
    {G : C ⥤ AddCommGrpCat.{w}} (hG : whiskerRight η G = 𝟙 _) {n : ℕ}
    (x : Ext.{t} (X ⋙ AddCommGrpCat.free) G n) :
    (Ext.mk₀ (whiskerRight e AddCommGrpCat.free)).comp x (zero_add n) = x := by
  -- `Ext` on the category of points is only used in the proof
  let := HasExt.standard (X.Elements ⥤ AddCommGrpCat.{w})
  let α := whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫ (Functor.associator _ _ _).hom
  refine (bijective_extComparison_tautologicalSection.{t, _} X G n).injective ?_
  -- moving the tautological point along `e` is moving it along `η`
  have hα : α ≫ (Elements.π X).whiskerLeft (whiskerRight e AddCommGrpCat.free) =
      α ≫ whiskerRight η (X ⋙ AddCommGrpCat.free) := by
    have h0 : tautologicalSection X ≫ (Elements.π X).whiskerLeft e =
        tautologicalSection X ≫ whiskerRight η X := by
      ext a p
      simpa [tautologicalSection_app_apply] using he a
    ext a : 2
    have h := congrArg (fun φ ↦ AddCommGrpCat.free.map (NatTrans.app φ a)) h0
    simp only [NatTrans.comp_app, Functor.map_comp] at h
    simpa only [α, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app,
      Category.comp_id, Functor.comp_map] using h
  calc extComparison (Elements.π X) (𝟙 _) α n
        ((Ext.mk₀ (whiskerRight e AddCommGrpCat.free)).comp x (zero_add n))
      = extComparison (Elements.π X) (𝟙 _)
          (α ≫ whiskerRight η (X ⋙ AddCommGrpCat.free)) n x := by
        rw [← hα, ← mk₀_comp_extComparison (Elements.π X) (𝟙 _) (a' := 𝟙 _)
          (by rw [Category.id_comp]), Ext.mk₀_id_comp]
    _ = extComparison (Elements.π X) (whiskerRight η G) α n x :=
        (NatTrans.extComparison_whiskerRight η α x).symm
    _ = extComparison (Elements.π X) (𝟙 _) α n x := by rw [hG]

end CategoryTheory.Functor
