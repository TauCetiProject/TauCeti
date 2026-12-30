/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support
import TauCeti.AlgebraicGeometry.Sites.Etale.Gluing
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Étale excision for fppf cohomology with supports

Let `T` be an `S`-scheme, `Z ⊆ T` a closed subset and `f : V ⟶ T` an étale morphism of `S`-schemes
that is an isomorphism over `Z`: the base change `V ×_T Y ⟶ Y` is an isomorphism for some morphism
`i : Y ⟶ T` whose image contains `Z`, for example the inclusion of a closed subscheme with
underlying set `Z`. Then restriction along `f` is an isomorphism

`Hⁿ_Z(T, F) ≃ Hⁿ_{f⁻¹ Z}(V, F)`

for every abelian sheaf `F` on the big fppf site of `S`. So the cohomology with supports in `Z` only
depends on an étale neighbourhood of `Z`. For the inclusion of an open containing `Z` this is
`AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.excisionAddEquiv`.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.etaleExcisionAddEquiv`: the isomorphism;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.restrict_bijective_of_etale`: restriction
  along `f` is bijective.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme.fppfCohomologyWithSupport

variable {S : Scheme.{u}} {T V : Over S} (f : V ⟶ T) [Etale f.left] {Z : Closeds T.left}
  {Y : Scheme.{u}} (i : Y ⟶ T.left) (hi : (Z : Set T.left) ⊆ Set.range i)
  [IsIso (pullback.snd f.left i)]

include i hi in
/-- The square formed by the complements of `f⁻¹ Z` and `Z` and by `f` induces an isomorphism of
relative free sheaves. -/
private lemma isIso_relativeCokernelMap_of_etale :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      (overOpensι V (Z.preimage f.left.continuous).compl) (overOpensι T Z.compl)
      (overComplMap f subset_rfl) f (overComplMap_comp_overOpensι f subset_rfl).symm) := by
  refine ((uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).isIso_relativeCokernelMap_iff _ _ _ _ _).2 fun G s hs ↦ ?_
  have hG := G.isSheaf_obj_comp (CategoryTheory.forget AddCommGrpCat)
  obtain ⟨t, ht, huniq⟩ := existsUnique_map_eq_of_etale etaleTopology_le_fppfTopology hG Z.compl f i
    (by rwa [Closeds.coe_compl, compl_compl]) (0 : G.obj.obj _) s fun X k₁ k₂ hk ↦ by
      obtain ⟨c, rfl⟩ := exists_comp_overOpensι_preimage_eq f k₁ k₂ hk
      simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, map_zero, op_comp,
        Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
        (AddMonoidHom.mem_ker).1 hs]
  simp only [Functor.comp_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at ht huniq
  exact ⟨t, ⟨(AddMonoidHom.mem_ker).2 ht.1, ht.2⟩,
    fun t' ht' ↦ huniq t' ⟨(AddMonoidHom.mem_ker).1 ht'.1, ht'.2⟩⟩

variable (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})

/-- **Étale excision**: `Hⁿ_Z(T, F) ≃ Hⁿ_{f⁻¹ Z}(V, F)` through restriction along an étale morphism
`f : V ⟶ T` that is an isomorphism over `Z`, meaning that its base change along some `i : Y ⟶ T`
with image containing `Z` is an isomorphism. -/
noncomputable def etaleExcisionAddEquiv (n : ℕ) :
    fppfCohomologyWithSupport F T Z n ≃+
      fppfCohomologyWithSupport F V (Z.preimage f.left.continuous) n :=
  haveI := isIso_relativeCokernelMap_of_etale f i hi
  RelativeExt.mapAddEquiv _ F _ _ _ _ (overComplMap_comp_overOpensι f subset_rfl).symm n

variable {F}

@[simp]
lemma etaleExcisionAddEquiv_apply {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    etaleExcisionAddEquiv f i hi F n x =
      restrict F f (Z := Z) (Z' := Z.preimage f.left.continuous) subset_rfl n x :=
  haveI := isIso_relativeCokernelMap_of_etale f i hi
  RelativeExt.mapAddEquiv_apply _ _ _ _ _ _ _ x

variable (F)

include i hi in
/-- **Étale excision**: restriction `Hⁿ_Z(T, F) ⟶ Hⁿ_{f⁻¹ Z}(V, F)` along an étale morphism
`f : V ⟶ T` that is an isomorphism over `Z` is bijective. -/
theorem restrict_bijective_of_etale (n : ℕ) :
    Function.Bijective
      (restrict F f (Z := Z) (Z' := Z.preimage f.left.continuous) subset_rfl n) := by
  convert (etaleExcisionAddEquiv f i hi F n).bijective using 1
  ext x
  exact (etaleExcisionAddEquiv_apply f i hi x).symm

end AlgebraicGeometry.Scheme.fppfCohomologyWithSupport
