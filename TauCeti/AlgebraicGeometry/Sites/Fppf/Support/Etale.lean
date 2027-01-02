/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support
import TauCeti.AlgebraicGeometry.Sites.Fppf.Excision
import TauCeti.Topology.Sets.Closeds

/-!
# Étale excision for fppf cohomology with supports

Let `T` be an `S`-scheme, `Z ⊆ T` a closed subset and `f : V ⟶ T` an étale morphism of `S`-schemes
that is an isomorphism over `Z`: the base change `V ×_T Y ⟶ Y` is an isomorphism for some morphism
`z : Y ⟶ T` whose image contains `Z`, for example the inclusion of a closed subscheme with
underlying set `Z`. Then restriction along `f` is an isomorphism

`Hⁿ_Z(T, F) ≃ Hⁿ_{f⁻¹ Z}(V, F)`

for every abelian sheaf `F` on the big fppf site of `S`. So the cohomology with supports in `Z` only
depends on an étale neighbourhood of `Z`. The inclusion of an open `V ⊇ Z` is such a morphism, with
`z = f`, since the base change of a monomorphism along itself is an isomorphism.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.etaleExcisionAddEquiv`: the isomorphism;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.restrict_bijective_of_etale`: restriction
  along `f` is bijective.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme.fppfCohomologyWithSupport

variable {S : Scheme.{u}} (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) {T V : Over S}
  (f : V ⟶ T) [Etale f.left] {Z : Closeds T.left} {Y : Scheme.{u}} (z : Y ⟶ T.left)
  (hz : (Z : Set T.left) ⊆ Set.range z) [IsIso (pullback.snd f.left z)]

include z hz in
/-- The square formed by `f` and its restriction to the complements of `f⁻¹ Z` and `Z` induces an
isomorphism of relative free sheaves. -/
private lemma isIso_relativeCokernelMap_overComplMap :
    IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      (overOpensι V (Z.preimage f.left.continuous).compl) (overOpensι T Z.compl)
      (overComplMap f (by simp)) f (overComplMap_comp_overOpensι f (by simp)).symm) :=
  isIso_relativeCokernelMap_of_etale _ z (by simpa using hz) fun _ k₁ k₂ hk ↦
    exists_comp_overOpensι_eq f k₁ k₂ hk

/-- **Étale excision**: `Hⁿ_Z(T, F) ≃ Hⁿ_{f⁻¹ Z}(V, F)` through restriction along an étale morphism
`f : V ⟶ T` that is an isomorphism over `Z`, meaning that its base change along some `z : Y ⟶ T`
with image containing `Z` is an isomorphism. -/
noncomputable def etaleExcisionAddEquiv (n : ℕ) :
    fppfCohomologyWithSupport F T Z n ≃+
      fppfCohomologyWithSupport F V (Z.preimage f.left.continuous) n :=
  haveI := isIso_relativeCokernelMap_overComplMap f z hz
  RelativeExt.mapAddEquiv _ F _ _ _ _ (overComplMap_comp_overOpensι f _).symm n

variable {F} in
@[simp]
lemma etaleExcisionAddEquiv_apply {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    etaleExcisionAddEquiv F f z hz n x =
      restrict F f (Z := Z) (Z' := Z.preimage f.left.continuous) (by simp) n x := by
  have := isIso_relativeCokernelMap_overComplMap f z hz
  rw [restrict_apply]
  exact RelativeExt.mapAddEquiv_apply _ _ _ _ _ _ _ x

variable {F} in
/-- The inverse of étale excision cancels restriction along `f`. -/
@[simp]
lemma etaleExcisionAddEquiv_symm_restrict {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    (etaleExcisionAddEquiv F f z hz n).symm
      (restrict F f (Z := Z) (Z' := Z.preimage f.left.continuous) (by simp) n x) = x := by
  rw [← etaleExcisionAddEquiv_apply f z hz, AddEquiv.symm_apply_apply]

variable {F} in
/-- Restriction along `f` cancels the inverse of étale excision. -/
@[simp]
lemma restrict_etaleExcisionAddEquiv_symm {n : ℕ}
    (y : fppfCohomologyWithSupport F V (Z.preimage f.left.continuous) n) :
    restrict F f (Z := Z) (Z' := Z.preimage f.left.continuous) (by simp) n
      ((etaleExcisionAddEquiv F f z hz n).symm y) = y := by
  rw [← etaleExcisionAddEquiv_apply f z hz, AddEquiv.apply_symm_apply]

include z hz in
/-- **Étale excision**: restriction `Hⁿ_Z(T, F) ⟶ Hⁿ_{f⁻¹ Z}(V, F)` along an étale morphism
`f : V ⟶ T` that is an isomorphism over `Z`, meaning that its base change along some `z : Y ⟶ T`
with image containing `Z` is an isomorphism, is bijective. -/
theorem restrict_bijective_of_etale (n : ℕ) :
    Function.Bijective
      (restrict F f (Z := Z) (Z' := Z.preimage f.left.continuous) (by simp) n) := by
  convert (etaleExcisionAddEquiv F f z hz n).bijective using 1
  ext x
  exact (etaleExcisionAddEquiv_apply f z hz x).symm

end AlgebraicGeometry.Scheme.fppfCohomologyWithSupport
