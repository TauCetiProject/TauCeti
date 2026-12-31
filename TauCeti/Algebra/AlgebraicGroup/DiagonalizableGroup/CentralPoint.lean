/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.CentralPoint
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Order.SupIndep
import TauCeti.RingTheory.Pure.Basic

/-!
# Central homomorphisms from a diagonalizable group

Let `D(X)` be the diagonalizable group with character group `X` over a commutative ring `R`. This
file gives two criteria for a homomorphism from `D(X)` to an affine group `G` to be central.

If `X → Y` is injective, then `D(X) → G` is central if and only if the composite `D(Y) → D(X) → G`
is.

Let `D(X) → T → G` be homomorphisms, and let `V` be a faithful representation of `G`. Suppose that
`V` is not the direct sum of two nonzero submodules which are stable under all endomorphisms of the
`T`-representation `V`. The weight spaces of `D(X)` on `V` are stable under these endomorphisms, so
there is only one weight, and `D(X) → G` is central.

## Main results

* `BialgHom.isCentralPoint_mapDomainBialgHom_comp_iff`: the first criterion.
* `BialgHom.isCentralPoint_bialgEquiv_comp_iff`: composition with an isomorphism `D → D'` does not
  change whether a homomorphism `D' → G` is central.
* `TauCeti.DiagonalizableGroup.exists_weightSpace_eq_top_of_forall_isCompl`: there is only one
  weight on a representation which is indecomposable in the above sense.
* `BialgHom.isCentralPoint_comp_of_forall_isCompl`: the second criterion.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 12.
-/

public section

open TauCeti WithConv

section Comp

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- **Centrality can be tested on a larger character group.** For an injective homomorphism
`f : X →* Y`, the composite `D(Y) → D(X) → G` is central if and only if `D(X) → G` is. -/
theorem isCentralPoint_mapDomainBialgHom_comp_iff {X Y : Type*} [CommMonoid X] [CommMonoid Y]
    (π : H →ₐc[R] MonoidAlgebra R X) {f : X →* Y} (hf : Function.Injective f) :
    HopfAlgebra.IsCentralPoint
        (toConv ((MonoidAlgebra.mapDomainBialgHom R f).comp π).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  -- The restriction of coefficients along `f` is a linear left inverse.
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff_of_rTensor_injective
    ((LinearMap.isPure_of_comp_eq_id
      (TauCeti.MonoidAlgebra.comapDomainLinearMap_comp_mapDomainBialgHom f hf)).rTensor_injective H)
    (g := toConv π.toAlgHom), AlgHom.mapValue_apply, ofConv_toConv, comp_toAlgHom]

/-- Composition with an isomorphism of affine groups `D → D'`, given by the isomorphism `e` of
coordinate rings, does not change whether a homomorphism `D' → G` is central. -/
theorem isCentralPoint_bialgEquiv_comp_iff {A B : Type*} [CommRing A] [Bialgebra R A] [CommRing B]
    [Bialgebra R B] (e : A ≃ₐc[R] B) (π : H →ₐc[R] A) :
    HopfAlgebra.IsCentralPoint (toConv (e.toBialgHom.comp π).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  have he : Function.Injective (e.toBialgHom.toAlgHom.toLinearMap.rTensor H) :=
    (e.toLinearEquiv.rTensor H).injective
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff_of_rTensor_injective he (g := toConv π.toAlgHom),
    AlgHom.mapValue_apply, ofConv_toConv, comp_toAlgHom]

end BialgHom

end Comp

/-- **A diagonalizable group has only one weight on an indecomposable representation.** Let `V` be a
representation of `T` which is not the direct sum of two nonzero submodules stable under all
endomorphisms of `V`. Then for every homomorphism `D(X) → T` one weight space is all of `V`. -/
theorem TauCeti.DiagonalizableGroup.exists_weightSpace_eq_top_of_forall_isCompl
    {R C X V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [Nonempty X]
    [AddCommMonoid V] [Module R V] [Comodule R C V] (π : C →ₗc[R] MonoidAlgebra R X)
    (h : ∀ W W' : Submodule R V, IsCompl W W' →
      (∀ f : Comodule.Hom R C V V, W ≤ W.comap f.toLinearMap) →
      (∀ f : Comodule.Hom R C V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤) :
    ∃ x, weightSpace V π x = ⊤ := by
  classical
  by_contra! hne
  have hstab (x : X) (f : Comodule.Hom R C V V) :
      weightSpace V π x ≤ (weightSpace V π x).comap f.toLinearMap :=
    fun _ hv ↦ map_mem_weightSpace π f hv
  have hint := isInternal_weightSpace V π
  -- A weight space and the sum of the others are complementary, so every weight space is zero.
  have hbot (x : X) : weightSpace V π x = ⊥ :=
    (h _ _ (hint.submodule_iSupIndep.isCompl_biSup_ne hint.submodule_iSup_eq_top x) (hstab x)
      fun f ↦ iSup₂_le fun y hy ↦ (hstab y f).trans <|
        Submodule.comap_mono (le_iSup₂_of_le y hy le_rfl)).resolve_right (hne x)
  exact hne (Classical.arbitrary X) (hint.submodule_eq_top_of_forall_ne fun y _ ↦ hbot y)

universe u

/-- **A criterion for a homomorphism from a diagonalizable group to be central.** Let `V` be a
faithful representation of `G`, and let `T → G` be a homomorphism. If `V` is not the direct sum of
two nonzero submodules which are stable under all endomorphisms of the `T`-representation `V`, then
the composite `D(X) → T → G` is central for every homomorphism `D(X) → T`. -/
theorem BialgHom.isCentralPoint_comp_of_forall_isCompl {R H' V : Type u} [CommRing R] [CommRing H']
    [HopfAlgebra R H'] [AddCommMonoid V] [Module R V] [Comodule R H' V]
    (hV : Comodule.IsFaithful (k := R) (H := H') (V := V)) {H X : Type*} [Semiring H]
    [Bialgebra R H] [CommMonoid X] (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      ∀ W W' : Submodule R V, IsCompl W W' →
        (∀ f : Comodule.Hom R H V V, W ≤ W.comap f.toLinearMap) →
        (∀ f : Comodule.Hom R H V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤)
    (π : H →ₐc[R] MonoidAlgebra R X) :
    HopfAlgebra.IsCentralPoint (toConv (π.comp φ).toAlgHom) := by
  let _ : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
  obtain ⟨x, hx⟩ :=
    DiagonalizableGroup.exists_weightSpace_eq_top_of_forall_isCompl π.toCoalgHom h
  rw [DiagonalizableGroup.weightSpace_corestrict] at hx
  exact HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul hV fun v ↦
    (DiagonalizableGroup.mem_weightSpace_iff_endOfPoint _ (π.comp φ) x v).1
      (hx ▸ Submodule.mem_top)
