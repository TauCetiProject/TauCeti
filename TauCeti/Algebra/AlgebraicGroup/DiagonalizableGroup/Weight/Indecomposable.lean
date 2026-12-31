/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Order.SupIndep

/-!
# Representations on which every diagonalizable group has only one weight

Let `V` be a representation of an affine group `T` over a commutative ring `R`. We say that `V` is
*indecomposable under its endomorphisms* if it is not the direct sum of two nonzero submodules which
are stable under all endomorphisms of the representation `V`. For example, let `K` be a finite
extension of a field `k`. Then `K` is such a representation of `Res_{K/k} 𝔾ₘ`, because the
multiplications by elements of `K` are endomorphisms. In contrast, an indecomposable representation
in the usual sense is not the direct sum of two nonzero subrepresentations.

Let `D(X) → T` be a homomorphism from a diagonalizable group. The weight spaces of `D(X)` on `V` are
stable under all endomorphisms of `V`, so there is only one weight. If moreover `V` is the
restriction to `T` of a faithful representation of a group `G`, for a homomorphism `T → G`, then the
composite `D(X) → T → G` is central.

## Main definitions

* `TauCeti.Comodule.IsEndIndecomposable`: indecomposability under all endomorphisms.

## Main results

* `TauCeti.Comodule.IsEndIndecomposable.exists_weightSpace_eq_top`: there is only one weight.
* `TauCeti.Comodule.IsFaithful.isCentralPoint_comp_of_isEndIndecomposable`: `D(X) → T → G` is
  central.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 12.
-/

public section

open WithConv

namespace TauCeti.Comodule

/-- A comodule `V` is **indecomposable under its endomorphisms** if it is not the direct sum of two
nonzero submodules, not necessarily subcomodules, which are stable under all comodule endomorphisms
of `V`. The zero comodule has this property. -/
def IsEndIndecomposable (R C V : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid V] [Module R V] [Comodule R C V] : Prop :=
  ∀ W W' : Submodule R V, IsCompl W W' →
    (∀ f : Comodule.Hom R C V V, W ≤ W.comap f.toLinearMap) →
    (∀ f : Comodule.Hom R C V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤

section Weight

variable {R C V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The definition of `TauCeti.Comodule.IsEndIndecomposable`. -/
theorem isEndIndecomposable_iff : IsEndIndecomposable R C V ↔
    ∀ W W' : Submodule R V, IsCompl W W' →
      (∀ f : Comodule.Hom R C V V, W ≤ W.comap f.toLinearMap) →
      (∀ f : Comodule.Hom R C V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤ :=
  .rfl

/-- **A diagonalizable group has only one weight on a representation which is indecomposable under
its endomorphisms**: for every homomorphism `D(X) → T`, one weight space of such a representation
`V` of `T` is all of `V`. -/
theorem IsEndIndecomposable.exists_weightSpace_eq_top (h : IsEndIndecomposable R C V) {X : Type*}
    [Nonempty X] (π : C →ₗc[R] MonoidAlgebra R X) :
    ∃ x, DiagonalizableGroup.weightSpace V π x = ⊤ := by
  classical
  by_contra! hne
  have hstab (x : X) (f : Comodule.Hom R C V V) : DiagonalizableGroup.weightSpace V π x ≤
      (DiagonalizableGroup.weightSpace V π x).comap f.toLinearMap :=
    fun _ hv ↦ DiagonalizableGroup.map_mem_weightSpace π f hv
  have hint := DiagonalizableGroup.isInternal_weightSpace V π
  -- A weight space and the sum of the others are complementary, so every weight space is zero.
  have hbot (x : X) : DiagonalizableGroup.weightSpace V π x = ⊥ :=
    (h _ _ (hint.submodule_iSupIndep.isCompl_biSup_ne hint.submodule_iSup_eq_top x) (hstab x)
      fun f ↦ iSup₂_le fun y hy ↦ (hstab y f).trans <|
        Submodule.comap_mono (le_iSup₂_of_le y hy le_rfl)).resolve_right (hne x)
  exact hne (Classical.arbitrary X) (hint.submodule_eq_top_of_forall_ne fun y _ ↦ hbot y)

end Weight

universe u

/-- **A criterion for a homomorphism from a diagonalizable group to be central.** Let `V` be a
faithful representation of `G`, and let `T → G` be a homomorphism. If the restriction of `V` to `T`
is indecomposable under its endomorphisms, then the composite `D(X) → T → G` is central for every
homomorphism `D(X) → T`. -/
theorem IsFaithful.isCentralPoint_comp_of_isEndIndecomposable {R H' V : Type u} [CommRing R]
    [CommRing H'] [HopfAlgebra R H'] [AddCommMonoid V] [Module R V] [Comodule R H' V]
    (hV : IsFaithful (k := R) (H := H') (V := V)) {H X : Type*} [Semiring H] [Bialgebra R H]
    [CommMonoid X] (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      IsEndIndecomposable R H V) (π : H →ₐc[R] MonoidAlgebra R X) :
    HopfAlgebra.IsCentralPoint (toConv (π.comp φ).toAlgHom) := by
  let _ : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
  obtain ⟨x, hx⟩ := h.exists_weightSpace_eq_top π.toCoalgHom
  rw [DiagonalizableGroup.weightSpace_corestrict] at hx
  exact hV.isCentralPoint_of_weightSpace_eq_top (π := π.comp φ) hx

end TauCeti.Comodule
