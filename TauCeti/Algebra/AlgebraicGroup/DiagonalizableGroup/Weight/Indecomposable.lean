/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.End
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Order.SupIndep

/-!
# Representations on which every diagonalizable group has only one weight

Let `V` be a representation of an affine group `T` over a commutative ring `R` which is
indecomposable as a module over the ring `End_T(V)` of its endomorphisms
(`TauCeti.IsIndecomposableModule`): it is nonzero, and it is not the direct sum of two nonzero
submodules which are stable under all endomorphisms of the representation. This differs from
indecomposability of the representation, which is about direct sums of subrepresentations.
For example, let `K` be a finite extension of a field `k`. Then `K` is such a representation of
`Res_{K/k} 𝔾ₘ`, because the multiplications by elements of `K` are endomorphisms.

Let `D(X) → T` be a homomorphism from a diagonalizable group. The weight spaces of `D(X)` on `V` are
stable under all endomorphisms of `V`, so there is only one weight. If moreover `V` is the
restriction to `T` of a faithful representation of a group `G`, for a homomorphism `T → G`, then the
composite `D(X) → T → G` is central.

## Main results

* `TauCeti.IsIndecomposableModule.exists_weightSpace_eq_top`: there is only one weight.
* `TauCeti.Comodule.IsFaithful.isCentralPoint_comp_of_isIndecomposableModule`: `D(X) → T → G` is
  central.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 12.
-/

public section

open WithConv

namespace TauCeti

section Weight

variable {R C V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- **A diagonalizable group has only one weight on a representation which is indecomposable over
its endomorphism ring**: for every homomorphism `D(X) → T`, one weight space of such a
representation `V` of `T` is all of `V`. -/
theorem IsIndecomposableModule.exists_weightSpace_eq_top
    (h : IsIndecomposableModule (Comodule.Hom R C V V) V) {X : Type*}
    (π : C →ₗc[R] MonoidAlgebra R X) :
    ∃ x, DiagonalizableGroup.weightSpace V π x = ⊤ := by
  classical
  have := h.nontrivial
  obtain ⟨x, hx⟩ := DiagonalizableGroup.exists_weightSpace_ne_bot V π
  have hint := DiagonalizableGroup.isInternal_weightSpace V π
  -- The weight spaces are stable under the endomorphisms of `V`.
  let W (y : X) : Submodule (Comodule.Hom R C V V) V :=
    { DiagonalizableGroup.weightSpace V π y with
      smul_mem' f _ hv := DiagonalizableGroup.map_mem_weightSpace π f hv }
  have hW (y : X) : (W y).restrictScalars R = DiagonalizableGroup.weightSpace V π y :=
    Submodule.ext fun _ ↦ .rfl
  -- A weight space and the sum of the others are complementary, so the sum of the others is zero.
  have hcompl : IsCompl (W x) (⨆ y ≠ x, W y) := (Submodule.isCompl_restrictScalars_iff R).1 <| by
    simpa only [Submodule.restrictScalars_iSup, hW] using
      hint.submodule_iSupIndep.isCompl_biSup_ne hint.submodule_iSup_eq_top x
  have hbot := (h.eq_bot_or_eq_bot hcompl).resolve_left fun h₀ ↦ hx <| by
    rw [← hW, h₀, Submodule.restrictScalars_bot]
  have htop : W x = ⊤ := eq_top_of_isCompl_bot (hbot ▸ hcompl)
  exact ⟨x, by rw [← hW, htop, Submodule.restrictScalars_top]⟩

end Weight

universe u

/-- **A criterion for a homomorphism from a diagonalizable group to be central.** Let `V` be a
faithful representation of `G`, and let `T → G` be a homomorphism. If the restriction of `V` to `T`
is indecomposable as a module over its endomorphism ring, then the composite `D(X) → T → G` is
central for every homomorphism `D(X) → T`. -/
theorem Comodule.IsFaithful.isCentralPoint_comp_of_isIndecomposableModule {R H' V : Type u}
    [CommRing R] [CommRing H'] [HopfAlgebra R H'] [AddCommMonoid V] [Module R V] [Comodule R H' V]
    (hV : Comodule.IsFaithful (k := R) (H := H') (V := V)) {H X : Type*} [Semiring H]
    [Bialgebra R H] [CommMonoid X] (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      IsIndecomposableModule (Comodule.Hom R H V V) V) (π : H →ₐc[R] MonoidAlgebra R X) :
    HopfAlgebra.IsCentralPoint (toConv (π.comp φ).toAlgHom) := by
  let _ : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
  obtain ⟨x, hx⟩ := h.exists_weightSpace_eq_top π.toCoalgHom
  rw [DiagonalizableGroup.weightSpace_corestrict] at hx
  exact hV.isCentralPoint_of_weightSpace_eq_top (π := π.comp φ) hx

end TauCeti
