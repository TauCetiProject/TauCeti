/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.PointConjugation

/-!
# Adjoint weights and the Weyl group under base change and relabelling of characters

Let `π : H → R[M]` be the coordinate map of a homomorphism `D(M) → G` of affine groups over `R`,
let `S` be a commutative `R`-algebra, and let `e : M ≃* N` be an isomorphism of character groups. A
homomorphism `πS : S ⊗[R] H → S[N]` over `S` *is the base change of `π` relabelled along `e`* if
`πS (1 ⊗ h)` is obtained from `π h` by extending the coefficients to `S` and applying `e` to the
characters. This is the usual situation for a diagonalizable subgroup: over `S` its characters are
the group-like elements of its coordinate ring, not literally the elements of `M`.

This file compares the adjoint weights and the Weyl groups of `π` and `πS`:

* if `R → S` is injective, then `e` carries the nontrivial adjoint weights of `π` to those of `πS`;
* if `D(M) → G` and `D(N) → G_S` are closed immersions, then conjugation by `e` carries the Weyl
  group of `π` into that of `πS`. The inclusion can be strict: `G` can have more normalizing points
  over `S` than over `R`.

## Main results

* `Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange`: the nontrivial adjoint weights.
* `BialgHom.conj_mem_weylGroup_of_baseChange`: the Weyl group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open TauCeti
open scoped TensorProduct

/-! ### Adjoint weights -/

namespace Derivation

universe u v

variable {R S : Type u} {H : Type v} [CommRing R] [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite S (Bialgebra.CotangentSpace S (S ⊗[R] H))]
  [Module.Projective S (Bialgebra.CotangentSpace S (S ⊗[R] H))]
  {M N : Type*} [CommGroup M] [CommGroup N]

/-- **The nontrivial adjoint weights under base change along an injective map and relabelling of
the characters.** If `πS` is the base change of `π` with its characters relabelled along `e`, then
`e α` is a nontrivial adjoint weight of `πS` exactly when `α` is one of `π`. -/
theorem apply_mem_nontrivialAdjointWeights_iff_of_baseChange
    (π : H →ₐc[R] MonoidAlgebra R M) (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S N) (e : M ≃* N)
    (hπ : ∀ h, πS (1 ⊗ₜ h) =
      MonoidAlgebra.domCongr S S e (MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)))
    {α : M} : e α ∈ nontrivialAdjointWeights πS ↔ α ∈ nontrivialAdjointWeights π := by
  let π' := (MonoidAlgebra.domCongrBialgEquiv S S e.symm).toBialgHom.comp πS
  -- Relabelling the characters along `e` and back is the identity.
  have he (y : MonoidAlgebra S M) :
      MonoidAlgebra.domCongrBialgEquiv S S e.symm (MonoidAlgebra.domCongr S S e y) = y := by
    -- `domCongrBialgEquiv` is by definition `domCongr` with its coalgebra compatibility.
    change MonoidAlgebra.domCongr S S e.symm (MonoidAlgebra.domCongr S S e y) = y
    rw [← MonoidAlgebra.domCongr_symm, AlgEquiv.symm_apply_apply]
  have hπ' (h : H) : π' (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h) := by
    simp only [π', BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, hπ, he]
  have hspace : adjointWeightSpace π' α = adjointWeightSpace πS (e α) := by
    simpa only [MulEquiv.symm_apply_apply] using adjointWeightSpace_domCongr e.symm πS (e α)
  rw [← nontrivialAdjointWeights_baseChange π π' hπ', mem_nontrivialAdjointWeights,
    mem_nontrivialAdjointWeights, hspace]
  exact and_congr_left' (not_congr e.map_eq_one_iff)

end Derivation

/-! ### The Weyl group -/

namespace BialgHom

variable {R S H M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [HopfAlgebra R H]
  [CommGroup M] [CommGroup N] [ConnectedSpace (PrimeSpectrum R)] [ConnectedSpace (PrimeSpectrum S)]

/-- **The Weyl group under base change and relabelling of the characters.** If `πS` is the base
change of `π` with its characters relabelled along `e`, then the automorphism of `N` corresponding
under `e` to an element of the Weyl group of `π` lies in the Weyl group of `πS`: it is induced by
the base change of the same normalizing point. -/
theorem conj_mem_weylGroup_of_baseChange
    {π : H →ₐc[R] MonoidAlgebra R M} (hπ : Function.Surjective π)
    {πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S N} (hπS : Function.Surjective πS) (e : M ≃* N)
    (h : ∀ x, πS (1 ⊗ₜ x) =
      MonoidAlgebra.domCongr S S e (MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π x)))
    {w : MulAut M} (hw : w ∈ weylGroup π hπ) :
    (e.symm.trans (MulEquiv.trans w e) : MulAut N) ∈ weylGroup πS hπS := by
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff π hπ).mp hw
  refine (mem_weylGroup_iff πS hπS).mpr ⟨AlgHom.pointsBaseChange S g, ?_⟩
  -- The relabelled extension of coefficients intertwines `w` with its conjugate by `e`.
  have hy (y : MonoidAlgebra R M) :
      MonoidAlgebra.domCongr S S e (MonoidAlgebra.mapAlgHom M (Algebra.ofId R S)
        (MonoidAlgebra.domCongr R R w y)) =
      MonoidAlgebra.domCongr S S (e.symm.trans (MulEquiv.trans w e))
        (MonoidAlgebra.domCongr S S e (MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) y)) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single m a => simp
  apply Algebra.TensorProduct.ext_ring
  ext x
  have hx := AlgHom.congr_fun hg x
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.coe_toAlgHom] at hx
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeRight_apply, ← map_inv,
    TauCeti.HopfAlgebra.pointConjugationAlgHom_pointsBaseChange_tmul, h, hx, hy]

end BialgHom
