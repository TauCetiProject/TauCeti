/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Conjugation

/-!
# The Weyl group under base change and relabelling of characters

Let `π : H → R[M]` be the coordinate map of a homomorphism `D(M) → G` of affine groups over `R`,
let `S` be a commutative `R`-algebra, and let `e : M ≃* N` be an isomorphism of character groups. A
homomorphism `πS : S ⊗[R] H → S[N]` over `S` *is the base change of `π` relabelled along `e`* if
`πS (1 ⊗ h)` is obtained from `π h` by extending the coefficients to `S` and applying `e` to the
characters. This is the usual situation for a diagonalizable subgroup: over `S` its characters are
the group-like elements of its coordinate ring, not literally the elements of `M`.

This file shows that if `D(M) → G` and `D(N) → G_S` are closed immersions, then conjugation by `e`
carries the Weyl group of `π` into that of `πS`. The inclusion can be strict: `G` can have more
normalizing points over `S` than over `R`. The corresponding comparison of the adjoint weights is
`Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange`, in
`TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange`.

## Main results

* `BialgHom.conj_mem_weylGroup_of_baseChange`: the Weyl group under base change.
* `BialgHom.weylGroup_le_weylGroup_of_baseChange`: the same when the characters are not relabelled.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open TauCeti
open scoped TensorProduct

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

/-- **The Weyl group can only grow under base change.** If `πS` is the base change of `π`, with the
same characters, then the Weyl group of `π` is contained in that of `πS`. -/
theorem weylGroup_le_weylGroup_of_baseChange
    {π : H →ₐc[R] MonoidAlgebra R M} (hπ : Function.Surjective π)
    {πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M} (hπS : Function.Surjective πS)
    (h : ∀ x, πS (1 ⊗ₜ x) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π x)) :
    weylGroup π hπ ≤ weylGroup πS hπS := by
  intro w hw
  have := conj_mem_weylGroup_of_baseChange hπ hπS (.refl M)
    (fun x ↦ by rw [h, MonoidAlgebra.domCongr_refl, AlgEquiv.coe_refl, id_eq]) hw
  have he : (MulEquiv.refl M).symm.trans (MulEquiv.trans w (.refl M)) = w :=
    MulEquiv.ext fun x ↦ by simp
  rwa [he] at this

end BialgHom
