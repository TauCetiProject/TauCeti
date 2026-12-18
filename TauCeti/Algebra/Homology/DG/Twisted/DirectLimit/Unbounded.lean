/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Comparison

/-!
# The comparison theorem for direct limits with arbitrary coefficients

The comparison theorem for direct limits
(`TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage`) needs
coefficients with cohomology bounded above, that is homology bounded below, for the index
spectral sequences to converge. Over a DG algebra concentrated in nonpositive cohomological
degrees, such as the chains on Moore loops, a natural transformation of direct-limit functors which
is an isomorphism on such coefficients is an isomorphism on all of them, by passing to the
canonical truncations (`TauCeti.ContinuationSystem.isIso_app_of_forall_cohomologyGrading_eq_bot`).
Applied to the natural transformation of direct-limit functors induced by a morphism `φ : S ⟶ S'`
of continuation systems (`TauCeti.ContinuationSystem.Hom.directLimitNatTrans`), this removes the
bound:

* if the direct limits of the maps of second pages induced by `φ` are isomorphisms for every DG
  right module with cohomology bounded above, then `φ` induces isomorphisms of the direct limits of
  cohomology for every DG right module
  (`TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage`);
* the same holds with the second pages replaced by the classical homologies with coefficients in
  the cohomology of the module
  (`Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_indexClassicalHomologyNatTrans`).

This is the shape of the passage from coefficients with homology bounded below to arbitrary DG
local systems in the Viterbo isomorphism with DG coefficients of Barraud, Damian, Humilière and
Oancea (Theorem K and Corollary 4.17): there the morphism of continuation systems goes from the DG
Floer complexes of a cotangent bundle to the DG Morse complexes of the free loop space, and the map
on classical homologies is the classical Viterbo isomorphism with local coefficients.

## Main results

* `TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage`,
  `Hom.isIso_colimMap_homologyMap_of_forall_isIso_colimMap_indexClassicalHomologyNatTrans`: the
  comparison theorem for direct limits with arbitrary coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem K and Corollary 4.17.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

namespace ContinuationSystem.Hom

variable {ι : Type w} [Preorder ι] {S S' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}
  (φ : S ⟶ S')

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

variable [IsFiltered ι] [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [PreservesColimitsOfShape ι (forget (ModuleCat.{max uP uM} R))]
  (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {a : ℤ} (ha : ∀ i x, a < S.ind i x) (ha' : ∀ i x, a < S'.ind i x)

include ha ha' in
/-- **The comparison theorem for direct limits of continuation systems, with arbitrary
coefficients.** Let `φ : S ⟶ S'` be a morphism of continuation systems over a filtered preorder and
a DG algebra concentrated in cohomological degrees `≤ 0`, and suppose that the generators of all
the twisted complexes of both systems have index greater than a common bound `a`. If, for every DG
right module with cohomology bounded above (in homological grading, homology bounded below), the
direct limit of the morphism of index spectral sequences of `φ` is an isomorphism on every term of
`E₂`, then `φ` induces an isomorphism of the direct limits of the cohomology of the twisted
complexes in every degree, for every DG right module. -/
theorem isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage
    (h₃ : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) → ∀ pq,
        IsIso (colimMap (Functor.whiskerRight
          (φ.indexSpectralSequenceNatTrans N.isDGRightModule h𝒜)
          (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
            HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))))
    (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    IsIso (colimMap (homologyMap φ M.isDGRightModule n)) := by
  rw [← directLimitNatTrans_app]
  refine S.isIso_app_of_forall_cohomologyGrading_eq_bot h𝒜 S' (φ.directLimitNatTrans n) ?_ M
  rintro N ⟨_, hk⟩
  rw [directLimitNatTrans_app]
  exact φ.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage N.isDGRightModule h𝒜 hk ha ha'
    (h₃ N ⟨_, hk⟩) n

include ha ha' in
/-- **The comparison theorem for direct limits with arbitrary coefficients, from the classical
homology.** For a morphism `φ : S ⟶ S'` of continuation systems as in
`isIso_colimMap_homologyMap_of_forall_isIso_colimMap_secondPage`, if, for every DG right module
with cohomology bounded above, the maps induced by the classical continuation maps of `φ` on the
direct limits of the classical homology are isomorphisms in every coefficient degree and every
degree, then `φ` induces an isomorphism of the direct limits of the cohomology of the twisted
complexes in every degree, for every DG right module. -/
theorem isIso_colimMap_homologyMap_of_forall_isIso_colimMap_indexClassicalHomologyNatTrans
    (hcl : ∀ N : DGRightModuleCat.{uR, uA, uM} h,
      (∃ k, ∀ p, k < p → N.isDGRightModule.cohomologyGrading p = ⊥) →
        ∀ k q, IsIso (colimMap (φ.indexClassicalHomologyNatTrans N.isDGRightModule h𝒜 k q)))
    (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ) :
    IsIso (colimMap (homologyMap φ M.isDGRightModule n)) := by
  rw [← directLimitNatTrans_app]
  refine S.isIso_app_of_forall_cohomologyGrading_eq_bot h𝒜 S' (φ.directLimitNatTrans n) ?_ M
  rintro N ⟨_, hk⟩
  rw [directLimitNatTrans_app]
  exact φ.isIso_colimMap_homologyMap_of_isIso_colimMap_indexClassicalHomologyNatTrans
    N.isDGRightModule h𝒜 hk ha ha' (hcl N ⟨_, hk⟩) n

end ContinuationSystem.Hom

end TauCeti
