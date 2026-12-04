/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Continuation
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Exhaustive

/-!
# The comparison theorem for row-finite continuation maps

Let `ν` be a row-finite continuation cocycle from a one-sided row-finite twisting cocycle `mP` on
`(P, indP)` to a one-sided row-finite twisting cocycle `mQ` on `(Q, indQ)`, over arbitrary graded
sets of generators, with no entries strictly increasing the index. Its continuation map
`P →₀ M → Q →₀ M` preserves the index filtrations, which need not be finite: they are exhaustive,
and they vanish below a lower bound for the generator indices, if there is one
(`TauCeti.RowFiniteTwistingCocycle.indexSubobject_eq_bot`).

If moreover the DG module `ℳ` is cohomologically nonpositive, as the chains of a fibre are, the
graded pieces of the index filtrations vanish in each degree from some index on
(`TauCeti.RowFiniteTwistingCocycle.isZero_cokernel_indexSubobject_X`), so the comparison theorem
for exhaustive filtrations applies: if the induced morphism of index spectral sequences is an
isomorphism on some page, the continuation map is a quasi-isomorphism
(`TauCeti.RowFiniteContinuationCocycle.quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap`).
This extends
`TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap` from
finite to arbitrary generator sets, such as the cells of an infinite CW complex. Both
hypotheses are needed: they are those under which the index spectral sequences converge
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequencePageXIsoGraded`).

## Main results

* `TauCeti.RowFiniteContinuationCocycle.quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap`:
  for cohomologically nonpositive coefficients and generator indices bounded below, a
  continuation map inducing an isomorphism of index spectral sequences on some page is a
  quasi-isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 5.5.1 and Comparison
  Theorem 5.2.12.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe uR uA uM uP

namespace RowFiniteContinuationCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {P Q : Type uP} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule hA ℳ dM) (hmP : ∀ x y, indP x ≤ indP y → mP.m x y = 0)
  (hmQ : ∀ x y, indQ x ≤ indQ y → mQ.m x y = 0)

/-- **The comparison theorem for row-finite continuation maps.** Let the coefficients be
cohomologically nonpositive and the generator indices on both sides be greater than some `a`. If
the morphism of index spectral sequences induced by a row-finite continuation cocycle with no
entries strictly increasing the index is an isomorphism on every object of some page `r ≥ 2`,
then its continuation map is a quasi-isomorphism. -/
theorem quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap
    (ν : RowFiniteContinuationCocycle mP mQ) (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0)
    (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {a : ℤ} (haP : ∀ x, a < indP x) (haQ : ∀ y, a < indQ y)
    (r : ℤ) (hr : 2 ≤ r)
    (hiso : ∀ pq, IsIso (((ν.indexSpectralSequenceMap hM hmP hmQ hν).hom r hr).f pq)) :
    QuasiIso (ν.continuationHom hM) := by
  rw [indexSpectralSequenceMap_eq, indexFiltrationMap_eq] at hiso
  refine (CochainComplex.quasiIso_filtrationFunctorMap_app_top_iff
    (hF := mP.indexSubobject_mono hM hmP) (hG := mQ.indexSubobject_mono hM hmQ) _
    (ν.factors_indexSubobject hM hmP hmQ hν)).1 <| (quasiIso_iff _).2 fun n ↦
      (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_
  -- In degrees `n - 1` and `n`, the graded pieces of index greater than `1 - n` vanish, and the
  -- filtrations vanish at every index at most `a`.
  exact CochainComplex.isIso_homologyMap_of_isIso_spectralSequence_page_of_exhaustive _ _ _ _ _ n
    (a := a) (b := 1 - n)
    (fun m _ _ i hi ↦ Subobject.isZero_homology_of_eq_bot _
      (mP.indexSubobject_eq_bot hM hmP fun x ↦ hi.trans_lt (haP x)) m)
    (fun m _ _ i hi ↦ Subobject.isZero_homology_of_eq_bot _
      (mQ.indexSubobject_eq_bot hM hmQ fun y ↦ hi.trans_lt (haQ y)) m)
    (fun m _ _ ↦ mP.exists_mem_range_indexSubobject_arrow_f hM hmP m)
    (fun m _ _ ↦ mQ.exists_mem_range_indexSubobject_arrow_f hM hmQ m)
    (fun m hm _ i hi ↦ ShortComplex.isZero_homology_of_isZero_X₂ _
      (mP.isZero_cokernel_indexSubobject_X hM hmP hℳ (by omega)))
    (fun m hm _ i hi ↦ ShortComplex.isZero_homology_of_isZero_X₂ _
      (mQ.isZero_cokernel_indexSubobject_X hM hmQ hℳ (by omega))) r hr hiso

end RowFiniteContinuationCocycle

end TauCeti
