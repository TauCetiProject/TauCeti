/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.SecondPageMap
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
import Mathlib.Data.Fintype.Order

/-!
# The comparison theorem for continuation maps

Let `ν` be a continuation cocycle from a twisting cocycle `mP` on a finite graded set `(P, ind)`
to a twisting cocycle `mQ` on a finite graded set `(Q, indQ)`, with no entries strictly increasing
the index, as for every continuation cocycle over an algebra concentrated in cohomological degrees
`≤ 0` (`TauCeti.ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`). Its continuation map
`ℳ ⊗ ⟨P⟩ → ℳ ⊗ ⟨Q⟩` preserves the index filtrations, which are finite since the generators are,
so the comparison theorem for filtered complexes applies to it: if the induced morphism of index
spectral sequences is an isomorphism on some page, the continuation map is a quasi-isomorphism
(`TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap`). No
hypothesis on the DG module `ℳ` is needed.

On the second page the morphism of index spectral sequences is the map induced on homology by the
classical continuation maps between the classical complexes with coefficients in the cohomology
of `ℳ` (`TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_three_f_comp_secondPageXIso_hom`).
So the continuation map is a quasi-isomorphism as soon as the classical continuation map is one in
every coefficient degree
(`TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_quasiIso_indexClassicalMap`), for
instance when it is so on the complexes of families in `H^k(ℳ)`
(`TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_quasiIso_indexCohomologyMap`). This is
how a chain map between twisted complexes given by a continuation cocycle, such as the map
comparing the DG Floer complex of a cotangent bundle with the DG Morse complex of its free loop
space, is shown to be a quasi-isomorphism from its effect on classical complexes with local
coefficients.

## Main results

* `TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap`: a
  continuation map inducing an isomorphism of index spectral sequences on some page is a
  quasi-isomorphism.
* `TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_quasiIso_indexClassicalMap`: a
  continuation map whose classical continuation maps are quasi-isomorphisms is a
  quasi-isomorphism.
* `TauCeti.ContinuationCocycle.quasiIso_continuationHom_of_quasiIso_indexCohomologyMap`: the same,
  for the classical continuation maps on families in the cohomology of the coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
* C. A. Weibel, *An Introduction to Homological Algebra*, Comparison Theorem 5.2.12.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

namespace ContinuationCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  (hM : IsDGRightModule h ℳ dM) {ν : ContinuationCocycle mP mQ}
  (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)

/-- **The comparison theorem for continuation maps.** If the morphism of index spectral sequences
induced by a continuation cocycle with no entries strictly increasing the index is an isomorphism
on every object of some page `r ≥ 2`, then its continuation map is a quasi-isomorphism. -/
theorem quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap (r : ℤ) (hr : 2 ≤ r)
    (hiso : ∀ pq, IsIso (((ν.indexSpectralSequenceMap hM hν).hom r hr).f pq)) :
    QuasiIso (ν.continuationHom hM) := by
  -- Below every generator index both index filtrations vanish, and above every generator index
  -- they are the whole twisted complexes.
  rw [indexSpectralSequenceMap_eq, indexFiltrationMap_eq] at hiso
  obtain ⟨a, ha⟩ := Finite.exists_ge (fun z : P ⊕ Q ↦ z.elim ind indQ)
  obtain ⟨b, hb⟩ := Finite.exists_le (fun z : P ⊕ Q ↦ z.elim ind indQ)
  exact CochainComplex.quasiIso_of_isIso_spectralSequence_page _ _ _
    (ν.factors_twistedIndexSubobject hM hν) (a := a - 1) (b := b)
    (mP.twistedIndexSubobject_eq_bot hM fun x ↦ (sub_one_lt a).trans_le (ha (.inl x)))
    (mQ.twistedIndexSubobject_eq_bot hM fun y ↦ (sub_one_lt a).trans_le (ha (.inr y)))
    (mP.twistedIndexSubobject_eq_top hM fun x ↦ hb (.inl x))
    (mQ.twistedIndexSubobject_eq_top hM fun y ↦ hb (.inr y)) r hr hiso

/-- **A continuation map is a quasi-isomorphism if its classical continuation maps are.** If the
classical continuation map of a continuation cocycle with no entries strictly increasing the index
is a quasi-isomorphism in every coefficient degree, then its continuation map is a
quasi-isomorphism: the morphism of index spectral sequences is then an isomorphism on the second
page. -/
theorem quasiIso_continuationHom_of_quasiIso_indexClassicalMap
    (hcl : ∀ k, QuasiIso (indexClassicalMap hM hν k)) : QuasiIso (ν.continuationHom hM) := by
  classical
  refine quasiIso_continuationHom_of_isIso_indexSpectralSequenceMap hM hν 3 (by norm_num)
    fun ⟨a, b⟩ ↦ ?_
  -- Through the identifications of the second pages with the homology of the classical
  -- complexes, the morphism at `(a, b)` is the map induced on homology by a classical
  -- continuation map.
  have e := indexSpectralSequenceMap_hom_three_f_comp_secondPageXIso_hom hM hν a b
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

/-- **A continuation map is a quasi-isomorphism if its classical continuation maps on cohomology
are.** If the classical continuation map on the complexes of families in the cohomology `H^k(ℳ)`
of the coefficients is a quasi-isomorphism for every `k`, then the continuation map is a
quasi-isomorphism. -/
theorem quasiIso_continuationHom_of_quasiIso_indexCohomologyMap
    (hcl : ∀ k, QuasiIso (indexCohomologyMap hM hν k)) : QuasiIso (ν.continuationHom hM) :=
  quasiIso_continuationHom_of_quasiIso_indexClassicalMap hM hν fun k ↦ by
    have := hcl k
    rw [← quasiIso_iff_comp_right _ (mQ.indexClassicalComplexIso hM k).hom,
      ← indexClassicalComplexIso_hom_comp_indexCohomologyMap]
    infer_instance

end ContinuationCocycle

end TauCeti
