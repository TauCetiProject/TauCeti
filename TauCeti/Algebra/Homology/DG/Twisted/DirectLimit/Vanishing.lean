/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.DirectLimit
public import TauCeti.CategoryTheory.Functor.ProZero

import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

/-!
# Direct limits of continuation systems whose indices escape upwards

Let `(𝒜, d)` be a differential graded algebra concentrated in cohomological degrees `≤ 0`, as
the cubical chains on a loop space are, and `(ℳ, dM)` a differential graded right module over
it. An entry `ν x y` of a continuation cocycle lies in degree `ind y - ind x`, so it vanishes as
soon as the index of `y` exceeds that of `x`
(`TauCeti.ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`): continuation maps never raise the
index. Hence a continuation cocycle from `m` to `m'` in which every generator of `m'` has
larger index than every generator of `m` is zero, and so are the continuation map it induces on
the twisted complexes (`TauCeti.ContinuationCocycle.continuationHom_eq_zero_of_forall_lt`) and
the classical continuation map it induces on the classical complexes, whose homology is the map on
the second pages of the index spectral sequences
(`TauCeti.ContinuationCocycle.indexClassicalMap_eq_zero_of_forall_ne`).

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`) whose indices
escape upwards: every `i` has some `j ≥ i` such that every generator at `j` has larger index than
every generator at `i`. Then every term of the direct system of cohomology groups is killed by a
transition map, so the direct limit vanishes in every degree, for every coefficient module and with
no boundedness hypothesis on its cohomology
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor`). The classical homology only
needs every `i` to have some `j ≥ i` whose generators share no index with those at `i`; its direct
limit then vanishes (`TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor`)
and, when colimits of shape `ι` exist and are exact, so does every term of the colimit of the index
spectral sequences from `E₂` on
(`TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X`).

This is the algebraic mechanism behind the vanishing of the symplectic homology of the ball. On
`D²ⁿ` a Hamiltonian `a |z|²` whose slope `a` is not a multiple of `π` has a single `1`-periodic
orbit, the origin, whose Conley–Zehnder index rises by `2n` each time the slope crosses a multiple
of `π`. The Floer complexes of these Hamiltonians, with coefficients in a differential graded local
system `𝓕`, therefore have indices escaping upwards, and the results here give
`SH_*(D²ⁿ; 𝓕) = 0` once they are assembled into a continuation system, which is done for the
mod-two counts in `TauCeti.Geometry.Symplectic.Complex.ImInner.BallSymplecticHomology.FloerSystem`.
The route through the colimit spectral sequence, whose second page is the vanishing
classical symplectic homology with coefficients in the cohomology of `𝓕`, needs that cohomology to
be bounded for the spectral sequence to converge. The degree argument needs no hypothesis on `𝓕`:
it also covers `𝓕 = ⊕_{k ∈ ℤ} ℤ[k]`, whose cohomology is bounded neither below nor above.

## Main results

* `TauCeti.ContinuationSystem.homologyFunctor_map_eq_zero_of_forall_lt`,
  `TauCeti.ContinuationSystem.indexClassicalHomologyFunctor_map_eq_zero_of_forall_ne`: the
  transition maps of a continuation system between such indices vanish.
* `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor`: the direct limit of a
  continuation system whose indices escape upwards is zero.
* `TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor`,
  `TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X`: so are the
  direct limit of its classical homology and its colimit spectral sequence from `E₂` on.
* `TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X_of_isZero_colimit`:
  for any continuation system, a term of the colimit spectral sequence vanishes from `E₂` on
  when the corresponding direct limit of classical homology does.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.7 (symplectic homology with DG
  coefficients and its spectral sequence, Theorem 3.49).
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3 (the direct limit over slopes, and the symplectic cohomology of the ball).
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι)

include h𝒜 in
/-- **The transition maps between strictly increasing indices vanish**: if every generator at `j`
has larger index than every generator at `i`, the map from the cohomology at `i` to the cohomology
at `j` is zero. -/
theorem homologyFunctor_map_eq_zero_of_forall_lt {i j : ι} (g : i ⟶ j)
    (hind : ∀ x y, S.ind i x < S.ind j y) (n : ℤ) : (S.homologyFunctor hM n).map g = 0 := by
  rw [homologyFunctor_map, ContinuationCocycle.continuationHom_eq_zero_of_forall_lt _ hM h𝒜 hind]
  -- The zero on the right is that of the `Zero` instance of morphisms of `ModuleCat`, which is
  -- definitionally the zero morphism of its preadditive structure produced by `homologyMap_zero`.
  exact HomologicalComplex.homologyMap_zero ..

/-- **The classical transition maps between disjoint indices vanish**: if no generator at `j`
has the index of a generator at `i`, the map from the classical homology at `i` to the classical
homology at `j` is zero. -/
theorem indexClassicalHomologyFunctor_map_eq_zero_of_forall_ne {i j : ι} (g : i ⟶ j)
    (hind : ∀ x y, S.ind i x ≠ S.ind j y) (k q : ℤ) :
    (S.indexClassicalHomologyFunctor hM h𝒜 k q).map g = 0 := by
  rw [indexClassicalHomologyFunctor_map,
    ContinuationCocycle.indexClassicalMap_eq_zero_of_forall_ne hM _ hind]
  -- As in `homologyFunctor_map_eq_zero_of_forall_lt`, the two zero morphisms of `ModuleCat` agree
  -- definitionally.
  exact HomologicalComplex.homologyMap_zero ..

include h𝒜 in
/-- **The direct limit of a continuation system whose indices escape upwards is zero**: if every
`i` has some `j ≥ i` such that every generator at `j` has larger index than every generator at
`i`, then every colimit of the cohomology of the system vanishes, in every degree and for every
coefficient module. The Floer complexes of the Hamiltonians `a |z|²` on the ball `D²ⁿ` have a
single generator whose index rises with the slope. Their mod-two counts are assembled into a
continuation system in
`TauCeti.Geometry.Symplectic.Complex.ImInner.BallSymplecticHomology.FloerSystem`, and this theorem
gives `SH_*(D²ⁿ; 𝓕) = 0` for it. -/
theorem isZero_of_isColimit_homologyFunctor
    (hS : ∀ i, ∃ j, i ≤ j ∧ ∀ x y, S.ind i x < S.ind j y) (n : ℤ)
    {c : Cocone (S.homologyFunctor hM n)} (hc : IsColimit c) : IsZero c.pt :=
  Functor.isZero_of_isColimit_of_forall_exists (fun i ↦
    have ⟨j, hij, hind⟩ := hS i
    ⟨j, homOfLE hij, S.homologyFunctor_map_eq_zero_of_forall_lt hM h𝒜 _ hind n⟩) hc

/-- **The direct limit of the classical homology of a continuation system whose indices escape
upwards is zero**: if every `i` has some `j ≥ i` whose generators share no index with those at `i`,
then every colimit of the classical homology of the system vanishes, in every bidegree. -/
theorem isZero_of_isColimit_indexClassicalHomologyFunctor
    (hS : ∀ i, ∃ j, i ≤ j ∧ ∀ x y, S.ind i x ≠ S.ind j y) (k q : ℤ)
    {c : Cocone (S.indexClassicalHomologyFunctor hM h𝒜 k q)} (hc : IsColimit c) : IsZero c.pt :=
  Functor.isZero_of_isColimit_of_forall_exists (fun i ↦
    have ⟨j, hij, hind⟩ := hS i
    ⟨j, homOfLE hij, S.indexClassicalHomologyFunctor_map_eq_zero_of_forall_ne hM h𝒜 _ hind k q⟩)
    hc

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- The colimit spectral sequence vanishes at `pq` on every page `r ≥ 3` (its `E₂` on) when the
direct limit of the classical homologies in coefficient degree `pq.1 + 2 * pq.2 + 1` vanishes in
index `pq.2 + 1`. -/
theorem isZero_colimit_indexSpectralSequenceFunctor_page_X_of_isZero_colimit (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hcl : IsZero (colimit
      (S.indexClassicalHomologyFunctor hM h𝒜 (pq.1 + 2 * pq.2 + 1) (pq.2 + 1)))) :
    IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r hr).X pq) :=
  -- On `E₂` each term is the direct limit of the classical homology, and zero terms stay zero.
  (colimit (S.indexSpectralSequenceFunctor hM h𝒜)).isZero_page_X_of_le le_rfl
    (hcl.of_iso
      ((S.isColimitColimitSecondPageXCocone hM h𝒜 pq.1 pq.2).coconePointUniqueUpToIso
        (colimit.isColimit _))) r hr

/-- **The colimit spectral sequence of a continuation system whose indices escape upwards is zero
from `E₂` on**: if every `i` has some `j ≥ i` whose generators share no index with those at `i`,
then every term of every page from the second (page `3` in Mathlib's numbering) of the colimit of
the index spectral sequences vanishes. -/
theorem isZero_colimit_indexSpectralSequenceFunctor_page_X
    (hS : ∀ i, ∃ j, i ≤ j ∧ ∀ x y, S.ind i x ≠ S.ind j y) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) :
    IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r hr).X pq) :=
  S.isZero_colimit_indexSpectralSequenceFunctor_page_X_of_isZero_colimit hM h𝒜 r hr pq
    (S.isZero_of_isColimit_indexClassicalHomologyFunctor hM h𝒜 hS _ _ (colimit.isColimit _))

end Colimit

end ContinuationSystem

end TauCeti
