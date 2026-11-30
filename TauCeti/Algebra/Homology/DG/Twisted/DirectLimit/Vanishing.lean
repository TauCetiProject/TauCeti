/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.DirectLimit
public import TauCeti.CategoryTheory.Functor.ProZero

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
the classical continuation map it induces on the second pages of the index spectral sequences
(`TauCeti.ContinuationCocycle.indexClassicalMap_eq_zero_of_forall_lt`).

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`) whose indices
escape upwards: every `i` has some `j ≥ i` such that every generator at `j` has larger index than
every generator at `i`. Then every term of the direct system of cohomology groups is killed by a
transition map, so the direct limit vanishes in every degree, for every coefficient module and with
no boundedness hypothesis on its cohomology
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor`). The same holds for the classical
homology (`TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor`) and, when
colimits of shape `ι` exist and are exact, for every term of the colimit of the index spectral
sequences from `E₂` on
(`TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X`).

This is the algebraic mechanism behind the vanishing of the symplectic homology of the ball. On
`D²ⁿ` a Hamiltonian `a |z|²` whose slope `a` is not a multiple of `π` has a single `1`-periodic
orbit, the origin, whose Conley–Zehnder index rises by `2n` each time the slope crosses a multiple
of `π`. The Floer complexes of these Hamiltonians, with coefficients in a differential graded local
system `𝓕`, therefore have indices escaping upwards, and the results here give
`SH_*(D²ⁿ; 𝓕) = 0` once they are assembled into a continuation system; that construction is not
made here. The route through the colimit spectral sequence, whose second page is the vanishing
classical symplectic homology with coefficients in the cohomology of `𝓕`, needs that cohomology to
be bounded for the spectral sequence to converge. The degree argument needs no hypothesis on `𝓕`:
it also covers `𝓕 = ⊕_{k ∈ ℤ} ℤ[k]`, whose cohomology is bounded neither below nor above.

## Main results

* `TauCeti.ContinuationCocycle.continuationHom_eq_zero_of_forall_lt`: a continuation cocycle into
  generators of strictly larger index induces the zero continuation map.
* `TauCeti.ContinuationCocycle.indexClassicalMap_eq_zero_of_forall_lt`: so is its classical
  continuation map.
* `TauCeti.ContinuationSystem.homologyFunctor_map_eq_zero_of_forall_lt`,
  `TauCeti.ContinuationSystem.indexClassicalHomologyFunctor_map_eq_zero_of_forall_lt`: the
  transition maps of a continuation system between such indices vanish.
* `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor`: the direct limit of a
  continuation system whose indices escape upwards is zero.
* `TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor`,
  `TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X`: so are the
  direct limit of its classical homology and its colimit spectral sequence from `E₂` on.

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

namespace ContinuationCocycle

variable {P Q : Type uP} [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}

include h𝒜 in
/-- **A continuation cocycle into generators of strictly larger index induces the zero continuation
map**, over an algebra concentrated in degrees `≤ 0`. -/
theorem continuationHom_eq_zero_of_forall_lt (ν : ContinuationCocycle mP mQ)
    (hind : ∀ x y, ind x < indQ y) : ν.continuationHom hM = 0 := by
  ext n : 1
  refine termHom_ext fun f ↦ ?_
  rw [continuationHom_f_apply]
  ext y
  simp [continuationMap_apply, ν.ν_eq_zero_of_lt_of_nonpos h𝒜 (hind _ y)]

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- **The classical continuation map into generators of strictly larger index is zero**: its matrix
`indexClassicalHom` in each degree `q` has no entries, since no generator of `mP` shares its index
with a generator of `mQ`. -/
theorem indexClassicalHom_eq_zero_of_forall_lt {ν : ContinuationCocycle mP mQ}
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hind : ∀ x y, ind x < indQ y) (k q : ℤ) :
    indexClassicalHom hM hν k q = 0 := by
  refine Pi.hom_ext _ _ fun y ↦ ?_
  have : IsEmpty {x : P // ind x = q} :=
    ⟨fun x ↦ (hind x.val y.val).ne (x.property.trans y.property.symm)⟩
  simp

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- **The classical continuation map into generators of strictly larger index is zero.** -/
theorem indexClassicalMap_eq_zero_of_forall_lt {ν : ContinuationCocycle mP mQ}
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hind : ∀ x y, ind x < indQ y) (k : ℤ) :
    indexClassicalMap hM hν k = 0 := by
  ext q : 1
  have hq := indexClassicalComplexXIso_inv_comp_indexClassicalMap_f hM hν k q
  rw [indexClassicalHom_eq_zero_of_forall_lt hM hν hind, Iso.inv_comp_eq, comp_zero,
    ← Iso.eq_comp_inv, zero_comp] at hq
  rw [hq, HomologicalComplex.zero_f]

end ContinuationCocycle

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι)

include h𝒜 in
/-- **The transition maps between strictly increasing indices vanish**: if every generator at `j`
has larger index than every generator at `i`, the map from the cohomology at `i` to the cohomology
at `j` is zero. -/
theorem homologyFunctor_map_eq_zero_of_forall_lt {i j : ι} (g : i ⟶ j)
    (hind : ∀ x y, S.ind i x < S.ind j y) (n : ℤ) : (S.homologyFunctor hM n).map g = 0 := by
  rw [homologyFunctor_map, ContinuationCocycle.continuationHom_eq_zero_of_forall_lt hM h𝒜 _ hind]
  -- The zero on the right is that of the `Zero` instance of morphisms of `ModuleCat`, which is
  -- definitionally the zero morphism of its preadditive structure produced by `homologyMap_zero`.
  exact HomologicalComplex.homologyMap_zero ..

/-- **The classical transition maps between strictly increasing indices vanish**: if every
generator at `j` has larger index than every generator at `i`, the map from the classical homology
at `i` to the classical homology at `j` is zero. -/
theorem indexClassicalHomologyFunctor_map_eq_zero_of_forall_lt {i j : ι} (g : i ⟶ j)
    (hind : ∀ x y, S.ind i x < S.ind j y) (k q : ℤ) :
    (S.indexClassicalHomologyFunctor hM h𝒜 k q).map g = 0 := by
  rw [indexClassicalHomologyFunctor_map,
    ContinuationCocycle.indexClassicalMap_eq_zero_of_forall_lt hM _ hind]
  -- As in `homologyFunctor_map_eq_zero_of_forall_lt`, the two zero morphisms of `ModuleCat` agree
  -- definitionally.
  exact HomologicalComplex.homologyMap_zero ..

include h𝒜 in
/-- **The direct limit of a continuation system whose indices escape upwards is zero**: if every
`i` has some `j ≥ i` such that every generator at `j` has larger index than every generator at
`i`, then every colimit of the cohomology of the system vanishes, in every degree and for every
coefficient module. The Floer complexes of the Hamiltonians `a |z|²` on the ball `D²ⁿ` have a
single generator whose index rises with the slope, which is how this gives `SH_*(D²ⁿ; 𝓕) = 0`. -/
theorem isZero_of_isColimit_homologyFunctor
    (hS : ∀ i, ∃ j, i ≤ j ∧ ∀ x y, S.ind i x < S.ind j y) (n : ℤ)
    {c : Cocone (S.homologyFunctor hM n)} (hc : IsColimit c) : IsZero c.pt :=
  Functor.isZero_of_isColimit_of_forall_exists (fun i ↦
    have ⟨j, hij, hind⟩ := hS i
    ⟨j, homOfLE hij, S.homologyFunctor_map_eq_zero_of_forall_lt hM h𝒜 _ hind n⟩) hc

/-- **The direct limit of the classical homology of a continuation system whose indices escape
upwards is zero**: the second page of the colimit spectral sequence vanishes. -/
theorem isZero_of_isColimit_indexClassicalHomologyFunctor
    (hS : ∀ i, ∃ j, i ≤ j ∧ ∀ x y, S.ind i x < S.ind j y) (k q : ℤ)
    {c : Cocone (S.indexClassicalHomologyFunctor hM h𝒜 k q)} (hc : IsColimit c) : IsZero c.pt :=
  Functor.isZero_of_isColimit_of_forall_exists (fun i ↦
    have ⟨j, hij, hind⟩ := hS i
    ⟨j, homOfLE hij, S.indexClassicalHomologyFunctor_map_eq_zero_of_forall_lt hM h𝒜 _ hind k q⟩)
    hc

/-- **The colimit spectral sequence of a continuation system whose indices escape upwards is zero
from `E₂` on**: every term of every page from the second (page `3` in Mathlib's numbering) of the
colimit of the index spectral sequences vanishes. -/
theorem isZero_colimit_indexSpectralSequenceFunctor_page_X
    [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
    [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]
    (hS : ∀ i, ∃ j, i ≤ j ∧ ∀ x y, S.ind i x < S.ind j y) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) :
    IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r hr).X pq) := by
  induction r, hr using Int.leInduction generalizing pq with
  | base =>
    -- On `E₂` each term is the direct limit of the classical homology.
    exact S.isZero_of_isColimit_indexClassicalHomologyFunctor hM h𝒜 hS _ _
      (S.isColimitColimitSecondPageXCocone hM h𝒜 pq.1 pq.2)
  | succ r hr ih =>
    -- Each later term is the homology of the previous page at the same position.
    exact (ShortComplex.isZero_homology_of_isZero_X₂ _ (ih pq)).of_iso
      ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).iso r (r + 1) pq).symm

end ContinuationSystem

end TauCeti
