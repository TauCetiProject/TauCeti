/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.DirectLimit
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Exhaustive
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Convergence of the index spectral sequence of a continuation system

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`), over a
differential graded algebra concentrated in cohomological degrees `≤ 0`, with coefficients in a
differential graded right module `ℳ`. The index spectral sequences of its twisted complexes, from
`E₂` on, form a functor on `ι` (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor`), whose
colimit has as second page the direct limit of the classical homologies
(`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`). This file identifies the later
pages of the colimit with the direct limit of the graded pieces of the abutments, under bounds
stronger than condition (A) of Barraud–Damian–Humilière–Oancea, Theorem 3.49(ii): the cohomology of
the coefficients vanishes in positive degrees (in homological grading, `H(ℳ)` is bounded below),
as in condition (A), and the generators of all the twisted complexes of the system have index
greater than a common bound `a`, where condition (A) only bounds the classical homologies of the
stages.

* For a single twisting cocycle whose generators have index greater than `a`, with such
  coefficients, the index spectral sequence converges strongly: on every page `r ≥ 2` with
  `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the object at `(p, q)` is the graded piece
  `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted complex
  (`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`, in
  `TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence`). The bound on `r` depends on `a` and
  `(p, q)` only, not on the largest index of a generator. Continuation maps induce, through
  these isomorphisms, the maps on the graded pieces
  (`TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom`). This
  isomorphism, like its dual below, is an instance of
  `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`, which only asks for the
  vanishing of the cohomology of a stage `F_{q-r+2}` and of the graded pieces `F_{i+1} / F_i`
  with `q + r - 1 ≤ i`; its naturality is
  `TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom`,
  and its system-level form is
  `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero`.
* The graded pieces of the abutments of a continuation system form a functor on `ι`
  (`TauCeti.ContinuationSystem.indexAbutmentGradedFunctor`), with no hypothesis on the coefficients
  or the indices: the continuation cocycles compose only up to homotopy, but any homotopy, even
  one that does not preserve the index filtrations, induces the same maps on the graded pieces of
  the abutments
  (`CochainComplex.abutmentGradedMap_spectralObjectMap_filtrationFunctorMap_eq_of_homotopy`).
* Under these bounds, on every such page `r ≥ 3` the strong convergence
  isomorphisms form a natural isomorphism between the terms at `(p, q)` of the index spectral
  sequences and the graded pieces in degree `p + q`
  (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`). So when
  colimits of shape `ι` of modules exist and are exact, as filtered colimits are, the term at
  `(p, q)` of page `r` of the colimit spectral sequence is the direct limit of the graded pieces
  `F_{q+1} H^{p+q} / F_q H^{p+q}` of the stages
  (`TauCeti.ContinuationSystem.isColimitColimitPageXAbutmentGradedCocone`, which takes any such
  natural isomorphism).
* That direct limit is the graded piece of a filtration of the direct limit of the cohomology, so
  the colimit spectral sequence converges to the direct limit. The pieces `F_q H^n` of the stages
  form a functor on `ι` (`TauCeti.ContinuationSystem.indexAbutmentFiltrationFunctor`),
  and their embeddings into the cohomology a natural transformation into the cohomology functor
  (`TauCeti.ContinuationSystem.indexAbutmentFiltrationι`). Taking direct limits commutes with
  taking the graded pieces, since colimits commute with cokernels
  (`TauCeti.ContinuationSystem.isColimitCokernelColimMapAbutmentGradedCocone`); with exact
  colimits the direct limits `colim F_q H^n` embed into the direct limit of the cohomology, and
  the term at `(p, q)` of page `r` of the colimit spectral sequence is the graded piece
  `colim F_{q+1} H^{p+q} / colim F_q H^{p+q}` of the filtration they form
  (`TauCeti.ContinuationSystem.colimitPageXIsoCokernelColimMap`). This filtration is bounded
  below, vanishing for `q ≤ a`
  (`TauCeti.ContinuationSystem.isZero_colimit_indexAbutmentFiltrationFunctor`), and exhaustive,
  each twisted complex having finitely many generators
  (`TauCeti.ContinuationSystem.iSup_range_colimMap_indexAbutmentFiltrationι`). With exact
  colimits, the short exact sequences `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` of the
  stages (`TauCeti.ContinuationSystem.indexAbutmentGradedShortComplex`) stay short exact in the
  direct limit, so the direct limits `colim F_q H^n` increase with `q`.

The dual bounds, stronger than condition (B) of the same theorem in the same way, give the same
convergence. Suppose that the cohomology of the coefficients vanishes in degrees `< k₀` (in
homological grading, `H(ℳ)` is bounded above) and that the generators of all the twisted complexes
of the system have index at most a common bound `b`.

* On every page `r ≥ 3` with `b ≤ q + r - 1` and `p + 2q + 3 < k₀ + r`, the strong convergence
  isomorphisms `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove` are
  natural in continuation cocycles
  (`ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIndBoundedAbove_hom`)
  and form a natural isomorphism between the terms at `(p, q)` of the index spectral sequences of
  the system and the graded pieces in degree `p + q`
  (`ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove`).
* With exact colimits, the term at `(p, q)` of such a page of the colimit spectral sequence is the
  graded piece `colim F_{q+1} H^{p+q} / colim F_q H^{p+q}` of the filtration of the direct limit
  (`TauCeti.ContinuationSystem.colimitPageXIsoCokernelColimMap` applied to this natural
  isomorphism).
* In each degree `n` that filtration is finite: it vanishes for `n + q < k₀`
  (`TauCeti.ContinuationSystem.isZero_colimit_indexAbutmentFiltrationFunctor_of_add_lt`), and for
  `b ≤ q` the direct limit of the pieces `F_q H^n` is the whole direct limit of the cohomology
  (`TauCeti.ContinuationSystem.isIso_colimMap_indexAbutmentFiltrationι`).

For a system of Floer complexes of Hamiltonians of increasing slopes with coefficients in a DG local
system, the direct limit of the cohomologies of the stages is symplectic homology with DG
coefficients. Without the common bound `a`, the colimit of the graded pieces need not recover the
direct limit: for the system of powers of a cycle `u` of degree `-1`, the pages of the colimit
spectral sequence
(`TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X_powers`) and the
colimit of the graded pieces both vanish, while the direct limit does not
(`TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers_addMonoidAlgebra`).

## Main definitions

* `TauCeti.ContinuationSystem.indexAbutmentGradedFunctor`: the graded pieces of the abutments of a
  continuation system, as a functor on `ι`.
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero`:
  when the cohomology of the index filtration vanishes at both ends, a term of a late page at a
  stage is the graded piece of its abutment.
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero`:
  under the same vanishing at every stage, the terms of a late page of the index spectral
  sequences are naturally the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`,
  `ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove`:
  the same when the cohomology of the coefficients is bounded as in condition (A) and the
  generators of all the stages additionally have index greater than a common bound, stronger than
  the bound of condition (A) on the classical homologies; and under the dual bounds for
  coefficients cohomologically bounded below and indices bounded above by a common bound.
* `TauCeti.ContinuationSystem.colimitPageXAbutmentGradedCocone`: the term of a late page of the
  colimit spectral sequence, as a cocone over the graded pieces.
* `TauCeti.ContinuationSystem.indexAbutmentFiltrationFunctor`: the pieces `F_q H^n` of the
  filtrations of the abutments of a continuation system, as a functor on `ι`, with the inclusions
  `TauCeti.ContinuationSystem.indexAbutmentFiltrationMap`, the embeddings
  `TauCeti.ContinuationSystem.indexAbutmentFiltrationι` into the cohomology and the projections
  `TauCeti.ContinuationSystem.indexAbutmentGradedπ` onto the graded pieces.
* `TauCeti.ContinuationSystem.indexAbutmentGradedShortComplex`: the short exact sequence
  `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` of functors on `ι`.
* `TauCeti.ContinuationSystem.cokernelColimMapAbutmentGradedCocone`: the graded piece
  `colim F_{q+1} H^n / colim F_q H^n` of the filtration of the direct limit, as a cocone over the
  graded pieces of the stages.
* `TauCeti.ContinuationSystem.colimitPageXIsoCokernelColimMap`: given the natural isomorphism of
  either set of bounds, a term of a late page of the colimit spectral sequence is a
  graded piece of the filtration of the direct limit.

## Main results

* `TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom`:
  naturality of strong convergence in continuation cocycles.
* `TauCeti.ParametrizedCocycle.abutmentGradedMap_indexFiltrationMap_eq`: homotopic continuation
  cocycles induce the same maps on the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.isColimitColimitPageXAbutmentGradedCocone`: the late pages of the
  colimit spectral sequence are the direct limits of the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.isColimitCokernelColimMapAbutmentGradedCocone`: direct limits
  commute with the graded pieces of the filtrations of the abutments.
* `TauCeti.ContinuationSystem.isZero_colimit_indexAbutmentFiltrationFunctor`,
  `TauCeti.ContinuationSystem.iSup_range_colimMap_indexAbutmentFiltrationι`: the filtration of the
  direct limit is bounded below and exhaustive.
* `TauCeti.ContinuationSystem.shortExact_map_colim_indexAbutmentGradedShortComplex`: the direct
  limit of the short exact sequences `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` is short
  exact when colimits of shape `ι` are exact.
* `TauCeti.ContinuationSystem.isZero_colimit_indexAbutmentFiltrationFunctor_of_add_lt`,
  `TauCeti.ContinuationSystem.isIso_colimMap_indexAbutmentFiltrationι`: for coefficients
  cohomologically bounded below and indices bounded above, the filtration of the direct limit is
  finite in each degree.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.7, Theorem 3.49.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 2.6.15 (filtered colimits of modules are exact) and Theorem 5.5.1 (convergence of the
  spectral sequence of an exhaustive filtration bounded below).
-/

public section

open CategoryTheory Limits Abelian.SpectralObject

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

namespace ContinuationCocycle

variable {P Q : Type uP} [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  (hM : IsDGRightModule h ℳ dM)

/-- **Strong convergence is natural in continuation cocycles.** Through the strong convergence
isomorphisms `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`, the morphism of
index spectral sequences of a continuation cocycle `ν` is, on the object at `(p, q)`, the map
induced by the continuation map on the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the
filtrations of the cohomology. -/
@[reassoc]
theorem indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hP₀ : IsZero ((mP.twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (hP₃ : ∀ i, pq.2 + r - 1 ≤ i → IsZero ((cokernel (Subobject.ofLE (mP.twistedIndexSubobject hM i)
      (mP.twistedIndexSubobject hM (i + 1))
      (mP.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology (pq.1 + pq.2 - 1)))
    (hQ₀ : IsZero ((mQ.twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (hQ₃ : ∀ i, pq.2 + r - 1 ≤ i → IsZero ((cokernel (Subobject.ofLE (mQ.twistedIndexSubobject hM i)
      (mQ.twistedIndexSubobject hM (i + 1))
      (mQ.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology (pq.1 + pq.2 - 1))) :
    ((ν.indexSpectralSequenceMap hM hν).hom r hr).f pq ≫
        (mQ.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq hQ₀ hQ₃).hom =
      (mP.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq hP₀ hP₃).hom ≫
        abutmentGradedMap (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hν)) pq.2
          (pq.1 + pq.2) := by
  rw [indexSpectralSequenceMap_eq, TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero_eq,
    TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero_eq]
  exact CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive_hom_naturality _ _ _ _
    (ν.indexFiltrationMap hM hν) r hr pq _ _ _ _ _ _

/-- **Strong convergence for coefficients with cohomology in degrees `≤ 0` is natural in
continuation cocycles.** Through the strong convergence isomorphisms
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`, the morphism of index spectral
sequences of a continuation cocycle `ν` is, on the object at `(p, q)`, the map induced by the
continuation map on the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the
cohomology. -/
@[reassoc]
theorem indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)
    (hH : ∀ k, 0 < k → hM.cohomologyGrading k = ⊥) {a : ℤ} (hP : ∀ x, a < ind x)
    (hQ : ∀ y, a < indQ y) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    ((ν.indexSpectralSequenceMap hM hν).hom r hr).f pq ≫
        (mQ.indexSpectralSequencePageXIsoGraded hM hH hQ r hr pq hra hrb).hom =
      (mP.indexSpectralSequencePageXIsoGraded hM hH hP r hr pq hra hrb).hom ≫
        abutmentGradedMap (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hν)) pq.2
          (pq.1 + pq.2) := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGraded_eq,
    TwistingCocycle.indexSpectralSequencePageXIsoGraded_eq]
  exact indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom hM ν hν r hr pq _ _ _ _

/-- **Strong convergence for coefficients cohomologically bounded below and indices bounded above
is natural in continuation cocycles.**
Through the strong convergence isomorphisms
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove`, the morphism of
index spectral sequences of a continuation cocycle `ν` is, on the object at `(p, q)`, the map
induced by the continuation map on the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the
filtrations of the cohomology. -/
@[reassoc]
theorem indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIndBoundedAbove_hom
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {k₀ : ℤ}
    (hH : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥) {b : ℤ} (hP : ∀ x, ind x ≤ b)
    (hQ : ∀ y, indQ y ≤ b) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    ((ν.indexSpectralSequenceMap hM hν).hom r hr).f pq ≫
        (mQ.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove hM hH hQ r hr pq hrb hrk).hom =
      (mP.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove hM hH hP r hr pq hrb hrk).hom ≫
        abutmentGradedMap (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hν)) pq.2
          (pq.1 + pq.2) := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove_eq,
    TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove_eq]
  exact indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom hM ν hν r hr pq _ _ _ _

/-- **Continuation maps restrict to the pieces of the filtrations of the cohomology.** For a
continuation cocycle `ν` with no entries strictly increasing the index, the map that `ν` induces on
the pieces `F_q H^n` of the filtrations of the abutments, followed by the embedding of `F_q H^n`
into the cohomology `H^n` of the twisted complex, is the embedding followed by the map `H^n(ν)`
that the continuation map induces on cohomology. -/
@[reassoc]
theorem opcyclesMapOfHom_indexFiltrationMap_comp_abutmentFiltrationι
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (q n : ℤ) :
    opcyclesMapOfHom (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hν))
        (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n ≫
      (CochainComplex.spectralObject (mQ.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι
        q n ≫ (CochainComplex.filtrationAbutmentIso _ _ n).hom =
    ((CochainComplex.spectralObject (mP.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι
        q n ≫ (CochainComplex.filtrationAbutmentIso _ _ n).hom) ≫
      HomologicalComplex.homologyMap (ν.continuationHom hM) n := by
  rw [abutmentFiltrationι_naturality_assoc, indexFiltrationMap_eq,
    CochainComplex.spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom,
    Category.assoc]

end ContinuationCocycle

namespace ParametrizedCocycle

variable {P Q : Type uP} [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {ν₀ ν₁ : ContinuationCocycle mP mQ}

/-- **Homotopic continuation cocycles induce the same maps on the graded pieces of the
abutments.** Continuation cocycles joined by a parametrized cocycle, with no entries strictly
increasing the index, induce the same maps `F_{q+1} H^n / F_q H^n ⟶ F_{q+1} H^n / F_q H^n` on the
graded pieces of the filtrations of the cohomology of the twisted complexes, with no condition on
how far the homotopy raises the index. -/
theorem abutmentGradedMap_indexFiltrationMap_eq (η : ParametrizedCocycle ν₀ ν₁)
    (hM : IsDGRightModule h ℳ dM) (hν₀ : ∀ x y, ind x < indQ y → ν₀.ν x y = 0)
    (hν₁ : ∀ x y, ind x < indQ y → ν₁.ν x y = 0) (q n : ℤ) :
    abutmentGradedMap (CochainComplex.spectralObjectMap (ν₀.indexFiltrationMap hM hν₀)) q n =
      abutmentGradedMap (CochainComplex.spectralObjectMap (ν₁.indexFiltrationMap hM hν₁)) q n := by
  rw [ContinuationCocycle.indexFiltrationMap_eq, ContinuationCocycle.indexFiltrationMap_eq]
  exact (CochainComplex.abutmentGradedMap_spectralObjectMap_filtrationFunctorMap_eq_of_homotopy
    (η.homotopy hM) q n).symm

/-- **Homotopic continuation cocycles induce the same maps on the filtrations of the abutments.**
Continuation cocycles joined by a parametrized cocycle, with no entries strictly increasing the
index, induce the same maps `F_q H^n ⟶ F_q H^n` on the pieces of the filtrations of the cohomology
of the twisted complexes, with no condition on how far the homotopy raises the index. -/
theorem opcyclesMapOfHom_indexFiltrationMap_eq (η : ParametrizedCocycle ν₀ ν₁)
    (hM : IsDGRightModule h ℳ dM) (hν₀ : ∀ x y, ind x < indQ y → ν₀.ν x y = 0)
    (hν₁ : ∀ x y, ind x < indQ y → ν₁.ν x y = 0) (q n : ℤ) :
    opcyclesMapOfHom (CochainComplex.spectralObjectMap (ν₀.indexFiltrationMap hM hν₀))
        (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n =
      opcyclesMapOfHom (CochainComplex.spectralObjectMap (ν₁.indexFiltrationMap hM hν₁))
        (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n := by
  rw [ContinuationCocycle.indexFiltrationMap_eq, ContinuationCocycle.indexFiltrationMap_eq]
  exact (CochainComplex.opcyclesMapOfHom_spectralObjectMap_filtrationFunctorMap_eq_of_homotopy
    (η.homotopy hM) q n).symm

end ParametrizedCocycle

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι)
  (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- **The graded pieces of the abutments of a continuation system**, as a functor on `ι`: `i` goes
to the graded piece `F_{q+1} H^n / F_q H^n` of the filtration of the cohomology of the twisted
complex of `m i`, and `i ≤ j` to the map induced by the continuation cocycle `ν`. It is a functor
because homotopic continuation cocycles induce the same maps on the graded pieces of the
abutments. The body is exposed because the statements of `indexAbutmentGradedFunctor_obj` and
`indexAbutmentGradedFunctor_map` only typecheck by unfolding its values. -/
@[expose]
noncomputable def indexAbutmentGradedFunctor (q n : ℤ) : ι ⥤ ModuleCat.{max uP uM} R where
  obj i := cokernel ((CochainComplex.spectralObject
    ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n)
  map g := abutmentGradedMap (CochainComplex.spectralObjectMap
    ((S.ν (leOfHom g)).indexFiltrationMap hM
      fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜)) q n
  map_id i := by
    obtain ⟨η⟩ := S.nonempty_refl i
    refine (η.abutmentGradedMap_indexFiltrationMap_eq hM
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) _ q n).symm.trans ?_
    rw [ContinuationCocycle.indexFiltrationMap_refl, CochainComplex.spectralObjectMap_id,
      abutmentGradedMap_id]
  map_comp g g' := by
    obtain ⟨η⟩ := S.nonempty_comp (leOfHom g) (leOfHom g')
    refine (η.abutmentGradedMap_indexFiltrationMap_eq hM
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) _ q n).symm.trans ?_
    rw [ContinuationCocycle.indexFiltrationMap_comp hM _ _
        (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜)
        (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜),
      CochainComplex.spectralObjectMap_comp, abutmentGradedMap_comp]

/-- The value of `indexAbutmentGradedFunctor` at `i` is the graded piece `F_{q+1} H^n / F_q H^n`
of the filtration of the cohomology of the twisted complex of `m i`. -/
@[simp]
theorem indexAbutmentGradedFunctor_obj (q n : ℤ) (i : ι) :
    (S.indexAbutmentGradedFunctor hM h𝒜 q n).obj i =
      cokernel ((CochainComplex.spectralObject
        ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n) :=
  (rfl)

/-- The maps of `indexAbutmentGradedFunctor` are induced by the continuation cocycles. -/
@[simp]
theorem indexAbutmentGradedFunctor_map (q n : ℤ) {i j : ι} (g : i ⟶ j) :
    (S.indexAbutmentGradedFunctor hM h𝒜 q n).map g =
      abutmentGradedMap (CochainComplex.spectralObjectMap ((S.ν (leOfHom g)).indexFiltrationMap hM
        fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜)) q n :=
  (rfl)

/-- **The filtrations of the abutments of a continuation system**, as a functor on `ι`: `i` goes to
the piece `F_q H^n` of the filtration of the cohomology of the twisted complex of `m i`, and
`i ≤ j` to the map induced by the continuation cocycle `ν`. It is a functor because homotopic
continuation cocycles induce the same maps on these pieces. The body is exposed because the
statements of `indexAbutmentFiltrationFunctor_obj` and `indexAbutmentFiltrationFunctor_map` only
typecheck by unfolding its values. -/
@[expose]
noncomputable def indexAbutmentFiltrationFunctor (q n : ℤ) : ι ⥤ ModuleCat.{max uP uM} R where
  obj i := (CochainComplex.spectralObject
    ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltration q n
  map g := opcyclesMapOfHom (CochainComplex.spectralObjectMap
    ((S.ν (leOfHom g)).indexFiltrationMap hM
      fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜))
    (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n
  map_id i := by
    obtain ⟨η⟩ := S.nonempty_refl i
    refine (η.opcyclesMapOfHom_indexFiltrationMap_eq hM
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) _ q n).symm.trans ?_
    rw [ContinuationCocycle.indexFiltrationMap_refl, CochainComplex.spectralObjectMap_id,
      opcyclesMapOfHom_id]
  map_comp g g' := by
    obtain ⟨η⟩ := S.nonempty_comp (leOfHom g) (leOfHom g')
    refine (η.opcyclesMapOfHom_indexFiltrationMap_eq hM
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) _ q n).symm.trans ?_
    rw [ContinuationCocycle.indexFiltrationMap_comp hM _ _
        (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜)
        (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜),
      CochainComplex.spectralObjectMap_comp, opcyclesMapOfHom_comp]

/-- The value of `indexAbutmentFiltrationFunctor` at `i` is the piece `F_q H^n` of the filtration
of the cohomology of the twisted complex of `m i`. -/
@[simp]
theorem indexAbutmentFiltrationFunctor_obj (q n : ℤ) (i : ι) :
    (S.indexAbutmentFiltrationFunctor hM h𝒜 q n).obj i =
      (CochainComplex.spectralObject
        ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltration q n :=
  (rfl)

/-- The maps of `indexAbutmentFiltrationFunctor` are induced by the continuation cocycles. -/
@[simp]
theorem indexAbutmentFiltrationFunctor_map (q n : ℤ) {i j : ι} (g : i ⟶ j) :
    (S.indexAbutmentFiltrationFunctor hM h𝒜 q n).map g =
      opcyclesMapOfHom (CochainComplex.spectralObjectMap ((S.ν (leOfHom g)).indexFiltrationMap hM
        fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜))
        (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n :=
  (rfl)

/-- The inclusions `F_q H^n ⟶ F_{q+1} H^n` of the pieces of the filtrations of the abutments of a
continuation system, as a natural transformation. The body is exposed because the cokernels of its
components are the values of `indexAbutmentGradedFunctor` only by unfolding them. -/
@[expose]
noncomputable def indexAbutmentFiltrationMap (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 q n ⟶ S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n
    where
  app i := (CochainComplex.spectralObject
    ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n
  naturality _ _ _ := (abutmentFiltrationMap_naturality _ q n).symm

/-- The components of `indexAbutmentFiltrationMap` are the inclusions `F_q H^n ⟶ F_{q+1} H^n`. -/
@[simp]
theorem indexAbutmentFiltrationMap_app (q n : ℤ) (i : ι) :
    (S.indexAbutmentFiltrationMap hM h𝒜 q n).app i = (CochainComplex.spectralObject
      ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n :=
  (rfl)

/-- The embeddings `F_q H^n ⟶ H^n` of the pieces of the filtrations of the abutments into the
cohomology of the twisted complexes, as a natural transformation into the cohomology functor of
the continuation system. -/
noncomputable def indexAbutmentFiltrationι (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 q n ⟶ S.homologyFunctor hM n where
  -- The codomain is ascribed so that the composite is formed in the cohomology of the twisted
  -- complex, not in the value of `homologyFunctor`, which instance search cannot unfold.
  app i := ((CochainComplex.spectralObject
      ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι q n ≫
    (CochainComplex.filtrationAbutmentIso _ _ n).hom :
      _ ⟶ ((S.m i).twistedCochainComplex dM hM).homology n)
  naturality _ _ g :=
    (S.ν (leOfHom g)).opcyclesMapOfHom_indexFiltrationMap_comp_abutmentFiltrationι hM
      (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) q n

/-- The components of `indexAbutmentFiltrationι` are the embeddings `F_q H^n ⟶ H^n`, read in the
cohomology of the twisted complexes. -/
@[simp]
theorem indexAbutmentFiltrationι_app (q n : ℤ) (i : ι) :
    (S.indexAbutmentFiltrationι hM h𝒜 q n).app i = ((CochainComplex.spectralObject
        ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι q n ≫
      (CochainComplex.filtrationAbutmentIso _ _ n).hom :
        _ ⟶ ((S.m i).twistedCochainComplex dM hM).homology n) :=
  (rfl)

instance (q n : ℤ) (i : ι) : Mono ((S.indexAbutmentFiltrationι hM h𝒜 q n).app i) :=
  -- The components are composites whose ends are values of functors, which instance search cannot
  -- unfold, so `mono_comp` is applied to the two factors explicitly.
  mono_comp ((CochainComplex.spectralObject
    ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι q n)
    (CochainComplex.filtrationAbutmentIso _ _ n).hom

instance (q n : ℤ) : Mono (S.indexAbutmentFiltrationι hM h𝒜 q n) :=
  NatTrans.mono_of_mono_app _

/-- The inclusions `F_q H^n ⟶ F_{q+1} H^n` are compatible with the embeddings into the
cohomology. -/
@[reassoc (attr := simp)]
theorem indexAbutmentFiltrationMap_comp_indexAbutmentFiltrationι (q n : ℤ) :
    S.indexAbutmentFiltrationMap hM h𝒜 q n ≫ S.indexAbutmentFiltrationι hM h𝒜 (q + 1) n =
      S.indexAbutmentFiltrationι hM h𝒜 q n :=
  NatTrans.ext (funext fun _ ↦ abutmentFiltrationMap_ι_assoc _ q n _)

/-- The projections `F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` onto the graded pieces of the
filtrations of the abutments, as a natural transformation. -/
noncomputable def indexAbutmentGradedπ (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n ⟶ S.indexAbutmentGradedFunctor hM h𝒜 q n
    where
  app i := cokernel.π ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i)
  naturality _ _ _ := (π_abutmentGradedMap _ q n).symm

/-- The components of `indexAbutmentGradedπ` are the projections onto the graded pieces. -/
@[simp]
theorem indexAbutmentGradedπ_app (q n : ℤ) (i : ι) :
    (S.indexAbutmentGradedπ hM h𝒜 q n).app i =
      cokernel.π ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i) :=
  (rfl)

instance (q n : ℤ) (i : ι) : Epi ((S.indexAbutmentGradedπ hM h𝒜 q n).app i) :=
  -- Instance search does not see through the value of `indexAbutmentGradedFunctor` to the
  -- cokernel, so the instance on `cokernel.π` is supplied at the unfolded type.
  inferInstanceAs (Epi (cokernel.π ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i)))

instance (q n : ℤ) : Epi (S.indexAbutmentGradedπ hM h𝒜 q n) :=
  NatTrans.epi_of_epi_app _

/-- The projections onto the graded pieces kill the inclusions `F_q H^n ⟶ F_{q+1} H^n`. -/
@[reassoc (attr := simp)]
theorem indexAbutmentFiltrationMap_comp_indexAbutmentGradedπ (q n : ℤ) :
    S.indexAbutmentFiltrationMap hM h𝒜 q n ≫ S.indexAbutmentGradedπ hM h𝒜 q n = 0 :=
  NatTrans.ext (funext fun _ ↦ cokernel.condition _)

/-- The short complex `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` of functors on `ι`. The body
is exposed because its projection lemmas, generated by `simps`, identify its objects and arrows with
the named functors and natural maps by unfolding it. -/
@[expose, simps]
noncomputable def indexAbutmentGradedShortComplex (q n : ℤ) :
    ShortComplex (ι ⥤ ModuleCat.{max uP uM} R) :=
  ShortComplex.mk _ _ (S.indexAbutmentFiltrationMap_comp_indexAbutmentGradedπ hM h𝒜 q n)

/-- The short complex `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` of functors on `ι` is short
exact, since it is so at every `i`. -/
theorem shortExact_indexAbutmentGradedShortComplex (q n : ℤ) :
    (S.indexAbutmentGradedShortComplex hM h𝒜 q n).ShortExact where
  exact := (ShortComplex.exact_iff_evaluation _).2 fun i ↦
    ShortComplex.exact_cokernel ((CochainComplex.spectralObject
      ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n)
  -- Instance search does not see through the components of the natural inclusions, so their
  -- monomorphism instances are given as local facts.
  mono_f :=
    have (i : ι) : Mono ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i) :=
      inferInstanceAs (Mono (abutmentFiltrationMap _ q n))
    NatTrans.mono_of_mono_app (S.indexAbutmentFiltrationMap hM h𝒜 q n)
  epi_g := inferInstanceAs (Epi (S.indexAbutmentGradedπ hM h𝒜 q n))

variable (hH : ∀ k, 0 < k → hM.cohomologyGrading k = ⊥) {a : ℤ} (ha : ∀ i x, a < S.ind i x)

section DirectLimitFiltration

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- The inclusions `colim F_q H^n ⟶ colim F_{q+1} H^n` of the direct limits of the pieces of the
filtrations are compatible with their maps to the direct limit of the cohomology. -/
@[reassoc (attr := simp)]
theorem colimMap_indexAbutmentFiltrationMap_comp_colimMap_indexAbutmentFiltrationι (q n : ℤ) :
    colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n) ≫
        colimMap (S.indexAbutmentFiltrationι hM h𝒜 (q + 1) n) =
      colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n) :=
  colimit.hom_ext fun i ↦ by
    rw [ι_colimMap_assoc, ι_colimMap, ι_colimMap, ← NatTrans.comp_app_assoc,
      indexAbutmentFiltrationMap_comp_indexAbutmentFiltrationι]

/-- The cocone over the graded pieces of the abutments with vertex the cokernel of the inclusion
`colim F_q H^n ⟶ colim F_{q+1} H^n` of the direct limits of the pieces of the filtrations: its leg
at `i` is induced by the leg of the direct limit of the pieces `F_{q+1} H^n`. The body is exposed
because the statements of `cokernelColimMapAbutmentGradedCocone_pt` and
`cokernel_π_comp_cokernelColimMapAbutmentGradedCocone_ι_app` only typecheck by unfolding its
values. -/
@[expose]
noncomputable def cokernelColimMapAbutmentGradedCocone (q n : ℤ) :
    Cocone (S.indexAbutmentGradedFunctor hM h𝒜 q n) where
  pt := cokernel (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n))
  ι :=
    { app i := cokernel.desc ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i)
        (colimit.ι (S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n) i ≫
          cokernel.π (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)))
        (by
          have := ι_colimMap_assoc (S.indexAbutmentFiltrationMap hM h𝒜 q n) i
            (cokernel.π (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)))
          rw [cokernel.condition, comp_zero] at this
          exact this.symm)
      naturality i j g := by
        refine (cancel_epi ((S.indexAbutmentGradedπ hM h𝒜 q n).app i)).1 ?_
        -- The steps are chained by `trans`, since the sources of these maps are values of
        -- functors which `rw` does not identify with the graded pieces.
        exact (NatTrans.naturality_assoc (S.indexAbutmentGradedπ hM h𝒜 q n) g _).symm.trans
          ((congrArg (_ ≫ ·) (cokernel.π_desc _ _ _)).trans
            ((colimit.w_assoc _ g _).trans ((cokernel.π_desc _ _ _).symm.trans
              (congrArg (_ ≫ ·) (Category.comp_id _)).symm))) }

/-- The vertex of `cokernelColimMapAbutmentGradedCocone` is the cokernel of the inclusion
`colim F_q H^n ⟶ colim F_{q+1} H^n`. -/
@[simp]
theorem cokernelColimMapAbutmentGradedCocone_pt (q n : ℤ) :
    (S.cokernelColimMapAbutmentGradedCocone hM h𝒜 q n).pt =
      cokernel (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) :=
  (rfl)

/-- The legs of `cokernelColimMapAbutmentGradedCocone` are induced by the legs of the direct limit
of the pieces `F_{q+1} H^n`. -/
@[simp, reassoc]
theorem cokernel_π_comp_cokernelColimMapAbutmentGradedCocone_ι_app (q n : ℤ) (i : ι) :
    cokernel.π ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i) ≫
        (S.cokernelColimMapAbutmentGradedCocone hM h𝒜 q n).ι.app i =
      colimit.ι (S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n) i ≫
        cokernel.π (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) :=
  cokernel.π_desc _ _ _

/-- **Direct limits commute with the graded pieces of the filtrations of the abutments.** The
cokernel of the inclusion `colim F_q H^n ⟶ colim F_{q+1} H^n` is the direct limit of the graded
pieces `F_{q+1} H^n / F_q H^n`, through the cocone `cokernelColimMapAbutmentGradedCocone`. -/
noncomputable def isColimitCokernelColimMapAbutmentGradedCocone (q n : ℤ) :
    IsColimit (S.cokernelColimMapAbutmentGradedCocone hM h𝒜 q n) :=
  isColimitOfIsColimitCokernelCofork (α := S.indexAbutmentFiltrationMap hM h𝒜 q n)
    (π := S.indexAbutmentGradedπ hM h𝒜 q n)
    (w := NatTrans.congr_app (S.indexAbutmentFiltrationMap_comp_indexAbutmentGradedπ hM h𝒜 q n))
    (wp := cokernel.condition _)
    (fun i ↦ cokernelIsCokernel ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i))
    (colimit.isColimit _) (colimit.isColimit _)
    (fun i ↦ ι_colimMap _ i)
    (fun i ↦ (S.cokernel_π_comp_cokernelColimMapAbutmentGradedCocone_ι_app hM h𝒜 q n i).symm)
    (cokernelIsCokernel _)

include ha in
/-- **The filtration of the direct limit is bounded below.** If the generators of all the twisted
complexes of the system have index greater than `a`, the direct limit of the pieces `F_q H^n`
vanishes for `q ≤ a`. -/
theorem isZero_colimit_indexAbutmentFiltrationFunctor {q : ℤ} (hq : q ≤ a) (n : ℤ) :
    IsZero (colimit (S.indexAbutmentFiltrationFunctor hM h𝒜 q n)) := by
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun i ↦ ?_
  rw [comp_zero]
  exact (CochainComplex.isZero_filtrationAbutmentFiltration _ _
    ((S.m i).twistedIndexSubobject_eq_bot hM fun x ↦ hq.trans_lt (ha i x)) n).eq_of_src _ _

/-- **The filtration of the direct limit is exhaustive.** Every class of the direct limit of the
cohomology of the system lies in the image of the direct limit of the pieces `F_q H^n` for some
`q`. No common bound on the indices is needed: each twisted complex has finitely many generators,
so the filtration of its cohomology reaches the whole cohomology. -/
theorem iSup_range_colimMap_indexAbutmentFiltrationι (n : ℤ) :
    ⨆ q, LinearMap.range (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)).hom = ⊤ := by
  refine eq_top_iff.2 ((ModuleCat.iSup_range_eq_top_of_isColimit
    (colimit.isColimit (S.homologyFunctor hM n))).symm.le.trans (iSup_le fun i ↦ ?_))
  -- The leg at `i` factors through the direct limit of the pieces `F_b H^n` for `b` above the
  -- indices of the generators at `i`, where `F_b H^n` is the whole cohomology.
  obtain ⟨b, hb⟩ := Finite.exists_le (S.ind i)
  have := CochainComplex.isIso_filtrationAbutmentFiltrationι _
    ((S.m i).twistedIndexSubobject_mono hM) ((S.m i).twistedIndexSubobject_eq_top hM hb) n
  have : IsIso ((S.indexAbutmentFiltrationι hM h𝒜 b n).app i) :=
    IsIso.comp_isIso' this (Iso.isIso_hom (CochainComplex.filtrationAbutmentIso _ _ n))
  have e : colimit.ι (S.homologyFunctor hM n) i =
      (inv ((S.indexAbutmentFiltrationι hM h𝒜 b n).app i) ≫ colimit.ι _ i) ≫
        colimMap (S.indexAbutmentFiltrationι hM h𝒜 b n) := by
    rw [Category.assoc, ι_colimMap, IsIso.inv_hom_id_assoc]
  have hle : LinearMap.range (colimit.ι (S.homologyFunctor hM n) i).hom ≤
      LinearMap.range (colimMap (S.indexAbutmentFiltrationι hM h𝒜 b n)).hom := by
    rw [e, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  exact hle.trans
    (le_iSup (fun q ↦ LinearMap.range (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)).hom) b)

/-- **The filtration of the direct limit is increasing**: the image in the direct limit of the
cohomology of the direct limit of the pieces `F_q H^n` grows with `q`. -/
theorem monotone_range_colimMap_indexAbutmentFiltrationι (n : ℤ) :
    Monotone fun q ↦ LinearMap.range (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)).hom :=
  monotone_int_of_le_succ fun q ↦ by
    rw [← S.colimMap_indexAbutmentFiltrationMap_comp_colimMap_indexAbutmentFiltrationι hM h𝒜,
      ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- **Every class of the direct limit lies in a piece of its filtration**: since the filtration of
the direct limit of the cohomology of the system is increasing and exhaustive, every class is the
image of a class of the direct limit of the pieces `F_q H^n` for some `q`. -/
theorem exists_mem_range_colimMap_indexAbutmentFiltrationι (n : ℤ)
    (x : ↑(colimit (S.homologyFunctor hM n))) :
    ∃ q, x ∈ LinearMap.range (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)).hom :=
  (Submodule.mem_iSup_of_directed _
    (S.monotone_range_colimMap_indexAbutmentFiltrationι hM h𝒜 n).directed_le).1
    ((S.iSup_range_colimMap_indexAbutmentFiltrationι hM h𝒜 n).symm ▸ Submodule.mem_top)

/-- **The filtration of the direct limit for coefficients cohomologically bounded below is bounded
below.** If the cohomology of the coefficients vanishes in degrees `< k₀`, the direct limit of the
pieces `F_q H^n` vanishes for `n + q < k₀`, whatever the indices of the generators: the stage `F_q`
of each twisted complex has no cohomology in degree `n`, and `F_q H^n` is the image of that
cohomology. -/
theorem isZero_colimit_indexAbutmentFiltrationFunctor_of_add_lt {k₀ : ℤ}
    (hHk : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥) {q n : ℤ} (hqn : n + q < k₀) :
    IsZero (colimit (S.indexAbutmentFiltrationFunctor hM h𝒜 q n)) := by
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun i ↦ ?_
  rw [comp_zero]
  exact (Abelian.SpectralObject.isZero_abutmentFiltration _
    (CochainComplex.isZero_spectralObject_H_bot _ _ q n
      ((S.m i).isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
        fun _ _ ↦ hHk _ (by omega)))).eq_of_src _ _

/-- **The filtration of the direct limit reaches it at a common bound on the indices.** If the
generators of all the twisted complexes of the system have index at most `b`, then for `b ≤ q` the
direct limit of the pieces `F_q H^n` maps isomorphically onto the direct limit of the cohomology of
the system. -/
theorem isIso_colimMap_indexAbutmentFiltrationι {b : ℤ} (hb : ∀ i x, S.ind i x ≤ b) {q : ℤ}
    (hq : b ≤ q) (n : ℤ) : IsIso (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)) := by
  have (i : ι) : IsIso ((S.indexAbutmentFiltrationι hM h𝒜 q n).app i) :=
    IsIso.comp_isIso' (CochainComplex.isIso_filtrationAbutmentFiltrationι _
      ((S.m i).twistedIndexSubobject_mono hM)
      ((S.m i).twistedIndexSubobject_eq_top hM fun x ↦ (hb i x).trans hq) n)
      (Iso.isIso_hom (CochainComplex.filtrationAbutmentIso _ _ n))
  have := NatIso.isIso_of_isIso_app (S.indexAbutmentFiltrationι hM h𝒜 q n)
  infer_instance

end DirectLimitFiltration

section IsZero

/-- **Strong convergence at a stage of a continuation system, from vanishing at both ends.**
Suppose that, on page `r ≥ 3`, the stage `F_{q-r+2}` of the index filtration of the twisted complex
of `m i` has no cohomology in degree `p + q + 1` and its graded pieces `F_{j+1} / F_j` with
`q + r - 1 ≤ j` have no cohomology in degree `p + q - 1`. Then the term at `(p, q)` of
`indexSpectralSequenceFunctor` at `i` is the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the
filtration of the cohomology of that twisted complex. -/
noncomputable def indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero (i : ι) (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ j, pq.2 + r - 1 ≤ j → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM j) ((S.m i).twistedIndexSubobject hM (j + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r).X pq ≅
      (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)).obj i :=
  S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq ≪≫
    (S.m i).indexSpectralSequencePageXIsoGradedOfIsZero hM r (by omega) pq h₀ h₃

/-- `indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero` is the identification of the
page of the index spectral sequence of `m i` from `E₂` on, followed by strong convergence. -/
@[reassoc]
theorem indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_hom (i : ι) (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ j, pq.2 + r - 1 ≤ j → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM j) ((S.m i).twistedIndexSubobject hM (j + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) :
    (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r hr pq h₀ h₃).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGradedOfIsZero hM r (by omega) pq h₀ h₃).hom :=
  (rfl)

/-- The inverse of `indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero` is the inverse
of strong convergence, followed by that of the identification of the page of the index spectral
sequence of `m i` from `E₂` on. -/
@[reassoc]
theorem indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_inv (i : ι) (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ j, pq.2 + r - 1 ≤ j → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM j) ((S.m i).twistedIndexSubobject hM (j + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) :
    (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r hr pq h₀ h₃).inv =
      ((S.m i).indexSpectralSequencePageXIsoGradedOfIsZero hM r (by omega) pq h₀ h₃).inv ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).inv :=
  (rfl)

/-- **Strong convergence is natural along a continuation system**: through the identification
of the pages of `indexSpectralSequenceFunctor` with those of the index spectral sequences and the
strong convergence isomorphisms, the map of `i ≤ j` on the terms at `(p, q)` is the map induced by
the continuation cocycle on the graded pieces of the abutments. Only the two stages `i` and `j` are
asked to satisfy the vanishing hypotheses. -/
@[reassoc]
theorem indexSpectralSequenceFunctor_map_hom_f_comp_pageXIsoGradedOfIsZero_hom {i j : ι}
    (g : i ⟶ j) (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hi₀ : IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (hi₃ : ∀ k, pq.2 + r - 1 ≤ k → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM k) ((S.m i).twistedIndexSubobject hM (k + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1)))
    (hj₀ : IsZero (((S.m j).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (hj₃ : ∀ k, pq.2 + r - 1 ≤ k → IsZero ((cokernel (Subobject.ofLE
      ((S.m j).twistedIndexSubobject hM k) ((S.m j).twistedIndexSubobject hM (k + 1))
      ((S.m j).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).map g).hom r).f pq ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 j r hr pq).hom ≫
          ((S.m j).indexSpectralSequencePageXIsoGradedOfIsZero hM r (by omega) pq hj₀ hj₃).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGradedOfIsZero hM r (by omega) pq hi₀ hi₃).hom ≫
          (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)).map g := by
  rw [indexSpectralSequenceFunctor_map_hom_f_assoc,
    ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom]
  -- The two sides now differ only in the unfolding of `indexAbutmentGradedFunctor` at `g`
  -- (`indexAbutmentGradedFunctor_map`), whose source and target are its values at `i` and `j`
  -- only up to the unfolding `indexAbutmentGradedFunctor_obj`, so `rw` cannot perform it.
  rfl

/-- **Strong convergence of the index spectral sequences of a continuation system, from vanishing
at both ends.** Suppose that, on page `r ≥ 3`, for every stage `i` the stage `F_{q-r+2}` of the
index filtration of the twisted complex of `m i` has no cohomology in degree `p + q + 1` and its
graded pieces `F_{j+1} / F_j` with `q + r - 1 ≤ j` have no cohomology in degree `p + q - 1`. Then
the terms at `(p, q)` of the index spectral sequences of the system are naturally the graded pieces
`F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the cohomology of its twisted complexes. -/
noncomputable def indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : ∀ i, IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ i j, pq.2 + r - 1 ≤ j → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM j) ((S.m i).twistedIndexSubobject hM (j + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) :
    S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2) :=
  NatIso.ofComponents
    (fun i ↦ S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r hr pq (h₀ i)
      (h₃ i))
    fun {i j} g ↦ S.indexSpectralSequenceFunctor_map_hom_f_comp_pageXIsoGradedOfIsZero_hom hM h𝒜 g
      r hr pq (h₀ i) (h₃ i) (h₀ j) (h₃ j)

/-- The components of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero` are the
isomorphisms `indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero`. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero_hom_app (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : ∀ i, IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ i j, pq.2 + r - 1 ≤ j → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM j) ((S.m i).twistedIndexSubobject hM (j + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero hM h𝒜 r hr pq h₀ h₃).hom.app
        i =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r hr pq (h₀ i)
        (h₃ i)).hom :=
  (rfl)

/-- The components of the inverse of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero`
are the inverses of the isomorphisms
`indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero`. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero_inv_app (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : ∀ i, IsZero (((S.m i).twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ i j, pq.2 + r - 1 ≤ j → IsZero ((cokernel (Subobject.ofLE
      ((S.m i).twistedIndexSubobject hM j) ((S.m i).twistedIndexSubobject hM (j + 1))
      ((S.m i).twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology
        (pq.1 + pq.2 - 1))) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero hM h𝒜 r hr pq h₀ h₃).inv.app
        i =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r hr pq (h₀ i)
        (h₃ i)).inv :=
  (rfl)

end IsZero

/-- **Strong convergence of the index spectral sequences of a continuation system.** Suppose that
the cohomology of the coefficients vanishes in positive degrees and that the generators of all
the twisted complexes of the system have index greater than `a`. Then on every page `r ≥ 3` with
`q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the terms at `(p, q)` of the index spectral sequences of the
system are naturally the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the
cohomology of its twisted complexes. -/
noncomputable def indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2) :=
  S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero hM h𝒜 r hr pq
    (fun i ↦ (S.m i).isZero_homology_twistedIndexSubobject_of_lt_ind hM (ha i) hra _)
    fun i _ _ ↦ (S.m i).isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot
      hM (hH _ (by omega))

/-- The components of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded` are the
identifications of the pages of the index spectral sequences from `E₂` on, followed by the strong
convergence isomorphisms `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded_hom_app (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded hM h𝒜 hH ha r hr pq hra hrb).hom.app
        i =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGraded hM hH (ha i) r (by omega) pq hra hrb).hom := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGraded_eq]
  rfl

/-- The components of the inverse of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded` are
the inverses of the strong convergence isomorphisms
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`, followed by those of the
identifications of the pages of the index spectral sequences from `E₂` on. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded_inv_app (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded hM h𝒜 hH ha r hr pq hra hrb).inv.app
        i =
      ((S.m i).indexSpectralSequencePageXIsoGraded hM hH (ha i) r (by omega) pq hra hrb).inv ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).inv := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGraded_eq]
  rfl

section IndBoundedAbove

variable {k₀ : ℤ} (hHk : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥) {b : ℤ}
  (hb : ∀ i x, S.ind i x ≤ b)

/-- **Strong convergence of the index spectral sequences of a continuation system for coefficients
cohomologically bounded below and indices bounded above.** Suppose that the cohomology of the
coefficients vanishes in degrees `< k₀` and that the generators of all the twisted complexes of
the system have index at most `b`. Then on every page `r ≥ 3` with `b ≤ q + r - 1` and
`p + 2q + 3 < k₀ + r`, the terms at `(p, q)` of the index spectral sequences of the system are
naturally the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the cohomology of
its twisted complexes. -/
noncomputable def indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2) :=
  S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero hM h𝒜 r hr pq
    (fun i ↦ (S.m i).isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
      fun _ _ ↦ hHk _ (by omega))
    fun i _ _ ↦ (S.m i).isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM (hb i)
      (by omega) _

/-- The components of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove` are
the identifications of the pages of the index spectral sequences from `E₂` on, followed by the
strong convergence isomorphisms
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove`. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove_hom_app (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove hM h𝒜 hHk hb r hr pq
        hrb hrk).hom.app i =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGradedOfIndBoundedAbove hM hHk (hb i) r (by omega) pq
          hrb hrk).hom := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove_eq]
  rfl

/-- The components of the inverse of
`indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove` are the inverses of the
strong convergence isomorphisms
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove`, followed by those of the
identifications of the pages of the index spectral sequences from `E₂` on. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove_inv_app (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove hM h𝒜 hHk hb r hr pq
        hrb hrk).inv.app i =
      ((S.m i).indexSpectralSequencePageXIsoGradedOfIndBoundedAbove hM hHk (hb i) r (by omega) pq
          hrb hrk).inv ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).inv := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove_eq]
  rfl

end IndBoundedAbove

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- The cocone over `indexAbutmentGradedFunctor` with vertex the term at `(p, q)` of page `r` of the
colimit of `indexSpectralSequenceFunctor`, through a natural isomorphism `e` between the terms at
`(p, q)` of the index spectral sequences and the graded pieces of the abutments: its leg at `i` is
the inverse of the component of `e` at `i` followed by the map of pages into the colimit. The body
is exposed because the statements of `colimitPageXAbutmentGradedCocone_pt` and
`colimitPageXAbutmentGradedCocone_ι_app` only typecheck by unfolding its values. -/
@[expose]
noncomputable def colimitPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) :
    Cocone (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) :=
  (Cocone.precompose e.inv).obj
    ((SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
      HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq).mapCocone
        (colimit.cocone (S.indexSpectralSequenceFunctor hM h𝒜)))

/-- The vertex of `colimitPageXAbutmentGradedCocone` is the term at `(p, q)` of page `r` of the
colimit spectral sequence. -/
@[simp]
theorem colimitPageXAbutmentGradedCocone_pt (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) :
    (S.colimitPageXAbutmentGradedCocone hM h𝒜 r hr pq e).pt =
      ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r).X pq :=
  (rfl)

/-- The leg of `colimitPageXAbutmentGradedCocone` at `i` is the inverse of the component of the
natural isomorphism at `i` followed by the map of pages into the colimit spectral sequence. -/
@[simp]
theorem colimitPageXAbutmentGradedCocone_ι_app (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) (i : ι) :
    (S.colimitPageXAbutmentGradedCocone hM h𝒜 r hr pq e).ι.app i =
      e.inv.app i ≫ ((colimit.ι (S.indexSpectralSequenceFunctor hM h𝒜) i).hom r).f pq :=
  (rfl)

/-- **The late pages of the colimit spectral sequence are the direct limits of the graded pieces
of the abutments** (the stage-wise part of BDHO, Theorem 3.49(ii)). Given a natural isomorphism
`e` between the terms at `(p, q)` of page `r ≥ 3` of the index spectral sequences of the system and
the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the cohomology of its
twisted complexes, the term at `(p, q)` of the colimit of `indexSpectralSequenceFunctor` is the
colimit over `ι` of these graded pieces, through the cocone `colimitPageXAbutmentGradedCocone`.
Such an `e` exists under bounds stronger than condition (A) of that theorem
(`indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`) or than its condition (B)
(`indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove`). That colimit is
identified with a graded piece of a filtration of the direct limit of the cohomology by
`colimitPageXIsoCokernelColimMap`. -/
noncomputable def isColimitColimitPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) :
    IsColimit (S.colimitPageXAbutmentGradedCocone hM h𝒜 r hr pq e) :=
  (IsColimit.precomposeInvEquiv _ _).symm (S.isColimitPageXMapCocone hM h𝒜 r hr pq)

/-- **The filtration of the direct limit of the cohomology.** When colimits of shape `ι` are exact,
the direct limit of the pieces `F_q H^n` embeds into the direct limit of the cohomology of the
system: the direct limits of the pieces form a filtration of the direct limit by subobjects. -/
instance (q n : ℤ) : Mono (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)) :=
  by rw [← colim_map]; infer_instance

/-- Since colimits of shape `ι` are exact, the direct limit of the short exact sequences
`F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` is short exact. -/
theorem shortExact_map_colim_indexAbutmentGradedShortComplex (q n : ℤ) :
    ((S.indexAbutmentGradedShortComplex hM h𝒜 q n).map colim).ShortExact := by
  have : PreservesFiniteLimits (colim : (ι ⥤ ModuleCat.{max uP uM} R) ⥤ _) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  exact (S.shortExact_indexAbutmentGradedShortComplex hM h𝒜 q n).map_of_exact colim

/-- The pieces of the filtration of the direct limit of the cohomology increase with `q`: the maps
`colim F_q H^n ⟶ colim F_{q+1} H^n` are monomorphisms when colimits of shape `ι` are exact. -/
instance (q n : ℤ) : Mono (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) :=
  (S.shortExact_map_colim_indexAbutmentGradedShortComplex hM h𝒜 q n).mono_f

/-- **Convergence of the colimit spectral sequence to the direct limit** (BDHO, Theorem 3.49(ii)).
Given a natural isomorphism `e` between the terms at `(p, q)` of page `r ≥ 3` of the index spectral
sequences of the system and the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of
the cohomology of its twisted complexes, the term at `(p, q)` of the colimit of
`indexSpectralSequenceFunctor` is the graded piece `colim F_{q+1} H^{p+q} / colim F_q H^{p+q}` of
the filtration of the direct limit of the cohomology by the direct limits of the pieces
`F_q H^{p+q}`. That filtration is by subobjects (the instance on
`colimMap (indexAbutmentFiltrationι q n)`).

Under bounds stronger than condition (A) of that theorem (cohomology of the coefficients
vanishing in positive degrees, generators of index greater than `a`), take for `e` the natural
isomorphism `indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`, on every page `r ≥ 3` with
`q - r + 2 ≤ a` and `2 ≤ p + 2q + r`; the filtration is then bounded below
(`isZero_colimit_indexAbutmentFiltrationFunctor`) and exhaustive
(`iSup_range_colimMap_indexAbutmentFiltrationι`). Under bounds stronger than its condition (B)
(cohomology of the coefficients vanishing in degrees `< k₀`, generators of index at most `b`),
take `indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove`, on every
page `r ≥ 3` with `b ≤ q + r - 1` and `p + 2q + 3 < k₀ + r`; in each degree `n` the filtration
then vanishes for `n + q < k₀` (`isZero_colimit_indexAbutmentFiltrationFunctor_of_add_lt`) and is
the whole direct limit for `b ≤ q` (`isIso_colimMap_indexAbutmentFiltrationι`). -/
noncomputable def colimitPageXIsoCokernelColimMap (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) :
    ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r).X pq ≅
      cokernel (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 pq.2 (pq.1 + pq.2))) :=
  (S.isColimitColimitPageXAbutmentGradedCocone hM h𝒜 r hr pq e).coconePointUniqueUpToIso
    (S.isColimitCokernelColimMapAbutmentGradedCocone hM h𝒜 pq.2 (pq.1 + pq.2))

/-- `colimitPageXIsoCokernelColimMap` carries the legs of the term of the colimit spectral sequence
to those of the graded piece of the filtration of the direct limit. -/
@[reassoc]
theorem colimitPageXAbutmentGradedCocone_ι_app_comp_colimitPageXIsoCokernelColimMap_hom (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) (i : ι) :
    (S.colimitPageXAbutmentGradedCocone hM h𝒜 r hr pq e).ι.app i ≫
        (S.colimitPageXIsoCokernelColimMap hM h𝒜 r hr pq e).hom =
      (S.cokernelColimMapAbutmentGradedCocone hM h𝒜 pq.2 (pq.1 + pq.2)).ι.app i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ i

/-- `colimitPageXIsoCokernelColimMap` carries the map of pages from a stage into the colimit
spectral sequence, read through the component at that stage of the natural isomorphism, to the leg
of the graded piece of the filtration of the direct limit. -/
@[reassoc]
theorem ι_colimitPageXIsoCokernelColimMap_hom (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (e : S.indexSpectralSequenceFunctor hM h𝒜 ⋙
        SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq ≅
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) (i : ι) :
    ((colimit.ι (S.indexSpectralSequenceFunctor hM h𝒜) i).hom r).f pq ≫
        (S.colimitPageXIsoCokernelColimMap hM h𝒜 r hr pq e).hom =
      e.hom.app i ≫ (S.cokernelColimMapAbutmentGradedCocone hM h𝒜 pq.2 (pq.1 + pq.2)).ι.app i := by
  refine (Iso.inv_comp_eq (e.app i)).1 ?_
  rw [← Category.assoc]
  -- The leg of the precomposed cocone at `i` is, by definition, the inverse of the component of
  -- `e` followed by the map of pages into the colimit; its vertex is the term of the colimit only
  -- up to unfolding, so `colimitPageXAbutmentGradedCocone_ι_app` cannot be rewritten here.
  exact S.colimitPageXAbutmentGradedCocone_ι_app_comp_colimitPageXIsoCokernelColimMap_hom hM h𝒜 r
    hr pq e i

end Colimit

end ContinuationSystem

end TauCeti
