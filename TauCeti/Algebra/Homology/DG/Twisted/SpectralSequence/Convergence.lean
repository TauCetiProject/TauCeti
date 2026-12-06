/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.DirectLimit
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Exhaustive

/-!
# Convergence of the index spectral sequence of a continuation system

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`), over a
differential graded algebra concentrated in cohomological degrees `≤ 0`, with coefficients in a
differential graded right module `ℳ`. The index spectral sequences of its twisted complexes, from
`E₂` on, form a functor on `ι` (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor`), whose
colimit has as second page the direct limit of the classical homologies
(`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`). This file identifies the later
pages of the colimit with the direct limit of the graded pieces of the abutments, under
chain-level bounds strictly stronger than condition (A) of Barraud–Damian–Humilière–Oancea,
Theorem 3.49(ii), which only bounds homology: the coefficients are concentrated in cohomological
degrees `≤ 0` (in homological grading, `ℳ` is bounded below), and the generators of all the
twisted complexes of the system have index greater than a common bound `a`.

* For a single twisting cocycle whose generators have index greater than `a`, with such
  coefficients, the index spectral sequence converges strongly: on every page `r ≥ 2` with
  `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the object at `(p, q)` is the graded piece
  `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted complex
  (`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`, in
  `TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence`). The bound on `r` depends on `a` and
  `(p, q)` only, not on the largest index of a generator. Continuation maps induce, through
  these isomorphisms, the maps on the graded pieces
  (`TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom`).
* The graded pieces of the abutments of a continuation system form a functor on `ι`
  (`TauCeti.ContinuationSystem.indexAbutmentGradedFunctor`), with no hypothesis on the coefficients
  or the indices: the continuation cocycles compose only up to homotopy, but any homotopy, even
  one that does not preserve the index filtrations, induces the same maps on the graded pieces of
  the abutments
  (`CochainComplex.abutmentGradedMap_spectralObjectMap_filtrationFunctorMap_eq_of_homotopy`).
* Under these chain-level bounds, on every such page `r ≥ 3` the strong convergence
  isomorphisms form a natural isomorphism between the terms at `(p, q)` of the index spectral
  sequences and the graded pieces in degree `p + q`
  (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`). So when
  colimits of shape `ι` of modules exist and are exact, as filtered colimits are, the term at
  `(p, q)` of page `r` of the colimit spectral sequence is the direct limit of the graded pieces
  `F_{q+1} H^{p+q} / F_q H^{p+q}` of the stages
  (`TauCeti.ContinuationSystem.isColimitColimitPageXAbutmentGradedCocone`).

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
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded`: under the
  chain-level bounds, a term of a late page at a stage is the graded piece of its abutment.
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`: under the
  chain-level bounds, the terms of a late page of the index spectral sequences are naturally
  the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.colimitPageXAbutmentGradedCocone`: the term of a late page of the
  colimit spectral sequence, as a cocone over the graded pieces.

## Main results

* `TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom`:
  naturality of strong convergence in continuation cocycles.
* `TauCeti.ParametrizedCocycle.abutmentGradedMap_indexFiltrationMap_eq`: homotopic continuation
  cocycles induce the same maps on the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.isColimitColimitPageXAbutmentGradedCocone`: the late pages of the
  colimit spectral sequence are the direct limits of the graded pieces of the abutments.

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
isomorphisms `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`, the morphism of index
spectral sequences of a continuation cocycle `ν` is, on the object at `(p, q)`, the map induced by
the continuation map on the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of
the cohomology. -/
@[reassoc]
theorem indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)
    (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {a : ℤ} (hP : ∀ x, a < ind x) (hQ : ∀ y, a < indQ y) (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    ((ν.indexSpectralSequenceMap hM hν).hom r hr).f pq ≫
        (mQ.indexSpectralSequencePageXIsoGraded hM hℳ hQ r hr pq hra hrb).hom =
      (mP.indexSpectralSequencePageXIsoGraded hM hℳ hP r hr pq hra hrb).hom ≫
        abutmentGradedMap (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hν)) pq.2
          (pq.1 + pq.2) := by
  rw [indexSpectralSequenceMap_eq, TwistingCocycle.indexSpectralSequencePageXIsoGraded_eq,
    TwistingCocycle.indexSpectralSequencePageXIsoGraded_eq]
  exact CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive_hom_naturality _ _ _ _
    (ν.indexFiltrationMap hM hν) r hr pq _ _ _ _ _ _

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

variable (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {a : ℤ} (ha : ∀ i x, a < S.ind i x)

/-- **Strong convergence for the index spectral sequence at a stage of a continuation system.**
Suppose that the coefficients are concentrated in cohomological degrees `≤ 0` and that the
generators of all the twisted complexes of the system have index greater than `a`. Then on every
page `r ≥ 3` with `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the term at `(p, q)` of
`indexSpectralSequenceFunctor` at `i` is the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the
filtration of the cohomology of the twisted complex of `m i`. -/
noncomputable def indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded (i : ι) (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r).X pq ≅
      (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)).obj i :=
  S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq ≪≫
    (S.m i).indexSpectralSequencePageXIsoGraded hM hℳ (ha i) r (by omega) pq hra hrb

/-- `indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded` is the identification of the page of
the index spectral sequence of `m i` from `E₂` on, followed by strong convergence. -/
@[reassoc]
theorem indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded_hom (i : ι) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGraded hM hℳ (ha i) r (by omega) pq hra hrb).hom :=
  (rfl)

/-- The inverse of `indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded` is the inverse of
strong convergence, followed by that of the identification of the page of the index spectral
sequence of `m i` from `E₂` on. -/
@[reassoc]
theorem indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded_inv (i : ι) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).inv =
      ((S.m i).indexSpectralSequencePageXIsoGraded hM hℳ (ha i) r (by omega) pq hra hrb).inv ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).inv :=
  (rfl)

/-- **Strong convergence is natural along a continuation system**: through the identification
of the pages of `indexSpectralSequenceFunctor` with those of the index spectral sequences and the
strong convergence isomorphisms, the map of `i ≤ j` on the terms at `(p, q)` is the map induced by
the continuation cocycle on the graded pieces of the abutments. -/
@[reassoc]
theorem indexSpectralSequenceFunctor_map_hom_f_comp_pageXIsoGraded_hom {i j : ι} (g : i ⟶ j)
    (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).map g).hom r).f pq ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 j r hr pq).hom ≫
          ((S.m j).indexSpectralSequencePageXIsoGraded hM hℳ (ha j) r (by omega) pq hra hrb).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGraded hM hℳ (ha i) r (by omega) pq hra hrb).hom ≫
          (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)).map g := by
  rw [indexSpectralSequenceFunctor_map_hom_f_assoc,
    ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom]
  -- The two sides now differ only in the unfolding of `indexAbutmentGradedFunctor` at `g`
  -- (`indexAbutmentGradedFunctor_map`), whose source and target are its values at `i` and `j`
  -- only up to the unfolding `indexAbutmentGradedFunctor_obj`, so `rw` cannot perform it.
  rfl

/-- **Strong convergence of the index spectral sequences of a continuation system.** Suppose that
the coefficients are concentrated in cohomological degrees `≤ 0` and that the generators of all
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
  NatIso.ofComponents
    (fun i ↦ S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb)
    fun g ↦ S.indexSpectralSequenceFunctor_map_hom_f_comp_pageXIsoGraded_hom hM h𝒜 hℳ ha g r hr pq
      hra hrb

/-- The components of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded` are the isomorphisms
`indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded`. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded_hom_app (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded hM h𝒜 hℳ ha r hr pq hra hrb).hom.app
        i =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).hom :=
  (rfl)

/-- The components of the inverse of `indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded` are
the inverses of the isomorphisms `indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded`. -/
@[simp]
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded_inv_app (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded hM h𝒜 hℳ ha r hr pq hra hrb).inv.app
        i =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).inv :=
  (rfl)

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- The cocone over `indexAbutmentGradedFunctor` with vertex the term at `(p, q)` of page `r` of the
colimit of `indexSpectralSequenceFunctor`: its leg at `i` is the inverse of the strong convergence
isomorphism of `m i` followed by the map of pages into the colimit. The body is exposed because the
statements of `colimitPageXAbutmentGradedCocone_pt` and `colimitPageXAbutmentGradedCocone_ι_app`
only typecheck by unfolding its values. -/
@[expose]
noncomputable def colimitPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    Cocone (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) :=
  (Cocone.precompose
      (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded hM h𝒜 hℳ ha r hr pq hra hrb).inv).obj
    ((SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
      HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq).mapCocone
        (colimit.cocone (S.indexSpectralSequenceFunctor hM h𝒜)))

/-- The vertex of `colimitPageXAbutmentGradedCocone` is the term at `(p, q)` of page `r` of the
colimit spectral sequence. -/
@[simp]
theorem colimitPageXAbutmentGradedCocone_pt (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    (S.colimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb).pt =
      ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r).X pq :=
  (rfl)

/-- The leg of `colimitPageXAbutmentGradedCocone` at `i` is the inverse of the strong convergence
isomorphism of `m i` followed by the map of pages into the colimit spectral sequence. -/
@[simp]
theorem colimitPageXAbutmentGradedCocone_ι_app (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    (S.colimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb).ι.app i =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra
          hrb).inv ≫ ((colimit.ι (S.indexSpectralSequenceFunctor hM h𝒜) i).hom r).f pq :=
  (rfl)

/-- **The late pages of the colimit spectral sequence are the direct limits of the graded pieces
of the abutments** (the stage-wise part of BDHO, Theorem 3.49(ii), under chain-level bounds
stronger than its condition (A)).
Suppose that the coefficients are concentrated in cohomological degrees `≤ 0` and that the
generators of all the twisted complexes of the system have index greater than `a`. Then on every
page `r ≥ 3` with `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the term at `(p, q)` of the colimit of
`indexSpectralSequenceFunctor` is the colimit over `ι` of the graded pieces
`F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the cohomology of the twisted complexes of
the system, through the cocone `colimitPageXAbutmentGradedCocone`.

This does not identify that colimit with the graded pieces of a filtration on the direct limit of
the cohomology, which is what convergence to the direct limit in Theorem 3.49(ii) requires. -/
noncomputable def isColimitColimitPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    IsColimit (S.colimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb) :=
  (IsColimit.precomposeInvEquiv _ _).symm (S.isColimitPageXMapCocone hM h𝒜 r hr pq)

end Colimit

end ContinuationSystem

end TauCeti
