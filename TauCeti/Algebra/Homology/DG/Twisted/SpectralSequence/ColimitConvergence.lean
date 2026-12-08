/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Convergence
public import TauCeti.Algebra.Homology.DG.Twisted.FirstPage
public import TauCeti.Algebra.Homology.SpectralObject.PageHomology
public import TauCeti.CategoryTheory.Limits.ColimitOfEpi

/-!
# Convergence of the colimit index spectral sequence under condition (B)

Let `S` be a continuation system over a preorder `ι`, over a differential graded algebra
concentrated in cohomological degrees `≤ 0`, with coefficients in a differential graded right
module `ℳ`. The index spectral sequences of its twisted complexes, from `E₂` on, form a functor on
`ι` (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor`), whose colimit has as second page
the direct limit of the classical homologies
(`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`). This file proves that the colimit
spectral sequence converges to the direct limit of the cohomology of the system under condition (B)
of Barraud–Damian–Humilière–Oancea, Theorem 3.49(ii): the cohomology of the coefficients vanishes
in degrees `< k₀` (in the homological grading of the source, `H_*(𝓕)` is bounded above), and the
direct limit of the classical homologies vanishes in index `≥ b` (the classical symplectic
homologies `SH_*(W; H_q(𝓕))` are bounded above uniformly in `q`). Then on every page `r ≥ 3` with
`b ≤ q + r - 1` and `p + 2q + 3 < k₀ + r`, the term at `(p, q)` of the colimit spectral sequence is
the graded piece `colim F_{q+1} H^{p+q} / colim F_q H^{p+q}` of the filtration of the direct limit
of the cohomology by the direct limits of the pieces `F_q H^{p+q}`
(`TauCeti.ContinuationSystem.colimitPageXIsoCokernelColimMapOfCohomologyGradingEqBot`).

Unlike
`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove`,
no common bound on the indices of the generators of the stages is assumed: the stage `i` has its own
largest index `bᵢ`, and its index spectral sequence has converged at `(p, q)` only from the page
`bᵢ - q + 1` on, a page that depends on `i`. The proof does not compare the stages on a common page.

* *The differentials leaving `(p, q)` vanish on every stage from the page `r` on*, since their
  targets sit on the first page in the cohomology of a graded piece in a coefficient degree below
  `k₀` (`TauCeti.TwistingCocycle.isZero_indexSpectralSequence_page_X_of_cohomologyGrading_eq_bot`).
  So each stage has the quotient maps `E_{r'} ↠ E_{r'+1}` at `(p, q)`
  (`CategoryTheory.SpectralSequence.pageXToNextPageX`), natural in the stage
  (`TauCeti.ContinuationSystem.indexNextPageXNatTrans`).
* *The differentials arriving at `(p, q)` vanish in the colimit from the page `r` on*, since their
  sources have index `≥ b`. The kernel of `E_{r'} ↠ E_{r'+1}` at a stage is the image of the
  differential arriving at `(p, q)`, so, colimits of shape `ι` being exact, the colimit of the
  quotient maps is an isomorphism
  (`TauCeti.ContinuationSystem.isIso_colimMap_indexNextPageXNatTrans`).
* The quotient maps of a stage are the canonical maps between the pages of its spectral object
  (`CategoryTheory.Abelian.SpectralObject.pageXToNextPageX_eq_spectralSequencePageXToPageX`). So the
  epimorphism `σᵢ` from the page `r` of the stage onto the graded piece of its abutment
  (`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty`), which needs only the
  vanishing below, factors through each later page; on a page late enough for the stage it is the
  strong convergence isomorphism. Hence `σ` is natural in the stage
  (`TauCeti.ContinuationSystem.indexPageXToAbutmentGradedNatTrans`), and the leg of the colimit
  at `i` factors through `σᵢ`.

A natural epimorphism through which the legs of a colimit factor does not change the colimit
(`CategoryTheory.Limits.IsColimit.ofEpiFac`), so the term at `(p, q)` of the colimit spectral
sequence is the direct limit of the graded pieces of the abutments, which is the graded piece of
the filtration of the direct limit
(`TauCeti.ContinuationSystem.isColimitCokernelColimMapAbutmentGradedCocone`).
In each degree `n` that filtration vanishes for `n + q < k₀`
(`TauCeti.ContinuationSystem.isZero_colimit_indexAbutmentFiltrationFunctor_of_add_lt`).

## Main results

* `TauCeti.ContinuationSystem.isColimitIndexPageXAbutmentGradedCocone`:
  under condition (B), the term at `(p, q)` of a late page of the colimit spectral sequence is the
  direct limit of the graded pieces of the abutments of the stages.
* `TauCeti.ContinuationSystem.colimitPageXIsoCokernelColimMapOfCohomologyGradingEqBot`: it is the
  graded piece of the filtration of the direct limit of the cohomology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.7, Theorem 3.49.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 2.6.15 (filtered colimits of modules are exact).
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

namespace TwistingCocycle

variable {P : Type uP} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)
  (hM : IsDGRightModule h ℳ dM)

/-- **Vanishing of the index spectral sequence in low coefficient degrees.** If the cohomology of
the coefficients vanishes in degrees `< k₀`, the object at `(p, q)` of every page `r ≥ 2` of the
index spectral sequence vanishes when `p + 2q + 1 < k₀`: on the first page it is the cohomology in
degree `p + q` of the graded piece `F_{q+1} / F_q`, a product of copies of `H^{p+2q+1}(ℳ)`. -/
theorem isZero_indexSpectralSequence_page_X_of_cohomologyGrading_eq_bot {k₀ : ℤ}
    (hHk : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hpq : pq.1 + 2 * pq.2 + 1 < k₀) :
    IsZero (((m.indexSpectralSequence dM hM).page r hr).X pq) :=
  (m.indexSpectralSequence dM hM).isZero_page_X_of_le le_rfl
    ((((m.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
      (i := pq.2) (k := pq.1 + pq.2) (hHk _ (by omega))).of_iso
        ((HomologicalComplex.homologyFunctor _ _ _).mapIso
          (m.twistedIndexSubobjectCokernelIso dM hM pq.2)).symm)).of_iso
      (m.indexSpectralSequenceFirstPageXIso dM hM pq)) r hr

end TwistingCocycle

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι)
  (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- The terms at `pq` of the page `r` of the index spectral sequences of the system, as a functor
on `ι`. -/
noncomputable abbrev indexPageXFunctor (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    ι ⥤ ModuleCat.{max uP uM} R :=
  S.indexSpectralSequenceFunctor hM h𝒜 ⋙
    SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
      HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq

variable {k₀ : ℤ} (hHk : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥)

include hHk in
/-- **On every stage, the differentials leaving `(p, q)` vanish from the page `r` on**, as soon as
`p + 2q + 3 < k₀ + r`: their targets vanish, by
`TauCeti.TwistingCocycle.isZero_indexSpectralSequence_page_X_of_cohomologyGrading_eq_bot`. -/
theorem indexSpectralSequence_page_d_eq_zero_of_cohomologyGrading_eq_bot (i : ι) (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    (((S.m i).indexSpectralSequence dM hM).page r hr).d pq (pq + (r, 1 - r)) = 0 :=
  ((S.m i).isZero_indexSpectralSequence_page_X_of_cohomologyGrading_eq_bot hM hHk r hr _
    (by simp only [Prod.fst_add, Prod.snd_add]; omega)).eq_of_tgt _ _

include hHk in
/-- On every stage, the stage `F_{q-r+2}` of the index filtration has no cohomology in degree
`p + q + 1` as soon as `p + 2q + 3 < k₀ + r`, read in the spectral object of the filtration. -/
theorem isZero_indexSpectralObject_H_bot (i : ι) (r : ℤ) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    IsZero (((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        ((S.m i).twistedIndexSubobject_mono hM))).H
      (pq.1 + pq.2 + 1)).obj
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))) :=
  CochainComplex.isZero_spectralObject_H_bot _ _ _ _
    ((S.m i).isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
      fun _ _ ↦ hHk _ (by omega))

/-- **The quotient maps `E_r ↠ E_{r+1}` at `(p, q)` of the stages, as a natural transformation.**
When `p + 2q + 3 < k₀ + r`, the differentials of the page `r` leaving `(p, q)` vanish on every
stage, and the quotient maps `CategoryTheory.SpectralSequence.pageXToNextPageX` of the index
spectral sequences form a natural transformation between the terms at `(p, q)` of the pages `r`
and `r + 1`. -/
noncomputable def indexNextPageXNatTrans (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    S.indexPageXFunctor hM h𝒜 r hr pq ⟶ S.indexPageXFunctor hM h𝒜 (r + 1) (by omega) pq where
  app i := (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
    ((S.m i).indexSpectralSequence dM hM).pageXToNextPageX r (r + 1) rfl (by omega)
      ((ComplexShape.up' _).next_eq' rfl)
      (S.indexSpectralSequence_page_d_eq_zero_of_cohomologyGrading_eq_bot hM hHk i r (by omega)
        pq hrk) ≫
    (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i (r + 1) (by omega) pq).inv
  naturality i j g := by
    dsimp only [Functor.comp_map, SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]
    rw [S.indexSpectralSequenceFunctor_map_hom_f_assoc hM h𝒜 g r hr pq,
      SpectralSequence.Hom.comm_pageXToNextPageX_assoc (hd :=
        S.indexSpectralSequence_page_d_eq_zero_of_cohomologyGrading_eq_bot hM hHk i r (by omega)
          pq hrk)]
    simp only [Category.assoc]
    congr 2
    rw [Iso.eq_inv_comp, ← S.indexSpectralSequenceFunctor_map_hom_f_assoc hM h𝒜 g (r + 1)
      (by omega) pq, Iso.hom_inv_id, Category.comp_id]

/-- The differentials of the pages `r` of the index spectral sequences from `pq₀` to `pq`, as a
natural transformation on `ι`. -/
noncomputable def indexPageDNatTrans (r : ℤ) (hr : 3 ≤ r) (pq₀ pq : ℤ × ℤ) :
    S.indexPageXFunctor hM h𝒜 r hr pq₀ ⟶ S.indexPageXFunctor hM h𝒜 r hr pq where
  app i := (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r hr).d pq₀ pq
  naturality _ _ g := (((S.indexSpectralSequenceFunctor hM h𝒜).map g).hom r hr).comm pq₀ pq

/-- The component of `indexPageDNatTrans` at `i` is the differential of the page `r`. -/
@[simp]
theorem indexPageDNatTrans_app (r : ℤ) (hr : 3 ≤ r) (pq₀ pq : ℤ × ℤ) (i : ι) :
    (S.indexPageDNatTrans hM h𝒜 r hr pq₀ pq).app i =
      (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r hr).d pq₀ pq :=
  (rfl)

/-- At every stage, the differential of the page `r` arriving at `(p, q)` followed by the
quotient map to the page `r + 1` is exact. -/
theorem exact_indexPageDNatTrans_indexNextPageXNatTrans (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    ∃ hzero, (ShortComplex.mk (S.indexPageDNatTrans hM h𝒜 r hr (pq - (r, 1 - r)) pq)
      (S.indexNextPageXNatTrans hM h𝒜 hHk r hr pq hrk) hzero).Exact := by
  have hzero : S.indexPageDNatTrans hM h𝒜 r hr (pq - (r, 1 - r)) pq ≫
      S.indexNextPageXNatTrans hM h𝒜 hHk r hr pq hrk = 0 := by
    ext i : 2
    simp [indexNextPageXNatTrans, indexSpectralSequenceFunctor_obj_page_d]
  refine ⟨hzero, (ShortComplex.exact_iff_evaluation _).2 fun i ↦ ?_⟩
  have hpq₀ : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev pq = pq - (r, 1 - r) :=
    (ComplexShape.up' _).prev_eq' (sub_add_cancel pq _)
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr (pq - (r, 1 - r)))
    (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq)
    (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i (r + 1) (by omega) pq) ?_ ?_)).2
    (((S.m i).indexSpectralSequence dM hM).exact_d_pageXToNextPageX r (r + 1) rfl (by omega)
      ((ComplexShape.up' _).next_eq' rfl)
      (S.indexSpectralSequence_page_d_eq_zero_of_cohomologyGrading_eq_bot hM hHk i r (by omega)
        pq hrk) hpq₀)
  · simp [indexSpectralSequenceFunctor_obj_page_d]
  · simp [indexNextPageXNatTrans]

/-- The canonical map from the page `r` to a later page `r'` at `(p, q)` of the stage `i`: the map
`spectralSequencePageXToPageX r r'` of the spectral object of its index filtration, read on the
terms of `indexSpectralSequenceFunctor`. -/
noncomputable def indexPageXToPageXApp (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (r' : ℤ) (hrr' : r ≤ r') (i : ι) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r hr).X pq ⟶
      (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r' (hr.trans hrr')).X pq :=
  (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
    (CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        ((S.m i).twistedIndexSubobject_mono hM))).spectralSequencePageXToPageX
      r r' (by omega) hrr' pq _ rfl (S.isZero_indexSpectralObject_H_bot hM hHk i r pq hrk)
      (S.isZero_indexSpectralObject_H_bot hM hHk i r' pq (by omega)) ≫
    (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r' (hr.trans hrr') pq).inv

/-- The canonical map from the page `r` to itself is the identity. -/
theorem indexPageXToPageXApp_self (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (i : ι) :
    S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r le_rfl i = 𝟙 _ := by
  simp [indexPageXToPageXApp]

/-- The canonical map to the page `r' + 1` is the canonical map to the page `r'` followed by the
quotient map `E_{r'} ↠ E_{r'+1}`. -/
theorem indexPageXToPageXApp_add_one (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (r' : ℤ) (hrr' : r ≤ r') (i : ι) :
    S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk (r' + 1) (by omega) i =
      S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r' hrr' i ≫
        (S.indexNextPageXNatTrans hM h𝒜 hHk r' (hr.trans hrr') pq (by omega)).app i := by
  simp only [indexPageXToPageXApp, indexNextPageXNatTrans, Category.assoc, Iso.inv_hom_id_assoc]
  rw [pageXToNextPageX_eq_spectralSequencePageXToPageX _ r' (r' + 1) rfl (by omega) pq _ _ _ _ rfl
    (S.isZero_indexSpectralObject_H_bot hM hHk i r' pq (by omega))
    (S.isZero_indexSpectralObject_H_bot hM hHk i (r' + 1) pq (by omega)),
    spectralSequencePageXToPageX_comp_assoc]

/-- The canonical maps from the page `r` to the page `r'` commute with the maps of the system. -/
theorem indexPageXToPageXApp_naturality (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) {i j : ι} (g : i ⟶ j) (r' : ℤ) (hrr' : r ≤ r') :
    (S.indexPageXFunctor hM h𝒜 r hr pq).map g ≫
        S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r' hrr' j =
      S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r' hrr' i ≫
        (S.indexPageXFunctor hM h𝒜 r' (hr.trans hrr') pq).map g := by
  induction r' using Int.inductionOn' (b := r) with
  | zero =>
    rw [indexPageXToPageXApp_self, indexPageXToPageXApp_self]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ r' hrr'' ih =>
    rw [indexPageXToPageXApp_add_one (hrr' := hrr''),
      indexPageXToPageXApp_add_one (hrr' := hrr''), ← Category.assoc, ih hrr'', Category.assoc,
      Category.assoc, NatTrans.naturality]
  | pred r' hr' _ => omega

/-- **The canonical maps from the page `r` to a later page `r'` at `(p, q)`, as a natural
transformation**: the maps `spectralSequencePageXToPageX r r'` of the stages, which only need the
differentials leaving `(p, q)` to vanish. -/
noncomputable def indexPageXToPageXNatTrans (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (r' : ℤ) (hrr' : r ≤ r') :
    S.indexPageXFunctor hM h𝒜 r hr pq ⟶ S.indexPageXFunctor hM h𝒜 r' (hr.trans hrr') pq where
  app := S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r' hrr'
  naturality _ _ g := S.indexPageXToPageXApp_naturality hM h𝒜 hHk r hr pq hrk g r' hrr'

/-- The components of `indexPageXToPageXNatTrans` are the maps `indexPageXToPageXApp`. -/
@[simp]
theorem indexPageXToPageXNatTrans_app (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (r' : ℤ) (hrr' : r ≤ r') (i : ι) :
    (S.indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk r' hrr').app i =
      S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r' hrr' i :=
  (rfl)

/-- The epimorphism from the page `r` of the stage `i` at `(p, q)` onto the graded piece
`F_{q+1} H^{p+q} / F_q H^{p+q}` of its abutment: the map `spectralSequencePageXToEInfty` of the
spectral object of its index filtration, which only needs the differentials leaving `(p, q)` to
vanish, followed by the identification of `E^{p+q}(⊥ ≤ q ≤ q + 1 ≤ ⊤)` with the graded piece. -/
noncomputable def indexPageXToAbutmentGradedApp (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (i : ι) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r hr).X pq ⟶
      cokernel ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
          ((S.m i).twistedIndexSubobject_mono hM))).abutmentFiltrationMap
          pq.2 (pq.1 + pq.2)) :=
  (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
    (CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        ((S.m i).twistedIndexSubobject_mono hM))).spectralSequencePageXToEInfty
      r (by omega) pq _ rfl (S.isZero_indexSpectralObject_H_bot hM hHk i r pq hrk) ≫
    ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        ((S.m i).twistedIndexSubobject_mono hM))).EInftyIsoCokernel
      pq.2 (pq.1 + pq.2)).hom

/-- The map onto the graded piece of the abutment is an epimorphism. -/
theorem epi_indexPageXToAbutmentGradedApp (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (i : ι) :
    Epi (S.indexPageXToAbutmentGradedApp hM h𝒜 hHk r hr pq hrk i) := by
  have : Epi ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
      ((S.m i).twistedIndexSubobject_mono hM))).spectralSequencePageXToEInfty
        r (by omega) pq _ rfl (S.isZero_indexSpectralObject_H_bot hM hHk i r pq hrk)) :=
    inferInstance
  rw [indexPageXToAbutmentGradedApp]
  exact epi_comp _ _

/-- A page `r'` late enough for the stage `i`, in which the generators have index at most `b`, the
epimorphism onto the graded piece factors as the canonical map to the page `r'` followed by the
strong convergence isomorphism at that page. -/
theorem indexPageXToAbutmentGradedApp_eq (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (i : ι) {b : ℤ} (hb : ∀ x, S.ind i x ≤ b) (r' : ℤ)
    (hrr' : r ≤ r') (hrb : b ≤ pq.2 + r' - 1) :
    S.indexPageXToAbutmentGradedApp hM h𝒜 hHk r hr pq hrk i =
      S.indexPageXToPageXApp hM h𝒜 hHk r hr pq hrk r' hrr' i ≫
        (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r'
          (hr.trans hrr') pq
          ((S.m i).isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
            fun _ _ ↦ hHk _ (by omega))
          fun _ _ ↦ (S.m i).isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb
            (by omega) _).hom := by
  rw [indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_hom,
    TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero_eq,
    CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive_hom]
  rw [indexPageXToAbutmentGradedApp, indexPageXToPageXApp]
  -- The pages of `indexSpectralSequence` are those of the spectral object of the filtration only
  -- after unfolding the abbreviations defining it, so `rw` cannot match the composites.
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    spectralSequencePageXToPageX_spectralSequencePageXToEInfty_assoc]
  rfl


/-- **Strong convergence is natural between two stages.** On a page `r` late enough for the stages
`i` and `j`, the strong convergence isomorphisms of the two stages carry the map of `i ≤ j` on the
terms at `(p, q)` to the map on the graded pieces of the abutments. Unlike
`indexSpectralSequenceFunctor_map_hom_f_comp_pageXIsoGradedOfIsZero_hom`, only the two stages are
asked to satisfy the vanishing hypotheses. -/
@[reassoc]
theorem indexPageXFunctor_map_comp_objPageXIsoAbutmentGradedOfIsZero_hom {i j : ι} (g : i ⟶ j)
    (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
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
    (S.indexPageXFunctor hM h𝒜 r hr pq).map g ≫
        (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 j r hr pq hj₀
          hj₃).hom =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i r hr pq hi₀
          hi₃).hom ≫
        (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)).map g := by
  rw [indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_hom,
    indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_hom]
  dsimp only [Functor.comp_map, SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]
  -- As in `indexPageXToAbutmentGradedApp_eq`, the objects of the composites agree only after
  -- unfolding the abbreviations defining the index spectral sequence.
  erw [indexSpectralSequenceFunctor_map_hom_f_assoc,
    ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom,
    Category.assoc]
  -- The two sides differ only in the unfolding of `indexAbutmentGradedFunctor` at `g`.
  rfl

/-- An upper bound for the indices of the generators of the stage `i`. -/
noncomputable def indBound (i : ι) : ℤ :=
  ((Finset.univ : Finset (S.P i)).sup fun x ↦ (S.ind i x).toNat : ℕ)

/-- Every generator of the stage `i` has index at most `indBound i`. -/
theorem ind_le_indBound (i : ι) (x : S.P i) : S.ind i x ≤ S.indBound i :=
  (Int.self_le_toNat _).trans
    (Nat.cast_le.2 (Finset.le_sup (f := fun x ↦ (S.ind i x).toNat) (Finset.mem_univ x)))

/-- **The epimorphisms onto the graded pieces of the abutments, as a natural transformation**: the
maps `indexPageXToAbutmentGradedApp` from the page `r` at `(p, q)`, which need only the
differentials leaving `(p, q)` to vanish. They are natural because on a page late enough for two
stages they are the strong convergence isomorphisms, which are natural. -/
noncomputable def indexPageXToAbutmentGradedNatTrans (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    S.indexPageXFunctor hM h𝒜 r hr pq ⟶
      S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2) where
  app := S.indexPageXToAbutmentGradedApp hM h𝒜 hHk r hr pq hrk
  naturality i j g := by
    let r' := max r (max (S.indBound i - pq.2 + 1) (S.indBound j - pq.2 + 1))
    have hrr' : r ≤ r' := le_max_left _ _
    rw [S.indexPageXToAbutmentGradedApp_eq hM h𝒜 hHk r hr pq hrk j (S.ind_le_indBound j) r' hrr'
        (by omega),
      S.indexPageXToAbutmentGradedApp_eq hM h𝒜 hHk r hr pq hrk i (S.ind_le_indBound i) r' hrr'
        (by omega)]
    -- The maps are typed by the explicit page objects, the functors' maps by their values, which
    -- agree only after unfolding `Functor.comp_obj`, so `rw` cannot match them.
    erw [← Category.assoc, indexPageXToPageXApp_naturality, Category.assoc,
      indexPageXFunctor_map_comp_objPageXIsoAbutmentGradedOfIsZero_hom]
    rfl

/-- The components of `indexPageXToAbutmentGradedNatTrans` are the maps
`indexPageXToAbutmentGradedApp`. -/
@[simp]
theorem indexPageXToAbutmentGradedNatTrans_app (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (i : ι) :
    (S.indexPageXToAbutmentGradedNatTrans hM h𝒜 hHk r hr pq hrk).app i =
      S.indexPageXToAbutmentGradedApp hM h𝒜 hHk r hr pq hrk i :=
  (rfl)

/-- The components of `indexPageXToAbutmentGradedNatTrans` are epimorphisms. -/
theorem epi_indexPageXToAbutmentGradedNatTrans_app (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) (i : ι) :
    Epi ((S.indexPageXToAbutmentGradedNatTrans hM h𝒜 hHk r hr pq hrk).app i) := by
  rw [indexPageXToAbutmentGradedNatTrans_app]
  exact S.epi_indexPageXToAbutmentGradedApp hM h𝒜 hHk r hr pq hrk i

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- **The quotient maps at `(p, q)` become isomorphisms in the colimit** when the colimit spectral
sequence vanishes at the source `(p - r, q + r - 1)` of the differential of the page `r` arriving
at `(p, q)`. At each stage the kernel of the quotient map is the image of that differential, and
colimits of shape `ι` are exact. -/
theorem isIso_colimMap_indexNextPageXNatTrans (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (hsrc : IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r hr).X
      (pq - (r, 1 - r)))) :
    IsIso (colimMap (S.indexNextPageXNatTrans hM h𝒜 hHk r hr pq hrk)) := by
  obtain ⟨hzero, hex⟩ := S.exact_indexPageDNatTrans_indexNextPageXNatTrans hM h𝒜 hHk r hr pq hrk
  have : PreservesFiniteLimits (colim : (ι ⥤ ModuleCat.{max uP uM} R) ⥤ _) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have hcolim := hex.map colim
  have hQ : IsZero (colimit (S.indexPageXFunctor hM h𝒜 r hr (pq - (r, 1 - r)))) :=
    hsrc.of_iso ((S.isColimitPageXMapCocone hM h𝒜 r hr _).coconePointUniqueUpToIso
      (colimit.isColimit _)).symm
  have : Mono (colim.map (S.indexNextPageXNatTrans hM h𝒜 hHk r hr pq hrk)) :=
    hcolim.mono_g (hQ.eq_of_src _ _)
  have : Epi (S.indexNextPageXNatTrans hM h𝒜 hHk r hr pq hrk) :=
    @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun i ↦ by
      dsimp only [indexNextPageXNatTrans]; infer_instance
  rw [← colim_map]
  exact isIso_of_mono_of_epi _

/-- **The canonical maps to later pages become isomorphisms in the colimit** when the colimit
spectral sequence vanishes at the sources of the differentials arriving at `(p, q)` on the pages
`r' ≥ r`. -/
theorem isIso_colimMap_indexPageXToPageXNatTrans (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (hsrc : ∀ (r' : ℤ) (hrr' : r ≤ r'),
      IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r' (hr.trans hrr')).X
        (pq - (r', 1 - r'))))
    (r' : ℤ) (hrr' : r ≤ r') :
    IsIso (colimMap (S.indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk r' hrr')) := by
  induction r' using Int.inductionOn' (b := r) with
  | zero =>
    have : S.indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk r hrr' = 𝟙 _ := by
      ext i : 2
      exact S.indexPageXToPageXApp_self hM h𝒜 hHk r hr pq hrk i
    rw [this, ← colim_map, CategoryTheory.Functor.map_id]
    infer_instance
  | succ r' hrr'' ih =>
    have hT : S.indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk (r' + 1) hrr' =
        S.indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk r' hrr'' ≫
          S.indexNextPageXNatTrans hM h𝒜 hHk r' (hr.trans hrr'') pq (by omega) := by
      ext i : 2
      exact S.indexPageXToPageXApp_add_one hM h𝒜 hHk r hr pq hrk r' hrr'' i
    have := ih hrr''
    have := S.isIso_colimMap_indexNextPageXNatTrans hM h𝒜 hHk r' (hr.trans hrr'') pq (by omega)
      (hsrc r' hrr'')
    rw [hT, ← colim_map, CategoryTheory.Functor.map_comp, colim_map, colim_map]
    infer_instance
  | pred r' hr' _ => omega

/-- The leg at `i` of the cocone of the graded pieces over the term at `(p, q)` of the colimit of
the pages `r`: the inverse of the strong convergence isomorphism on a page `r'` late enough for
the stage `i`, followed by the map into the colimit of the pages `r'` and the inverse of the
colimit of the canonical maps from the page `r` to the page `r'`. -/
noncomputable def indexAbutmentGradedToColimit (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (hsrc : ∀ (r' : ℤ) (hrr' : r ≤ r'),
      IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r' (hr.trans hrr')).X
        (pq - (r', 1 - r')))) (i : ι) :
    (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)).obj i ⟶
      colimit (S.indexPageXFunctor hM h𝒜 r hr pq) :=
  haveI := S.isIso_colimMap_indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk hsrc
    (max r (S.indBound i - pq.2 + 1)) (le_max_left _ _)
  (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero hM h𝒜 i
      (max r (S.indBound i - pq.2 + 1)) (hr.trans (le_max_left _ _)) pq
      ((S.m i).isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
        fun _ _ ↦ hHk _ (by omega))
      fun _ _ ↦ (S.m i).isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM
        (S.ind_le_indBound i) (by omega) _).inv ≫
    colimit.ι (S.indexPageXFunctor hM h𝒜 (max r (S.indBound i - pq.2 + 1))
      (hr.trans (le_max_left _ _)) pq) i ≫
    inv (colimMap (S.indexPageXToPageXNatTrans hM h𝒜 hHk r hr pq hrk
      (max r (S.indBound i - pq.2 + 1)) (le_max_left _ _)))

/-- The leg at `i` of the colimit of the pages `r` factors through the epimorphism onto the graded
piece of the abutment of the stage `i`. -/
theorem indexPageXToAbutmentGradedNatTrans_app_comp_indexAbutmentGradedToColimit (r : ℤ)
    (hr : 3 ≤ r) (pq : ℤ × ℤ) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (hsrc : ∀ (r' : ℤ) (hrr' : r ≤ r'),
      IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r' (hr.trans hrr')).X
        (pq - (r', 1 - r')))) (i : ι) :
    (S.indexPageXToAbutmentGradedNatTrans hM h𝒜 hHk r hr pq hrk).app i ≫
        S.indexAbutmentGradedToColimit hM h𝒜 hHk r hr pq hrk hsrc i =
      colimit.ι (S.indexPageXFunctor hM h𝒜 r hr pq) i := by
  rw [indexPageXToAbutmentGradedNatTrans_app,
    S.indexPageXToAbutmentGradedApp_eq hM h𝒜 hHk r hr pq hrk i (S.ind_le_indBound i)
      (max r (S.indBound i - pq.2 + 1)) (le_max_left _ _) (by omega),
    indexAbutmentGradedToColimit]
  -- The strong convergence isomorphism is typed by the explicit page objects and the colimit leg by
  -- the values of the functor, which agree only after unfolding `Functor.comp_obj`.
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← indexPageXToPageXNatTrans_app, ← ι_colimMap_assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **Convergence of the colimit spectral sequence under condition (B), as a colimit** (BDHO,
Theorem 3.49(ii)). Suppose that the cohomology of the coefficients vanishes in degrees `< k₀`, so
that the differentials leaving `(p, q)` vanish on every stage from the page `r` on
(`p + 2q + 3 < k₀ + r`), and that the colimit spectral sequence vanishes at the sources of the
differentials arriving at `(p, q)` from the page `r` on. Then the term at `(p, q)` of the colimit of
the pages `r` is the direct limit of the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}` of the
abutments of the stages, through the epimorphisms `indexPageXToAbutmentGradedNatTrans`. No bound on
the indices of the generators common to all the stages is needed. -/
noncomputable def isColimitIndexPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r)
    (hsrc : ∀ (r' : ℤ) (hrr' : r ≤ r'),
      IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r' (hr.trans hrr')).X
        (pq - (r', 1 - r')))) :
    IsColimit (Cocone.ofEpiFac (S.indexPageXToAbutmentGradedNatTrans hM h𝒜 hHk r hr pq hrk)
      (S.epi_indexPageXToAbutmentGradedNatTrans_app hM h𝒜 hHk r hr pq hrk)
      (S.indexAbutmentGradedToColimit hM h𝒜 hHk r hr pq hrk hsrc)
      (S.indexPageXToAbutmentGradedNatTrans_app_comp_indexAbutmentGradedToColimit hM h𝒜 hHk r hr
        pq hrk hsrc)) :=
  IsColimit.ofEpiFac _ _ _ _ (colimit.isColimit _)

/-- The colimit spectral sequence vanishes at `(a, b)` from `E₂` on when the direct limit of the
classical homologies vanishes in index `b + 1`. -/
theorem isZero_colimit_indexSpectralSequenceFunctor_page_X_of_isZero_colimit
    {b₀ : ℤ} (hcl : ∀ k q, b₀ ≤ q → IsZero (colimit (S.indexClassicalHomologyFunctor hM h𝒜 k q)))
    (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (hq : b₀ ≤ pq.2 + 1) :
    IsZero (((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r hr).X pq) :=
  (colimit (S.indexSpectralSequenceFunctor hM h𝒜)).isZero_page_X_of_le le_rfl
    ((hcl _ _ hq).of_iso
      ((S.isColimitColimitSecondPageXCocone hM h𝒜 pq.1 pq.2).coconePointUniqueUpToIso
        (colimit.isColimit _))) r hr

/-- **Convergence of the colimit spectral sequence to the direct limit under condition (B)** (BDHO,
Theorem 3.49(ii)). Suppose that the cohomology of the coefficients vanishes in degrees `< k₀` (in
the homological grading of the source, `H_*(𝓕)` is bounded above) and that the direct limit of the
classical homologies vanishes in index `≥ b` (the classical homologies are bounded above uniformly
in the coefficient degree). Then on every page `r ≥ 3` with `b ≤ q + r - 1` and
`p + 2q + 3 < k₀ + r`, the term at `(p, q)` of the colimit of `indexSpectralSequenceFunctor` is the
graded piece `colim F_{q+1} H^{p+q} / colim F_q H^{p+q}` of the filtration of the direct limit of
the cohomology by the direct limits of the pieces `F_q H^{p+q}`. In each degree `n` that filtration
vanishes for `n + q < k₀` (`isZero_colimit_indexAbutmentFiltrationFunctor_of_add_lt`). The
generators of the stages need not have indices bounded by a common bound, unlike in
`indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIndBoundedAbove`. -/
noncomputable def colimitPageXIsoCokernelColimMapOfCohomologyGradingEqBot (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) {b : ℤ}
    (hcl : ∀ k q, b ≤ q → IsZero (colimit (S.indexClassicalHomologyFunctor hM h𝒜 k q)))
    (hrb : b ≤ pq.2 + r - 1) :
    ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r hr).X pq ≅
      cokernel (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 pq.2 (pq.1 + pq.2))) :=
  (S.isColimitPageXMapCocone hM h𝒜 r hr pq).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    (S.isColimitIndexPageXAbutmentGradedCocone hM h𝒜 hHk r hr pq hrk fun r' hrr' ↦
      S.isZero_colimit_indexSpectralSequenceFunctor_page_X_of_isZero_colimit hM h𝒜 hcl r' _ _
        (by simp only [Prod.snd_sub]; omega)).coconePointUniqueUpToIso
      (S.isColimitCokernelColimMapAbutmentGradedCocone hM h𝒜 pq.2 (pq.1 + pq.2))

end Colimit

end ContinuationSystem

end TauCeti
