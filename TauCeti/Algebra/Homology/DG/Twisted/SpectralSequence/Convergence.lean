/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.FirstPage
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.DirectLimit
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Exhaustive

import Mathlib.Data.Fintype.Order

/-!
# Convergence of the index spectral sequence of a continuation system

Let `S` be a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`), over a
differential graded algebra concentrated in cohomological degrees `≤ 0`, with coefficients in a
differential graded right module `ℳ`. The index spectral sequences of its twisted complexes, from
`E₂` on, form a functor on `ι` (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor`), whose
colimit has as second page the direct limit of the classical homologies
(`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`). This file identifies the later
pages of the colimit with the direct limit of the graded pieces of the abutments, under the
bounds of condition (A) of Barraud–Damian–Humilière–Oancea, Theorem 3.49(ii), in a chain-level
form: the coefficients are concentrated in cohomological degrees `≤ 0` (in homological grading,
`ℳ` is bounded below), and the generators of all the twisted complexes of the system have index
greater than a common bound `a`.

* For a single twisting cocycle whose generators have index greater than `a`, with such
  coefficients, the index spectral sequence converges strongly: on every page `r ≥ 2` with
  `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the object at `(p, q)` is the graded piece
  `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted complex
  (`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`). The bound on `r` depends on `a`
  and `(p, q)` only, not on the largest index of a generator. Continuation maps induce, through
  these isomorphisms, the maps on the graded pieces
  (`TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom`).
* The graded pieces of the abutments of a continuation system form a functor on `ι`
  (`TauCeti.ContinuationSystem.indexAbutmentGradedFunctor`), with no hypothesis on the coefficients
  or the indices: the continuation cocycles compose only up to homotopy, but any homotopy, even
  one that does not preserve the index filtrations, induces the same maps on the graded pieces of
  the abutments
  (`CochainComplex.abutmentGradedMap_spectralObjectMap_filtrationFunctorMap_eq_of_homotopy`).
* Under the bounds of condition (A), on every such page `r ≥ 3` the strong convergence
  isomorphisms form a natural isomorphism between the terms at `(p, q)` of the index spectral
  sequences and the graded pieces in degree `p + q`
  (`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`). So when
  colimits of shape `ι` of modules exist and are exact, as filtered colimits are, the term at
  `(p, q)` of page `r` of the colimit spectral sequence is the direct limit of the graded pieces
  `F_{q+1} H^{p+q} / F_q H^{p+q}` of the stages
  (`TauCeti.ContinuationSystem.isColimitColimitPageXAbutmentGradedCocone`).

For a system of Floer complexes of Hamiltonians of increasing slopes with coefficients in a DG local
system, the direct limit of the cohomologies of the stages is symplectic homology with DG
coefficients. Without the common bound `a` the identification fails: for the system of powers of a
cycle `u` of degree `-1` the second page of the colimit vanishes while the direct limit does not
(`TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers_addMonoidAlgebra`).

## Main definitions

* `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGraded`: strong convergence of the index
  spectral sequence of a twisting cocycle.
* `TauCeti.ContinuationSystem.indexAbutmentGradedFunctor`: the graded pieces of the abutments of a
  continuation system, as a functor on `ι`.
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded`: under the
  bounds of condition (A), a term of a late page at a stage is the graded piece of its abutment.
* `TauCeti.ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded`: under the
  bounds of condition (A), the terms of a late page of the index spectral sequences are naturally
  the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.colimitPageXAbutmentGradedCocone`: the term of a late page of the
  colimit spectral sequence, as a cocone over the graded pieces.

## Main results

* `TauCeti.TwistingCocycle.isZero_cokernel_twistedIndexSubobject_X`: for coefficients in
  cohomological degrees `≤ 0`, the graded pieces of the index filtration vanish in high degrees.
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

namespace TwistingCocycle

variable {P : Type uP} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)
  (hM : IsDGRightModule h ℳ dM)

/-- For coefficients concentrated in cohomological degrees `≤ 0`, the twisted complex vanishes in
each degree `k` with `0 < k + ind x` for every generator `x`: the component of an element of
degree `k` at `x` lies in `ℳ (k + ind x)`. -/
theorem isZero_twistedCochainComplex_X (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {k : ℤ}
    (hk : ∀ x, 0 < k + ind x) : IsZero ((m.twistedCochainComplex dM hM).X k) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun f g ↦ (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k).injective
    (Subtype.ext (funext fun x ↦ ?_))⟩
  have hf := mem_twistedTotalGrading_iff.mp
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k f).property x
  have hg := mem_twistedTotalGrading_iff.mp
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k g).property x
  rw [hℳ _ (hk x), Submodule.mem_bot] at hf hg
  rw [hf, hg]

/-- For coefficients concentrated in cohomological degrees `≤ 0`, the graded piece
`F_{i+1} / F_i` of the index filtration vanishes in each degree `k` with `0 < k + i + 1`. -/
theorem isZero_cokernel_twistedIndexSubobject_X (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {i k : ℤ}
    (hik : 0 < k + (i + 1)) :
    IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).X k) := by
  -- The generic cokernel comparison is stated for the extension of the filtration to `EInt`,
  -- whose values at integers agree with the filtration only up to the equation
  -- `CochainComplex.filtrationEInt_coe`.
  have key : ∀ (S T : Subobject (m.twistedCochainComplex dM hM))
      (_ : S = m.twistedIndexSubobject hM i) (_ : T = m.twistedIndexSubobject hM (i + 1))
      (h : S ≤ T), IsZero ((cokernel (Subobject.ofLE S T h)).X k) →
        IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
          (m.twistedIndexSubobject hM (i + 1))
          (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).X k) := by
    rintro S T rfl rfl h hST
    exact hST
  refine key _ _ (CochainComplex.filtrationEInt_coe _ i)
    (CochainComplex.filtrationEInt_coe _ (i + 1))
    (CochainComplex.monotone_filtrationEInt _ (m.twistedIndexSubobject_mono hM)
      (leOfHom (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : i = i) rfl)))) ?_
  exact IsZero.of_iso (isZero_twistedCochainComplex_X
      (0 : TwistingCocycle 𝒜 d {x // ind x = i + 1} fun x ↦ ind x) hM hℳ
      fun x ↦ by rw [x.property]; exact hik)
    ((HomologicalComplex.eval _ _ k).mapIso
      ((CochainComplex.cokernelFiltrationFunctorMapIso (m.twistedIndexSubobject hM)
        (m.twistedIndexSubobject_mono hM)
        (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : i = i) rfl))).symm ≪≫
      m.twistedIndexCokernelIso dM hM i))

/-- **The index filtration is exhaustive**: every element of the twisted complex lies in some
stage. -/
theorem exists_mem_range_twistedIndexSubobject_arrow_f (n : ℤ)
    (f : (m.twistedCochainComplex dM hM).X n) :
    ∃ i, f ∈ LinearMap.range ((m.twistedIndexSubobject hM i).arrow.f n).hom := by
  obtain ⟨b, hb⟩ := Finite.exists_le ind
  exact ⟨b, (m.mem_range_twistedIndexSubobject_arrow_f_iff hM b n f).2
    fun x hx ↦ absurd (hb x) (not_le.2 hx)⟩

/-- **Strong convergence of the index spectral sequence.** Suppose that the coefficients are
concentrated in cohomological degrees `≤ 0` and that every generator has index greater than `a`.
Then, on every page `r ≥ 2` with `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the object at `(p, q)` is
the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted
complex. The bound on `r` does not depend on the largest index of a generator. -/
noncomputable def indexSpectralSequencePageXIsoGraded (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {a : ℤ}
    (ha : ∀ x, a < ind x) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive
    (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM) r hr pq
    (m.exists_mem_range_twistedIndexSubobject_arrow_f hM _)
    (Subobject.isZero_homology_of_eq_bot _ (le_bot_iff.mp ((m.twistedIndexSubobject_mono hM
      hra).trans (m.twistedIndexSubobject_eq_bot hM ha).le)) _)
    fun i hi ↦ ShortComplex.isZero_homology_of_isZero_X₂ _
      (m.isZero_cokernel_twistedIndexSubobject_X hM hℳ (i := i) (k := pq.1 + pq.2 - 1) (by omega))

end TwistingCocycle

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
  rw [indexSpectralSequenceMap_eq]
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
theorem indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded_hom (i : ι) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((S.m i).indexSpectralSequencePageXIsoGraded hM hℳ (ha i) r (by omega) pq hra hrb).hom :=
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
theorem indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded_app (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    (S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded hM h𝒜 hℳ ha r hr pq hra hrb).app i =
      S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb :=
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
of the abutments** (BDHO, Theorem 3.49(ii), under a chain-level form of its condition (A)).
Suppose that the coefficients are concentrated in cohomological degrees `≤ 0` and that the
generators of all the twisted complexes of the system have index greater than `a`. Then on every
page `r ≥ 3` with `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the term at `(p, q)` of the colimit of
`indexSpectralSequenceFunctor` is the colimit over `ι` of the graded pieces
`F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the cohomology of the twisted complexes of
the system, through the cocone `colimitPageXAbutmentGradedCocone`. -/
noncomputable def isColimitColimitPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    IsColimit (S.colimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb) :=
  (IsColimit.precomposeInvEquiv _ _).symm (S.isColimitPageXMapCocone hM h𝒜 r hr pq)

end Colimit

end ContinuationSystem

end TauCeti
