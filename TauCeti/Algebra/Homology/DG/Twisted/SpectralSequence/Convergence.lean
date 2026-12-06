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
* The pieces `F_q H^n` of the filtrations of the abutments, their inclusions into one another and
  their embeddings into the cohomology `H^n` are natural along the system
  (`TauCeti.ContinuationSystem.indexAbutmentFiltrationFunctor`,
  `TauCeti.ContinuationSystem.indexAbutmentFiltrationMap`,
  `TauCeti.ContinuationSystem.indexAbutmentFiltrationι`), again because homotopic continuation
  cocycles induce the same maps on them. When colimits of shape `ι` are exact, the direct limits
  `lim F_q H^n` embed in the direct limit `lim H^n` of the cohomology and form an increasing
  filtration of it. Exactness also carries the short exact sequences
  `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` to the direct limit. Since direct limits
  preserve cokernels, with no exactness needed, the direct limit of the graded pieces of the
  stages is the cokernel `lim F_{q+1} H^n / lim F_q H^n`, which is then the graded piece of this
  filtration (`TauCeti.ContinuationSystem.colimitIndexAbutmentGradedIso`). Under the chain-level
  bounds, the late pages of the colimit spectral sequence are therefore the graded pieces of the
  filtration of the direct limit of the cohomology
  (`TauCeti.ContinuationSystem.colimitPageXIsoCokernel`). That this filtration is exhaustive and
  bounded below, which convergence to the direct limit also needs, is not proved here.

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
* `TauCeti.ContinuationSystem.indexAbutmentFiltrationFunctor`: the pieces of the filtrations of
  the abutments, as a functor on `ι`, with the natural maps
  `TauCeti.ContinuationSystem.indexAbutmentFiltrationMap`,
  `TauCeti.ContinuationSystem.indexAbutmentFiltrationι` and
  `TauCeti.ContinuationSystem.indexAbutmentGradedπ`.
* `TauCeti.ContinuationSystem.colimitIndexAbutmentGradedIso`: the direct limit of the graded
  pieces is the cokernel of `lim F_q H^n ⟶ lim F_{q+1} H^n`, the graded piece of the filtration
  of the direct limit when colimits of shape `ι` are exact.
* `TauCeti.ContinuationSystem.colimitPageXIsoCokernel`: under the chain-level bounds, a term of a
  late page of the colimit spectral sequence is a graded piece of the filtration of the direct
  limit of the cohomology.

## Main results

* `TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGraded_hom`:
  naturality of strong convergence in continuation cocycles.
* `TauCeti.ParametrizedCocycle.abutmentGradedMap_indexFiltrationMap_eq`: homotopic continuation
  cocycles induce the same maps on the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.isColimitColimitPageXAbutmentGradedCocone`: the late pages of the
  colimit spectral sequence are the direct limits of the graded pieces of the abutments.
* `TauCeti.ContinuationSystem.shortExact_map_colim_indexAbutmentGradedShortComplex`: the direct
  limit of the short exact sequences `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` is short
  exact when colimits of shape `ι` are exact.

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

/-- **Homotopic continuation cocycles induce the same maps on the pieces of the filtrations of the
abutments.** Continuation cocycles joined by a parametrized cocycle, with no entries strictly
increasing the index, induce the same maps `F_q H^n ⟶ F_q H^n` on the pieces of the filtrations of
the cohomology of the twisted complexes, with no condition on how far the homotopy raises the
index. -/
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

/-- **The pieces of the filtrations of the abutments of a continuation system**, as a functor on
`ι`: `i` goes to the piece `F_q H^n` of the filtration of the cohomology of the twisted complex of
`m i`, and `i ≤ j` to the map induced by the continuation cocycle `ν`. It is a functor because
homotopic continuation cocycles induce the same maps on these pieces. The body is exposed because
the statements of `indexAbutmentFiltrationFunctor_obj` and `indexAbutmentFiltrationFunctor_map`
only typecheck by unfolding its values. -/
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

/-- **The embeddings of the pieces of the filtrations into the cohomology**, natural in `i`: at
`i`, the embedding of `F_q H^n` into the abutment, identified with the cohomology `H^n` of the
twisted complex of `m i` (`CochainComplex.filtrationAbutmentIso`), the value of
`TauCeti.ContinuationSystem.homologyFunctor` at `i`. -/
noncomputable def indexAbutmentFiltrationι (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 q n ⟶ S.homologyFunctor hM n where
  app i := (CochainComplex.spectralObject
      ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι q n ≫
    (CochainComplex.filtrationAbutmentIso _ _ n).hom
  naturality _ _ g :=
    (S.ν (leOfHom g)).opcyclesMapOfHom_indexFiltrationMap_comp_abutmentFiltrationι hM
      (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) q n

/-- The component of `indexAbutmentFiltrationι` at `i` is the embedding of `F_q H^n` into the
cohomology of the twisted complex of `m i`. -/
@[simp]
theorem indexAbutmentFiltrationι_app (q n : ℤ) (i : ι) :
    (S.indexAbutmentFiltrationι hM h𝒜 q n).app i =
      (CochainComplex.spectralObject
        ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationι q n ≫
        (CochainComplex.filtrationAbutmentIso _ _ n).hom :=
  (rfl)

-- Instance search does not find the monomorphism instances of `abutmentFiltrationι` and of the
-- isomorphism here, so they are given as terms.
instance (q n : ℤ) (i : ι) : Mono ((S.indexAbutmentFiltrationι hM h𝒜 q n).app i) :=
  mono_comp' (instMonoAbutmentFiltrationι _ q n) (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _))

instance (q n : ℤ) : Mono (S.indexAbutmentFiltrationι hM h𝒜 q n) :=
  NatTrans.mono_of_mono_app _

/-- **The inclusions `F_q H^n ⟶ F_{q+1} H^n` of the pieces of the filtrations**, natural in `i`. -/
noncomputable def indexAbutmentFiltrationMap (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 q n ⟶
      S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n where
  app i := (CochainComplex.spectralObject
    ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n
  naturality _ _ _ := (abutmentFiltrationMap_naturality _ q n).symm

/-- The component of `indexAbutmentFiltrationMap` at `i` is the inclusion `F_q H^n ⟶ F_{q+1} H^n`
for the twisted complex of `m i`. -/
@[simp]
theorem indexAbutmentFiltrationMap_app (q n : ℤ) (i : ι) :
    (S.indexAbutmentFiltrationMap hM h𝒜 q n).app i =
      (CochainComplex.spectralObject
        ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n :=
  (rfl)

/-- The inclusions of the pieces are compatible with their embeddings into the cohomology. -/
@[reassoc (attr := simp)]
theorem indexAbutmentFiltrationMap_comp_indexAbutmentFiltrationι (q n : ℤ) :
    S.indexAbutmentFiltrationMap hM h𝒜 q n ≫ S.indexAbutmentFiltrationι hM h𝒜 (q + 1) n =
      S.indexAbutmentFiltrationι hM h𝒜 q n := by
  ext i : 2
  exact abutmentFiltrationMap_ι_assoc _ q n _

/-- **The projections `F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` onto the graded pieces**, natural in
`i`. -/
noncomputable def indexAbutmentGradedπ (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n ⟶ S.indexAbutmentGradedFunctor hM h𝒜 q n where
  app i := cokernel.π ((CochainComplex.spectralObject
    ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n)
  naturality _ _ _ := (π_abutmentGradedMap _ q n).symm

/-- The component of `indexAbutmentGradedπ` at `i` is the projection onto the cokernel of
`F_q H^n ⟶ F_{q+1} H^n` for the twisted complex of `m i`. -/
@[simp]
theorem indexAbutmentGradedπ_app (q n : ℤ) (i : ι) :
    (S.indexAbutmentGradedπ hM h𝒜 q n).app i = cokernel.π ((CochainComplex.spectralObject
      ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n) :=
  (rfl)

@[reassoc (attr := simp)]
theorem indexAbutmentFiltrationMap_comp_indexAbutmentGradedπ (q n : ℤ) :
    S.indexAbutmentFiltrationMap hM h𝒜 q n ≫ S.indexAbutmentGradedπ hM h𝒜 q n = 0 := by
  ext i : 2
  exact cokernel.condition _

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
  -- Instance search does not see through the components of the natural maps, nor does it find
  -- that the projection onto this cokernel is an epimorphism, so these are given as local facts.
  mono_f :=
    have (i : ι) : Mono ((S.indexAbutmentFiltrationMap hM h𝒜 q n).app i) :=
      inferInstanceAs (Mono (abutmentFiltrationMap _ q n))
    NatTrans.mono_of_mono_app (S.indexAbutmentFiltrationMap hM h𝒜 q n)
  epi_g :=
    have (i : ι) : Epi ((S.indexAbutmentGradedπ hM h𝒜 q n).app i) := coequalizer.π_epi
    NatTrans.epi_of_epi_app (S.indexAbutmentGradedπ hM h𝒜 q n)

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

That colimit is the graded piece of the filtration of the direct limit of the cohomology
(`TauCeti.ContinuationSystem.colimitPageXIsoCokernel`). -/
noncomputable def isColimitColimitPageXAbutmentGradedCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    IsColimit (S.colimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb) :=
  (IsColimit.precomposeInvEquiv _ _).symm (S.isColimitPageXMapCocone hM h𝒜 r hr pq)

/-! ### The filtration of the direct limit of the cohomology -/

-- Instance search for `HasColimit` of a functor to `ModuleCat.{max uP uM} R` tries the instances of
-- `ModuleCat` first and gets stuck on their universe constraints, so the instance coming from
-- `HasColimitsOfShape` is tried first here.
attribute [local instance high] instHasColimitOfHasColimitsOfShape

omit [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)] in
/-- The inclusions of the direct limits of the pieces of the filtrations are compatible with their
maps to the direct limit of the cohomology. -/
@[reassoc (attr := simp)]
theorem colimMap_indexAbutmentFiltrationMap_comp_colimMap_indexAbutmentFiltrationι (q n : ℤ) :
    colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n) ≫
        colimMap (S.indexAbutmentFiltrationι hM h𝒜 (q + 1) n) =
      colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n) := by
  rw [← colim_map, ← colim_map, ← colim_map, ← Functor.map_comp,
    indexAbutmentFiltrationMap_comp_indexAbutmentFiltrationι]

/-- Since colimits of shape `ι` are exact, the direct limit of the short exact sequences
`F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` is short exact. -/
theorem shortExact_map_colim_indexAbutmentGradedShortComplex (q n : ℤ) :
    ((S.indexAbutmentGradedShortComplex hM h𝒜 q n).map colim).ShortExact := by
  have : PreservesFiniteLimits (colim : (ι ⥤ ModuleCat.{max uP uM} R) ⥤ _) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  exact (S.shortExact_indexAbutmentGradedShortComplex hM h𝒜 q n).map_of_exact colim

/-- **The direct limit of the pieces `F_q H^n` embeds in the direct limit of the cohomology**,
since colimits of shape `ι` are exact. Its image is the `q`th piece of the filtration of the
direct limit of the cohomology. -/
instance (q n : ℤ) : Mono (colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)) := by
  have : PreservesFiniteLimits (colim : (ι ⥤ ModuleCat.{max uP uM} R) ⥤ _) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  rw [← colim_map]
  infer_instance

/-- The pieces of the filtration of the direct limit of the cohomology increase with `q`. -/
instance (q n : ℤ) : Mono (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) :=
  (S.shortExact_map_colim_indexAbutmentGradedShortComplex hM h𝒜 q n).mono_f

omit [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)] in
/-- **The direct limit of the graded pieces is the graded piece of the direct limit.** Since taking
direct limits preserves cokernels, the direct limit of the graded pieces `F_{q+1} H^n / F_q H^n` of
the stages is the cokernel of the map `lim F_q H^n ⟶ lim F_{q+1} H^n`. When colimits of shape `ι`
are exact, this map is the inclusion of the pieces of the filtration of the direct limit of the
cohomology. -/
noncomputable def colimitIndexAbutmentGradedIso (q n : ℤ) :
    colimit (S.indexAbutmentGradedFunctor hM h𝒜 q n) ≅
      cokernel (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) :=
  isColimitCoforkMapOfIsColimit' colim _
    (S.shortExact_indexAbutmentGradedShortComplex hM h𝒜 q n).gIsCokernel
    |>.coconePointUniqueUpToIso (colimit.isColimit _)

omit [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)] in
/-- Through `colimitIndexAbutmentGradedIso`, the direct limit of the projections onto the graded
pieces is the projection onto the cokernel. -/
@[reassoc (attr := simp)]
theorem colimMap_indexAbutmentGradedπ_comp_colimitIndexAbutmentGradedIso_hom (q n : ℤ) :
    colimMap (S.indexAbutmentGradedπ hM h𝒜 q n) ≫
        (S.colimitIndexAbutmentGradedIso hM h𝒜 q n).hom =
      cokernel.π (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCoforkMapOfIsColimit' colim _
      (S.shortExact_indexAbutmentGradedShortComplex hM h𝒜 q n).gIsCokernel)
    (colimit.isColimit _) WalkingParallelPair.one

omit [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)] in
/-- Through `colimitIndexAbutmentGradedIso`, the class at the stage `i` of an element of
`F_{q+1} H^n` goes to the class of its image in the direct limit. -/
@[reassoc (attr := simp)]
theorem π_ι_colimitIndexAbutmentGradedIso_hom (q n : ℤ) (i : ι) :
    cokernel.π ((CochainComplex.spectralObject
        ((S.m i).twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap q n) ≫
        colimit.ι (S.indexAbutmentGradedFunctor hM h𝒜 q n) i ≫
          (S.colimitIndexAbutmentGradedIso hM h𝒜 q n).hom =
      colimit.ι (S.indexAbutmentFiltrationFunctor hM h𝒜 (q + 1) n) i ≫
        cokernel.π (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 q n)) := by
  rw [← colimMap_indexAbutmentGradedπ_comp_colimitIndexAbutmentGradedIso_hom, ι_colimMap_assoc,
    indexAbutmentGradedπ_app]
  -- The two sides now differ only in the unfolding `indexAbutmentGradedFunctor_obj` of the source
  -- of `colimit.ι` at `i` as the cokernel of `abutmentFiltrationMap q n`; the type is dependent,
  -- so `rw` cannot perform it.
  rfl

/-- **Late pages of the colimit spectral sequence are the graded pieces of the filtration of the
direct limit.** This is the identification of the late pages that the convergence of BDHO,
Theorem 3.49(ii), under chain-level bounds stronger than its condition (A), builds on; the
exhaustiveness and boundedness of the filtration are not proved here. Suppose that the
coefficients are concentrated in cohomological degrees `≤ 0` and that the generators of all the
twisted complexes of the system have index greater than `a`. Then on every page `r ≥ 3` with
`q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the term at `(p, q)` of the colimit of
`indexSpectralSequenceFunctor` is the graded piece `F_{q+1} / F_q` of the filtration of the direct
limit of the cohomology in degree `p + q` by the direct limits `F_q = lim F_q H^{p+q}` of the
pieces of the stages, which embed in that direct limit. -/
noncomputable def colimitPageXIsoCokernel (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page r).X pq ≅
      cokernel (colimMap (S.indexAbutmentFiltrationMap hM h𝒜 pq.2 (pq.1 + pq.2))) :=
  (S.isColimitColimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb
    |>.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫ S.colimitIndexAbutmentGradedIso hM h𝒜 _ _

/-- Through `colimitPageXIsoCokernel`, the map from the term at `(p, q)` of page `r` at the stage
`i` is the strong convergence isomorphism of `m i`, followed by the map of graded pieces into the
direct limit and `colimitIndexAbutmentGradedIso`. -/
@[reassoc]
theorem ι_colimitPageXIsoCokernel_hom (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) (i : ι) :
    ((colimit.ι (S.indexSpectralSequenceFunctor hM h𝒜) i).hom r).f pq ≫
        (S.colimitPageXIsoCokernel hM h𝒜 hℳ ha r hr pq hra hrb).hom =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).hom ≫
        colimit.ι (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) i ≫
          (S.colimitIndexAbutmentGradedIso hM h𝒜 _ _).hom := by
  -- The leg at `i` of the cocone `colimitPageXAbutmentGradedCocone` is the inverse of the strong
  -- convergence isomorphism of `m i` followed by the map of pages into the colimit.
  have key : ((colimit.ι (S.indexSpectralSequenceFunctor hM h𝒜) i).hom r).f pq ≫
      ((S.isColimitColimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb)
        |>.coconePointUniqueUpToIso (colimit.isColimit _)).hom =
      (S.indexSpectralSequenceFunctorObjPageXIsoAbutmentGraded hM h𝒜 hℳ ha i r hr pq hra hrb).hom ≫
        colimit.ι (S.indexAbutmentGradedFunctor hM h𝒜 pq.2 (pq.1 + pq.2)) i := by
    rw [← Iso.inv_comp_eq]
    -- The middle object of the composite is the vertex of the cocone only up to the unfolding
    -- `colimitPageXAbutmentGradedCocone_pt`, so `rw` and `simp` find no composite to reassociate
    -- here, and `Category.assoc` is applied as a term.
    exact (Category.assoc _ _ _).symm.trans (IsColimit.comp_coconePointUniqueUpToIso_hom
      (S.isColimitColimitPageXAbutmentGradedCocone hM h𝒜 hℳ ha r hr pq hra hrb)
      (colimit.isColimit _) i)
  -- `colimitPageXIsoCokernel` is by definition the composite of the isomorphism in `key` with
  -- `colimitIndexAbutmentGradedIso`. Its source is the vertex of the cocone only up to
  -- `colimitPageXAbutmentGradedCocone_pt`, so unfolding it with `rw` or `simp` produces an
  -- ill-typed term, and `key` is applied up to this unfolding.
  exact (reassoc_of% key) _

end Colimit

end ContinuationSystem

end TauCeti
