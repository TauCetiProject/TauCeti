/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Hom
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Convergence

/-!
# The comparison theorem for morphisms of continuation systems

A morphism `φ : S ⟶ S'` of continuation systems over a preorder `ι`
(`TauCeti.ContinuationSystem.Hom`) is a continuation cocycle `σ i : m i → m' i` at each `i`,
commuting with the continuation cocycles of the systems up to parametrized cocycles. It induces a
map of the direct limits of the cohomology of the twisted complexes
(`TauCeti.ContinuationSystem.homologyMap`). This file proves that this map is an isomorphism as soon
as `φ` induces an isomorphism on the direct limits of the second pages of the index spectral
sequences, that is, on the direct limits of the classical homologies with coefficients in the
cohomology of the coefficient module, under the bounds under which those spectral sequences
converge.

Over an algebra concentrated in cohomological degrees `≤ 0`, the continuation cocycles `σ i` do not
raise the index, so they induce:

* a morphism of the index spectral sequences of the systems from `E₂` on, natural in `i` since the
  two composites around a square are joined by a parametrized cocycle
  (`TauCeti.ContinuationSystem.Hom.indexSpectralSequenceNatTrans`), which is on `E₂` the map
  induced by the classical continuation maps of the `σ i`
  (`TauCeti.ContinuationSystem.Hom.indexClassicalHomologyNatTrans`,
  `Hom.whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom`);
* maps of the pieces `F_q H^n` and of the graded pieces `F_{q+1} H^n / F_q H^n` of the filtrations
  of the abutments (`TauCeti.ContinuationSystem.Hom.indexAbutmentFiltrationNatTrans`,
  `TauCeti.ContinuationSystem.Hom.indexAbutmentGradedNatTrans`), compatible with the inclusions,
  the projections and the embeddings into the cohomology.

The comparison theorem
(`TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage`) then
runs as for a single filtered complex, through the direct limits. Suppose that colimits of shape
`ι` of modules exist and are exact, as filtered colimits are, that the cohomology of the
coefficients vanishes in degrees greater than some `k₀` (in homological grading, `H(ℳ)` is bounded
below by `-k₀`) and that the generators of all the twisted complexes of both systems have index
greater than a common bound `a`.

* The direct limits of the index spectral sequences are the colimit spectral sequences, computed
  page by page, so an isomorphism of direct limits on `E₂` is an isomorphism of colimit spectral
  sequences, hence of direct limits on every later page
  (`Hom.isIso_colimMap_whiskerRight_indexSpectralSequenceNatTrans_of_le`).
* By strong convergence at each stage, natural in the `σ i`, a term of a late enough page is the
  graded piece of the abutment, so `φ` induces isomorphisms of the direct limits of the graded
  pieces (`TauCeti.ContinuationSystem.Hom.isIso_colimMap_indexAbutmentGradedNatTrans`).
* The direct limits of the pieces `F_q H^n` vanish for `q ≤ a`, and the direct limits of the short
  exact sequences `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n` stay short exact, so by the five
  lemma and induction on `q` the maps of the direct limits of the pieces are isomorphisms
  (`TauCeti.ContinuationSystem.Hom.isIso_colimMap_indexAbutmentFiltrationNatTrans`).
* These direct limits form an increasing exhaustive filtration of the direct limit of the
  cohomology, so the map of direct limits is bijective.

The common bound `a` cannot be dropped: without it the colimit of the graded pieces need not
recover the direct limit. For the system of powers of `u` over `R[u]` (`u` in degree `-1`), with
coefficients `R[u]` acting on itself, whose indices escape downwards, the direct limits of all the
pages from `E₂` on vanish
(`ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X_powers`) while the direct
limit of the cohomology does not
(`TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers_addMonoidAlgebra`).
This is the comparison step of Theorem K of Barraud, Damian, Humilière and Oancea for coefficients
with homology bounded below: the chain maps from the DG Floer complexes of a cotangent bundle to the
DG Morse complexes of the free loop space form a morphism of continuation systems, which the
classical Viterbo isomorphism makes an isomorphism on the direct limits of the classical
homologies. Since the bound `k₀` is arbitrary, the comparison theorem applies to every coefficient
module with cohomology bounded above. This is the class of coefficients on which
`TauCeti.ContinuationSystem.isIso_app_of_forall_cohomologyGrading_eq_bot` takes its input, but that
lemma takes a natural transformation of the functors
`TauCeti.ContinuationSystem.directLimitFunctor`. Extending the comparison theorem to all
coefficients therefore still requires assembling the maps `colimMap (homologyMap φ hM n)`, over
all coefficient modules, into such a natural transformation, which is not constructed here.

## Main definitions

* `TauCeti.ContinuationSystem.Hom.indexSpectralSequenceNatTrans`: the morphism of index spectral
  sequences of a morphism of continuation systems, from `E₂` on.
* `TauCeti.ContinuationSystem.Hom.indexClassicalHomologyNatTrans`: the map of classical homologies.
* `TauCeti.ContinuationSystem.Hom.indexAbutmentFiltrationNatTrans`,
  `TauCeti.ContinuationSystem.Hom.indexAbutmentGradedNatTrans`: the maps of the pieces and of the
  graded pieces of the filtrations of the abutments.

## Main results

* `TauCeti.ContinuationSystem.Hom.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage`: the
  comparison theorem for direct limits, from the second pages of the index spectral sequences.
* `Hom.isIso_colimMap_homologyMap_of_isIso_colimMap_indexClassicalHomologyNatTrans`:
  the same, from the classical homologies.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem 3.49 and the proof of Theorem K
  (§4).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Comparison Theorem 5.2.12 and Theorem 2.6.15 (filtered colimits of modules are exact).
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

namespace ContinuationSystem.Hom

variable {ι : Type w} [Preorder ι] {S S' S'' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}
  (φ : S ⟶ S') (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-! ### The maps induced on the index spectral sequences and on the abutments -/

section Nonpos

variable {P Q T : Type uP} [Fintype P] [Fintype Q] [Fintype T] {indP : P → ℤ} {indQ : Q → ℤ}
  {indT : T → ℤ} {mP : TwistingCocycle 𝒜 d P indP} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mT : TwistingCocycle 𝒜 d T indT} (ν₁ : ContinuationCocycle mP mQ)
  (ν₂ : ContinuationCocycle mQ mT)

/-- `ContinuationCocycle.indexFiltrationMap_comp` over an algebra concentrated in degrees `≤ 0`,
where every continuation cocycle satisfies the index hypotheses. -/
private theorem indexFiltrationMap_comp_of_nonpos :
    (ν₁.comp h ν₂).indexFiltrationMap hM (fun _ _ ↦ (ν₁.comp h ν₂).ν_eq_zero_of_lt_of_nonpos h𝒜) =
      ν₁.indexFiltrationMap hM (fun _ _ ↦ ν₁.ν_eq_zero_of_lt_of_nonpos h𝒜) ≫
        ν₂.indexFiltrationMap hM (fun _ _ ↦ ν₂.ν_eq_zero_of_lt_of_nonpos h𝒜) :=
  ContinuationCocycle.indexFiltrationMap_comp hM ν₁ ν₂ _ _ _

/-- `ContinuationCocycle.indexSpectralSequenceMap_comp` over an algebra concentrated in degrees
`≤ 0`, where every continuation cocycle satisfies the index hypotheses. -/
private theorem indexSpectralSequenceMap_comp_of_nonpos :
    (ν₁.comp h ν₂).indexSpectralSequenceMap hM
        (fun _ _ ↦ (ν₁.comp h ν₂).ν_eq_zero_of_lt_of_nonpos h𝒜) =
      ν₁.indexSpectralSequenceMap hM (fun _ _ ↦ ν₁.ν_eq_zero_of_lt_of_nonpos h𝒜) ≫
        ν₂.indexSpectralSequenceMap hM (fun _ _ ↦ ν₂.ν_eq_zero_of_lt_of_nonpos h𝒜) :=
  ContinuationCocycle.indexSpectralSequenceMap_comp hM ν₁ ν₂ _ _ _

end Nonpos

/-- **The morphism of index spectral sequences of a morphism of continuation systems**, from `E₂`
on: at `i`, the morphism of index spectral sequences of the continuation cocycle `σ i` with its
first page dropped. It is natural because, over an algebra concentrated in degrees `≤ 0`, the two
composites around each square, joined by a parametrized cocycle, induce the same morphism from
`E₂` on. -/
noncomputable def indexSpectralSequenceNatTrans :
    S.indexSpectralSequenceFunctor hM h𝒜 ⟶ S'.indexSpectralSequenceFunctor hM h𝒜 where
  app i := SpectralSequence.reindexMap (r₀' := 3) 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
    ((φ.σ i).indexSpectralSequenceMap hM fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜)
  naturality i j g := by
    obtain ⟨η⟩ := φ.nonempty_comm (leOfHom g)
    -- Reindexing is functorial by definition, so both composites are the reindexed morphisms of
    -- the composite cocycles, which `η` joins. The maps of `indexSpectralSequenceFunctor` are by
    -- definition reindexed morphisms (`indexSpectralSequenceFunctor_map`), which `rfl` unfolds;
    -- rewriting with that lemma instead produces an ill-typed motive.
    refine Eq.trans ?_ ((η.reindexMap_indexSpectralSequenceMap_eq hM h𝒜).trans ?_)
    all_goals
      rw [indexSpectralSequenceMap_comp_of_nonpos hM h𝒜, SpectralSequence.reindexMap_comp]
      rfl

/-- The component of `indexSpectralSequenceNatTrans` at `i` is the morphism of index spectral
sequences of `σ i`, with its first page dropped. -/
@[simp]
theorem indexSpectralSequenceNatTrans_app (i : ι) :
    (φ.indexSpectralSequenceNatTrans hM h𝒜).app i =
      SpectralSequence.reindexMap (c' := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))
        (r₀' := 3) 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
        ((φ.σ i).indexSpectralSequenceMap hM fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜) :=
  (rfl)

/-- The identity morphism induces the identity of index spectral sequences. -/
@[simp]
theorem indexSpectralSequenceNatTrans_id :
    indexSpectralSequenceNatTrans (𝟙 S) hM h𝒜 = 𝟙 _ := by
  ext i : 2
  rw [indexSpectralSequenceNatTrans_app, NatTrans.id_app]
  simp only [ContinuationSystem.id_σ, ContinuationCocycle.indexSpectralSequenceMap_refl,
    SpectralSequence.reindexMap_id]
  -- The identity is taken at a value of `indexSpectralSequenceFunctor`, which agrees with the
  -- reindexed index spectral sequence only by unfolding that functor
  -- (`indexSpectralSequenceFunctor_obj`).
  rfl

/-- A composite of morphisms induces the composite of the morphisms of index spectral sequences. -/
@[simp, reassoc]
theorem indexSpectralSequenceNatTrans_comp (ψ : S' ⟶ S'') :
    (φ ≫ ψ).indexSpectralSequenceNatTrans hM h𝒜 =
      φ.indexSpectralSequenceNatTrans hM h𝒜 ≫ ψ.indexSpectralSequenceNatTrans hM h𝒜 := by
  ext i : 2
  rw [NatTrans.comp_app, indexSpectralSequenceNatTrans_app, indexSpectralSequenceNatTrans_app,
    indexSpectralSequenceNatTrans_app]
  simp only [ContinuationSystem.comp_σ]
  rw [indexSpectralSequenceMap_comp_of_nonpos hM h𝒜, SpectralSequence.reindexMap_comp]
  -- The composite is taken between values of `indexSpectralSequenceFunctor`, which agree with the
  -- reindexed index spectral sequences only by unfolding that functor.
  rfl

/-- On the terms of the pages, identified with those of the index spectral sequences by
`indexSpectralSequenceFunctorObjPageXIso`, the component of `indexSpectralSequenceNatTrans` at `i`
is the morphism of index spectral sequences of `σ i`. -/
@[reassoc]
theorem indexSpectralSequenceNatTrans_app_hom_f (i : ι) (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    (((φ.indexSpectralSequenceNatTrans hM h𝒜).app i).hom r).f pq ≫
        (S'.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        (((φ.σ i).indexSpectralSequenceMap hM fun _ _ ↦
          (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜).hom r).f pq := by
  rw [indexSpectralSequenceNatTrans_app]
  exact S.reindexMap_indexSpectralSequenceMap_hom_f_comp_objPageXIso_hom hM h𝒜 S' (φ.σ i) _ r hr pq

/-- **The map induced on the filtrations of the abutments** by a morphism of continuation systems:
at `i`, the map `F_q H^n ⟶ F_q H^n` that the continuation cocycle `σ i` induces on the pieces of
the filtrations of the cohomology of the twisted complexes. -/
noncomputable def indexAbutmentFiltrationNatTrans (q n : ℤ) :
    S.indexAbutmentFiltrationFunctor hM h𝒜 q n ⟶ S'.indexAbutmentFiltrationFunctor hM h𝒜 q n where
  app i := opcyclesMapOfHom (CochainComplex.spectralObjectMap
    ((φ.σ i).indexFiltrationMap hM fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜))
    (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n
  naturality i j g := by
    obtain ⟨η⟩ := φ.nonempty_comm (leOfHom g)
    have hη := η.opcyclesMapOfHom_indexFiltrationMap_eq hM
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜)
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) q n
    rw [indexFiltrationMap_comp_of_nonpos hM h𝒜, indexFiltrationMap_comp_of_nonpos hM h𝒜,
      CochainComplex.spectralObjectMap_comp, CochainComplex.spectralObjectMap_comp,
      opcyclesMapOfHom_comp, opcyclesMapOfHom_comp] at hη
    rw [indexAbutmentFiltrationFunctor_map, indexAbutmentFiltrationFunctor_map]
    exact hη

/-- The component of `indexAbutmentFiltrationNatTrans` at `i` is the map induced by `σ i` on the
pieces `F_q H^n`. -/
@[simp]
theorem indexAbutmentFiltrationNatTrans_app (q n : ℤ) (i : ι) :
    (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n).app i =
      opcyclesMapOfHom (CochainComplex.spectralObjectMap
        ((φ.σ i).indexFiltrationMap hM fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜))
        (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n :=
  (rfl)

/-- The identity morphism induces the identity of the filtrations of the abutments. -/
@[simp]
theorem indexAbutmentFiltrationNatTrans_id (q n : ℤ) :
    indexAbutmentFiltrationNatTrans (𝟙 S) hM h𝒜 q n = 𝟙 _ := by
  ext i : 2
  rw [indexAbutmentFiltrationNatTrans_app, NatTrans.id_app]
  simp only [ContinuationSystem.id_σ, ContinuationCocycle.indexFiltrationMap_refl,
    CochainComplex.spectralObjectMap_id, opcyclesMapOfHom_id]
  -- The identities agree by unfolding `indexAbutmentFiltrationFunctor`
  -- (`indexAbutmentFiltrationFunctor_obj`).
  rfl

/-- A composite of morphisms induces the composite of the maps of the filtrations of the
abutments. -/
@[simp, reassoc]
theorem indexAbutmentFiltrationNatTrans_comp (ψ : S' ⟶ S'') (q n : ℤ) :
    (φ ≫ ψ).indexAbutmentFiltrationNatTrans hM h𝒜 q n =
      φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n ≫
        ψ.indexAbutmentFiltrationNatTrans hM h𝒜 q n := by
  ext i : 2
  rw [NatTrans.comp_app, indexAbutmentFiltrationNatTrans_app, indexAbutmentFiltrationNatTrans_app,
    indexAbutmentFiltrationNatTrans_app]
  simp only [ContinuationSystem.comp_σ]
  rw [indexFiltrationMap_comp_of_nonpos hM h𝒜, CochainComplex.spectralObjectMap_comp,
    opcyclesMapOfHom_comp]
  -- As above, the composites agree by unfolding `indexAbutmentFiltrationFunctor`.
  rfl

/-- **The map induced on the graded pieces of the abutments** by a morphism of continuation
systems: at `i`, the map `F_{q+1} H^n / F_q H^n ⟶ F_{q+1} H^n / F_q H^n` that the continuation
cocycle `σ i` induces on the graded pieces of the filtrations of the cohomology. -/
noncomputable def indexAbutmentGradedNatTrans (q n : ℤ) :
    S.indexAbutmentGradedFunctor hM h𝒜 q n ⟶ S'.indexAbutmentGradedFunctor hM h𝒜 q n where
  app i := abutmentGradedMap (CochainComplex.spectralObjectMap
    ((φ.σ i).indexFiltrationMap hM fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜)) q n
  naturality i j g := by
    obtain ⟨η⟩ := φ.nonempty_comm (leOfHom g)
    have hη := η.abutmentGradedMap_indexFiltrationMap_eq hM
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜)
      (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) q n
    rw [indexFiltrationMap_comp_of_nonpos hM h𝒜, indexFiltrationMap_comp_of_nonpos hM h𝒜,
      CochainComplex.spectralObjectMap_comp, CochainComplex.spectralObjectMap_comp,
      abutmentGradedMap_comp, abutmentGradedMap_comp] at hη
    rw [indexAbutmentGradedFunctor_map, indexAbutmentGradedFunctor_map]
    exact hη

/-- The component of `indexAbutmentGradedNatTrans` at `i` is the map induced by `σ i` on the graded
pieces `F_{q+1} H^n / F_q H^n`. -/
@[simp]
theorem indexAbutmentGradedNatTrans_app (q n : ℤ) (i : ι) :
    (φ.indexAbutmentGradedNatTrans hM h𝒜 q n).app i =
      abutmentGradedMap (CochainComplex.spectralObjectMap
        ((φ.σ i).indexFiltrationMap hM fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜)) q n :=
  (rfl)

/-- The identity morphism induces the identity of the graded pieces of the abutments. -/
@[simp]
theorem indexAbutmentGradedNatTrans_id (q n : ℤ) :
    indexAbutmentGradedNatTrans (𝟙 S) hM h𝒜 q n = 𝟙 _ := by
  ext i : 2
  rw [indexAbutmentGradedNatTrans_app, NatTrans.id_app]
  simp only [ContinuationSystem.id_σ, ContinuationCocycle.indexFiltrationMap_refl,
    CochainComplex.spectralObjectMap_id, abutmentGradedMap_id]
  -- The identities agree by unfolding `indexAbutmentGradedFunctor`
  -- (`indexAbutmentGradedFunctor_obj`).
  rfl

/-- A composite of morphisms induces the composite of the maps of the graded pieces of the
abutments. -/
@[simp, reassoc]
theorem indexAbutmentGradedNatTrans_comp (ψ : S' ⟶ S'') (q n : ℤ) :
    (φ ≫ ψ).indexAbutmentGradedNatTrans hM h𝒜 q n =
      φ.indexAbutmentGradedNatTrans hM h𝒜 q n ≫ ψ.indexAbutmentGradedNatTrans hM h𝒜 q n := by
  ext i : 2
  rw [NatTrans.comp_app, indexAbutmentGradedNatTrans_app, indexAbutmentGradedNatTrans_app,
    indexAbutmentGradedNatTrans_app]
  simp only [ContinuationSystem.comp_σ]
  rw [indexFiltrationMap_comp_of_nonpos hM h𝒜, CochainComplex.spectralObjectMap_comp,
    abutmentGradedMap_comp]
  -- As above, the composites agree by unfolding `indexAbutmentGradedFunctor`.
  rfl

/-- The maps induced on the filtrations of the abutments commute with the inclusions
`F_q H^n ⟶ F_{q+1} H^n`. -/
@[reassoc (attr := simp)]
theorem indexAbutmentFiltrationMap_comp_indexAbutmentFiltrationNatTrans (q n : ℤ) :
    S.indexAbutmentFiltrationMap hM h𝒜 q n ≫ φ.indexAbutmentFiltrationNatTrans hM h𝒜 (q + 1) n =
      φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n ≫ S'.indexAbutmentFiltrationMap hM h𝒜 q n :=
  NatTrans.ext (funext fun _ ↦ abutmentFiltrationMap_naturality _ q n)

/-- The maps induced on the filtrations and on the graded pieces of the abutments commute with the
projections onto the graded pieces. -/
@[reassoc (attr := simp)]
theorem indexAbutmentGradedπ_comp_indexAbutmentGradedNatTrans (q n : ℤ) :
    S.indexAbutmentGradedπ hM h𝒜 q n ≫ φ.indexAbutmentGradedNatTrans hM h𝒜 q n =
      φ.indexAbutmentFiltrationNatTrans hM h𝒜 (q + 1) n ≫ S'.indexAbutmentGradedπ hM h𝒜 q n :=
  NatTrans.ext (funext fun i ↦ by
    simp only [NatTrans.comp_app, indexAbutmentGradedπ_app, indexAbutmentGradedNatTrans_app,
      indexAbutmentFiltrationNatTrans_app]
    exact π_abutmentGradedMap _ q n)

/-- The maps induced on the filtrations of the abutments are the restrictions of the maps induced
on cohomology: they commute with the embeddings `F_q H^n ⟶ H^n`. -/
@[reassoc (attr := simp)]
theorem indexAbutmentFiltrationNatTrans_comp_indexAbutmentFiltrationι (q n : ℤ) :
    φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n ≫ S'.indexAbutmentFiltrationι hM h𝒜 q n =
      S.indexAbutmentFiltrationι hM h𝒜 q n ≫ homologyMap φ hM n :=
  NatTrans.ext (funext fun i ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, indexAbutmentFiltrationι_app,
      indexAbutmentFiltrationι_app, homologyMap_app]
    exact (φ.σ i).opcyclesMapOfHom_indexFiltrationMap_comp_abutmentFiltrationι hM
      (fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜) q n)

/-- On the second page, identified with the homology of the classical complexes by
`indexSpectralSequenceFunctorObjSecondPageXIso`, the component of `indexSpectralSequenceNatTrans`
at `i` is the map induced by the classical continuation map of `σ i`. -/
@[reassoc]
theorem indexSpectralSequenceNatTrans_app_hom_three_f_comp_secondPageXIso_hom (i : ι) (a b : ℤ) :
    (((φ.indexSpectralSequenceNatTrans hM h𝒜).app i).hom 3).f (a, b) ≫
        (S'.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom =
      (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom ≫
        HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
          (fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜) (a + 2 * b + 1)) (b + 1) := by
  rw [indexSpectralSequenceFunctorObjSecondPageXIso_hom,
    indexSpectralSequenceFunctorObjSecondPageXIso_hom, Category.assoc,
    indexSpectralSequenceNatTrans_app_hom_f_assoc,
    ContinuationCocycle.indexSpectralSequenceMap_hom_three_f_comp_secondPageXIso_hom]

/-- **The map induced on the classical homology** by a morphism of continuation systems: at `i`,
the map induced on the homology in degree `q` of the classical complexes in coefficient degree `k`
by the classical continuation map of `σ i`. It is natural because it is, on the second pages,
`indexSpectralSequenceNatTrans`. -/
noncomputable def indexClassicalHomologyNatTrans (k q : ℤ) :
    S.indexClassicalHomologyFunctor hM h𝒜 k q ⟶ S'.indexClassicalHomologyFunctor hM h𝒜 k q where
  app i := HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
    (fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q
  naturality i j g := by
    -- Every pair `(k, q)` is `(a + 2 * b + 1, b + 1)` for a term `(a, b)` of the second page.
    obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℤ, k = a + 2 * b + 1 ∧ q = b + 1 :=
      ⟨k - 2 * q + 1, q - 1, by ring, by ring⟩
    -- Through the identifications of the second pages, both composites are the composites of
    -- morphisms of spectral sequences around the naturality square of
    -- `indexSpectralSequenceNatTrans`. The closing `rfl`s unfold the maps of
    -- `indexClassicalHomologyFunctor` (`indexClassicalHomologyFunctor_map`), which rewriting cannot
    -- reach in a composite whose objects are values of that functor.
    refine (cancel_epi (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom).1 ?_
    calc _ = (((S.indexSpectralSequenceFunctor hM h𝒜).map g ≫
            (φ.indexSpectralSequenceNatTrans hM h𝒜).app j).hom 3).f (a, b) ≫
            (S'.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 j a b).hom := by
          rw [SpectralSequence.comp_hom, HomologicalComplex.comp_f, Category.assoc,
            φ.indexSpectralSequenceNatTrans_app_hom_three_f_comp_secondPageXIso_hom,
            S.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom_assoc]
          rfl
      _ = (((φ.indexSpectralSequenceNatTrans hM h𝒜).app i ≫
            (S'.indexSpectralSequenceFunctor hM h𝒜).map g).hom 3).f (a, b) ≫
            (S'.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 j a b).hom := by
          rw [(φ.indexSpectralSequenceNatTrans hM h𝒜).naturality g]
      _ = _ := by
          rw [SpectralSequence.comp_hom, HomologicalComplex.comp_f, Category.assoc,
            S'.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom,
            φ.indexSpectralSequenceNatTrans_app_hom_three_f_comp_secondPageXIso_hom_assoc]
          rfl

/-- The component of `indexClassicalHomologyNatTrans` at `i` is induced by the classical
continuation map of `σ i`. -/
@[simp]
theorem indexClassicalHomologyNatTrans_app (k q : ℤ) (i : ι) :
    (φ.indexClassicalHomologyNatTrans hM h𝒜 k q).app i =
      HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
        (fun _ _ ↦ (φ.σ i).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q :=
  (rfl)

/-- Under the identifications `indexSpectralSequenceFunctorSecondPageXNatIso` of the second pages
with the classical homology, `indexSpectralSequenceNatTrans` is `indexClassicalHomologyNatTrans`.
-/
@[reassoc]
theorem whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom (a b : ℤ) :
    Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
        (SpectralSequence.pageFunctor _ _ 3 3 le_rfl ⋙ HomologicalComplex.eval _ _ (a, b)) ≫
        (S'.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).hom =
      (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).hom ≫
        φ.indexClassicalHomologyNatTrans hM h𝒜 (a + 2 * b + 1) (b + 1) :=
  NatTrans.ext (funext fun i ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
      indexSpectralSequenceFunctorSecondPageXNatIso_hom_app,
      indexSpectralSequenceFunctorSecondPageXNatIso_hom_app]
    exact φ.indexSpectralSequenceNatTrans_app_hom_three_f_comp_secondPageXIso_hom hM h𝒜 i a b)

/-- The identity morphism induces the identity of classical homologies. -/
@[simp]
theorem indexClassicalHomologyNatTrans_id (k q : ℤ) :
    indexClassicalHomologyNatTrans (𝟙 S) hM h𝒜 k q = 𝟙 _ := by
  -- Every pair `(k, q)` is `(a + 2 * b + 1, b + 1)` for a term `(a, b)` of the second page.
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℤ, k = a + 2 * b + 1 ∧ q = b + 1 :=
    ⟨k - 2 * q + 1, q - 1, by ring, by ring⟩
  rw [← cancel_epi (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).hom,
    ← whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom,
    indexSpectralSequenceNatTrans_id, Functor.whiskerRight_id', Category.id_comp,
    Category.comp_id]

/-- A composite of morphisms induces the composite of the maps of classical homologies. -/
@[simp, reassoc]
theorem indexClassicalHomologyNatTrans_comp (ψ : S' ⟶ S'') (k q : ℤ) :
    (φ ≫ ψ).indexClassicalHomologyNatTrans hM h𝒜 k q =
      φ.indexClassicalHomologyNatTrans hM h𝒜 k q ≫ ψ.indexClassicalHomologyNatTrans hM h𝒜 k q := by
  -- Every pair `(k, q)` is `(a + 2 * b + 1, b + 1)` for a term `(a, b)` of the second page.
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℤ, k = a + 2 * b + 1 ∧ q = b + 1 :=
    ⟨k - 2 * q + 1, q - 1, by ring, by ring⟩
  rw [← cancel_epi (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).hom,
    ← whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom,
    indexSpectralSequenceNatTrans_comp, Functor.whiskerRight_comp, Category.assoc,
    whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom,
    whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom_assoc]

/-! ### The comparison theorem -/

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

-- Mathlib's instance `ModuleCat.HasColimit.instHasColimit` is otherwise tried first on the functors
-- into `ModuleCat` here, and its universe constraints get stuck instead of failing.
attribute [local instance high] HasColimitsOfShape.has_colimit

/-- The direct limit of the terms at `pq` of page `r` of the index spectral sequences of `S` is that
term of the colimit spectral sequence, compatibly with the maps induced by `φ`: the direct limit of
`indexSpectralSequenceNatTrans` on these terms is an isomorphism exactly when the morphism of
colimit spectral sequences is one at `pq` on page `r`. -/
theorem isIso_colimMap_whiskerRight_indexSpectralSequenceNatTrans_iff (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) :
    IsIso (colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
        (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))) ↔
      IsIso (((colimMap (φ.indexSpectralSequenceNatTrans hM h𝒜)).hom r hr).f pq) := by
  let G := SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R)
    (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 3 r hr ⋙
      HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq
  let e := (colimit.isColimit (S.indexSpectralSequenceFunctor hM h𝒜 ⋙ G)).coconePointUniqueUpToIso
    (S.isColimitPageXMapCocone hM h𝒜 r hr pq)
  let e' := (colimit.isColimit (S'.indexSpectralSequenceFunctor hM h𝒜 ⋙ G)).coconePointUniqueUpToIso
    (S'.isColimitPageXMapCocone hM h𝒜 r hr pq)
  have hsq : colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜) G) ≫ e'.hom =
      e.hom ≫ G.map (colimMap (φ.indexSpectralSequenceNatTrans hM h𝒜)) := by
    refine colimit.hom_ext fun i ↦ ?_
    rw [ι_colimMap_assoc, colimit.comp_coconePointUniqueUpToIso_hom,
      colimit.comp_coconePointUniqueUpToIso_hom_assoc, Functor.whiskerRight_app,
      Functor.mapCocone_ι_app, Functor.mapCocone_ι_app, colimit.cocone_ι, colimit.cocone_ι,
      ← G.map_comp, ← G.map_comp, ι_colimMap]
  rw [← isIso_comp_right_iff _ e'.hom, hsq, isIso_comp_left_iff]
  simp only [G, Functor.comp_map, SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]

/-- **The comparison of colimit spectral sequences.** If the direct limit of
`indexSpectralSequenceNatTrans` is an isomorphism on every term of the second page `E₂` (page `3`
in Mathlib's numbering), then it is an isomorphism on every term of every later page. -/
theorem isIso_colimMap_whiskerRight_indexSpectralSequenceNatTrans_of_le
    (h₃ : ∀ pq, IsIso (colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))))
    (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    IsIso (colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))) := by
  rw [isIso_colimMap_whiskerRight_indexSpectralSequenceNatTrans_iff]
  exact (colimMap (φ.indexSpectralSequenceNatTrans hM h𝒜)).isIso_hom_f_of_le 3 le_rfl
    (fun pq ↦ (φ.isIso_colimMap_whiskerRight_indexSpectralSequenceNatTrans_iff hM h𝒜 3 le_rfl
      pq).1 (h₃ pq)) r hr pq

variable {k₀ : ℤ} (hH : ∀ k, k₀ < k → hM.cohomologyGrading k = ⊥) {a : ℤ}
  (ha : ∀ i x, a < S.ind i x) (ha' : ∀ i x, a < S'.ind i x)

include hH ha ha' in
/-- If the direct limit of `indexSpectralSequenceNatTrans` is an isomorphism on `E₂`, then the map
induced by `φ` on the direct limits of the graded pieces `F_{q+1} H^n / F_q H^n` of the abutments is
an isomorphism, for coefficients with cohomology in degrees `≤ k₀` and generators of index greater
than a common bound `a`: these are, by strong convergence, the terms of late pages. -/
theorem isIso_colimMap_indexAbutmentGradedNatTrans
    (h₃ : ∀ pq, IsIso (colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))))
    (q n : ℤ) : IsIso (colimMap (φ.indexAbutmentGradedNatTrans hM h𝒜 q n)) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + q := ⟨n - q, by ring⟩
  -- A page `r` late enough for strong convergence at `(p, q)`: below the stage `F_{q-r+2}` there
  -- are no generators, and the graded pieces `F_{j+1} / F_j` with `q + r - 1 ≤ j` only see the
  -- cohomology of the coefficients in degrees `> k₀`.
  obtain ⟨r, hr, hra, hrb⟩ : ∃ r, 3 ≤ r ∧ q - r + 2 ≤ a ∧ k₀ + 2 ≤ p + 2 * q + r :=
    ⟨3 + |q - a| + |p + 2 * q - k₀|, by
      have := le_abs_self (q - a); have := neg_abs_le (p + 2 * q - k₀)
      have := abs_nonneg (q - a); have := abs_nonneg (p + 2 * q - k₀); lia⟩
  let N := S.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero hM h𝒜 r hr (p, q)
    (fun i ↦ (S.m i).isZero_homology_twistedIndexSubobject_of_lt_ind hM (ha i) hra _)
    fun i _ _ ↦ (S.m i).isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot
      hM (hH _ (by lia))
  let N' := S'.indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero hM h𝒜 r hr (p, q)
    (fun i ↦ (S'.m i).isZero_homology_twistedIndexSubobject_of_lt_ind hM (ha' i) hra _)
    fun i _ _ ↦ (S'.m i).isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot
      hM (hH _ (by lia))
  have hsq : Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 _ hr ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ (p, q)) ≫ N'.hom =
      N.hom ≫ φ.indexAbutmentGradedNatTrans hM h𝒜 q (p + q) := by
    refine NatTrans.ext (funext fun i ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
      indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero_hom_app,
      indexSpectralSequenceFunctorPageXNatIsoAbutmentGradedOfIsZero_hom_app,
      indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_hom,
      indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero_hom]
    simp only [indexAbutmentGradedNatTrans_app, Functor.comp_map,
      SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]
    refine (φ.indexSpectralSequenceNatTrans_app_hom_f_assoc hM h𝒜 i _ hr (p, q) _).trans ?_
    exact (congrArg _ ((φ.σ i).indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom hM _
      r (by lia) (p, q) _ _ _ _)).trans (Category.assoc _ _ _).symm
  have e : φ.indexAbutmentGradedNatTrans hM h𝒜 q (p + q) = N.inv ≫
      Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
        (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 _ hr ⋙
          HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ (p, q)) ≫ N'.hom := by
    rw [hsq, Iso.inv_hom_id_assoc]
  have := φ.isIso_colimMap_whiskerRight_indexSpectralSequenceNatTrans_of_le hM h𝒜 h₃ _ hr (p, q)
  rw [e, ← colim_map, Functor.map_comp, Functor.map_comp, colim_map (Functor.whiskerRight _ _)]
  infer_instance

include hH ha ha' in
/-- If the direct limit of `indexSpectralSequenceNatTrans` is an isomorphism on `E₂`, then the map
induced by `φ` on the direct limits of the pieces `F_q H^n` of the abutments is an isomorphism, by
induction on `q` from the common bound `a`, below which both direct limits vanish. -/
theorem isIso_colimMap_indexAbutmentFiltrationNatTrans
    (h₃ : ∀ pq, IsIso (colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))))
    (q n : ℤ) : IsIso (colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n)) := by
  have hzero (q : ℤ) (hq : q ≤ a) :
      IsIso (colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n)) :=
    isIso_of_source_target_iso_zero _
      (S.isZero_colimit_indexAbutmentFiltrationFunctor hM h𝒜 ha hq n).isoZero
      (S'.isZero_colimit_indexAbutmentFiltrationFunctor hM h𝒜 ha' hq n).isoZero
  rcases le_total q a with hq | hq
  · exact hzero q hq
  induction q, hq using Int.leInduction with
  | base => exact hzero a le_rfl
  | succ q _ ih =>
    -- The five lemma for the direct limits of `F_q H^n ⟶ F_{q+1} H^n ⟶ F_{q+1} H^n / F_q H^n`.
    let ψ : S.indexAbutmentGradedShortComplex hM h𝒜 q n ⟶
        S'.indexAbutmentGradedShortComplex hM h𝒜 q n :=
      { τ₁ := φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n
        τ₂ := φ.indexAbutmentFiltrationNatTrans hM h𝒜 (q + 1) n
        τ₃ := φ.indexAbutmentGradedNatTrans hM h𝒜 q n
        comm₁₂ := (φ.indexAbutmentFiltrationMap_comp_indexAbutmentFiltrationNatTrans hM h𝒜 q n).symm
        comm₂₃ := (φ.indexAbutmentGradedπ_comp_indexAbutmentGradedNatTrans hM h𝒜 q n).symm }
    have h₁ : IsIso (colim.map ψ.τ₁) := by
      rw [colim_map]
      exact ih
    have h₃' : IsIso (colim.map ψ.τ₃) := by
      rw [colim_map]
      exact φ.isIso_colimMap_indexAbutmentGradedNatTrans hM h𝒜 hH ha ha' h₃ q n
    have := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' (colim.mapShortComplex.map ψ)
      (S.shortExact_map_colim_indexAbutmentGradedShortComplex hM h𝒜 q n)
      (S'.shortExact_map_colim_indexAbutmentGradedShortComplex hM h𝒜 q n) h₁ h₃'
    rw [← colim_map]
    exact this

omit [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)] in
/-- The maps induced by `φ` on the direct limits of the pieces `F_q H^n` are the restrictions of
the map of direct limits of the cohomology. -/
@[reassoc]
theorem colimMap_indexAbutmentFiltrationNatTrans_comp_colimMap_indexAbutmentFiltrationι
    (q n : ℤ) :
    colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n) ≫
        colimMap (S'.indexAbutmentFiltrationι hM h𝒜 q n) =
      colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n) ≫ colimMap (homologyMap φ hM n) := by
  rw [← colim_map, ← colim_map, ← colim_map, ← colim_map, ← Functor.map_comp,
    ← Functor.map_comp, indexAbutmentFiltrationNatTrans_comp_indexAbutmentFiltrationι]

include hH ha ha' in
/-- **The comparison theorem for direct limits of continuation systems.** Let `φ : S ⟶ S'` be a
morphism of continuation systems over a DG algebra concentrated in cohomological degrees `≤ 0`,
with coefficients in a DG right module whose cohomology vanishes in degrees greater than some
`k₀` (in homological grading, homology bounded below), and suppose that the generators of all the
twisted complexes of both systems have index greater than a common bound `a`. If the direct limit
of the morphism of index spectral sequences of `φ` is an isomorphism on every term of `E₂`, then `φ`
induces an isomorphism of the direct limits of the cohomology of the twisted complexes in every
degree. -/
theorem isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage
    (h₃ : ∀ pq, IsIso (colimMap (Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq))))
    (n : ℤ) : IsIso (colimMap (homologyMap φ hM n)) := by
  have hfq (q : ℤ) := φ.isIso_colimMap_indexAbutmentFiltrationNatTrans hM h𝒜 hH ha ha' h₃ q n
  have hsq :=
    φ.colimMap_indexAbutmentFiltrationNatTrans_comp_colimMap_indexAbutmentFiltrationι hM h𝒜
  -- Every class of either direct limit lies in a piece of its exhaustive filtration, on which the
  -- map induced by `φ` is an isomorphism onto a submodule.
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨q, hx⟩ :=
      S.exists_mem_range_colimMap_indexAbutmentFiltrationι hM h𝒜 n (x - y)
    obtain ⟨z, hz⟩ := hx
    have h0 : (colimMap (S'.indexAbutmentFiltrationι hM h𝒜 q n)).hom
        ((colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n)).hom z) = 0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hsq, ModuleCat.hom_comp,
        LinearMap.comp_apply, hz, map_sub, sub_eq_zero]
      exact hxy
    have hinj := (ModuleCat.mono_iff_injective
      (colimMap (S'.indexAbutmentFiltrationι hM h𝒜 q n))).1 inferInstance
    have hinj' := ConcreteCategory.injective_of_mono_of_preservesPullback
      (colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n))
    have h1 : (colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n)).hom z = 0 :=
      hinj (h0.trans (map_zero _).symm)
    have h2 : z = 0 := hinj' (h1.trans (map_zero _).symm)
    rw [← sub_eq_zero, ← hz, h2, map_zero]
  · obtain ⟨q, ⟨z, hz⟩⟩ :=
      S'.exists_mem_range_colimMap_indexAbutmentFiltrationι hM h𝒜 n y
    obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (colimMap (φ.indexAbutmentFiltrationNatTrans hM h𝒜 q n))).2 z
    refine ⟨(colimMap (S.indexAbutmentFiltrationι hM h𝒜 q n)).hom w, ?_⟩
    rw [← hz]
    exact (congrArg (fun f ↦ f.hom w) (hsq q n)).symm

include hH ha ha' in
/-- **The comparison theorem for direct limits, from the classical homology.** For a morphism
`φ : S ⟶ S'` of continuation systems as in
`isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage`, if the maps induced by the classical
continuation maps of `φ` on the direct limits of the classical homology are isomorphisms in every
coefficient degree and every degree, then `φ` induces an isomorphism of the direct limits of the
cohomology of the twisted complexes in every degree. -/
theorem isIso_colimMap_homologyMap_of_isIso_colimMap_indexClassicalHomologyNatTrans
    (hcl : ∀ k q, IsIso (colimMap (φ.indexClassicalHomologyNatTrans hM h𝒜 k q))) (n : ℤ) :
    IsIso (colimMap (homologyMap φ hM n)) := by
  refine φ.isIso_colimMap_homologyMap_of_isIso_colimMap_secondPage hM h𝒜 hH ha ha'
    (fun ⟨a, b⟩ ↦ ?_) n
  have e : Functor.whiskerRight (φ.indexSpectralSequenceNatTrans hM h𝒜)
      (SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
        HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ (a, b)) =
      (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).hom ≫
        φ.indexClassicalHomologyNatTrans hM h𝒜 (a + 2 * b + 1) (b + 1) ≫
          (S'.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).inv := by
    rw [← φ.whiskerRight_indexSpectralSequenceNatTrans_comp_secondPageXNatIso_hom_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have := hcl (a + 2 * b + 1) (b + 1)
  rw [e, ← colim_map, Functor.map_comp, Functor.map_comp,
    colim_map (φ.indexClassicalHomologyNatTrans hM h𝒜 _ _)]
  infer_instance

end Colimit

end ContinuationSystem.Hom

end TauCeti
