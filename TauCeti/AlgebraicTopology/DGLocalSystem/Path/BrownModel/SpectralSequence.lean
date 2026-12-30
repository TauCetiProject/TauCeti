/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Classical
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre
-- The coefficient complex and its filtration stages are graded cochain complexes; the cochain
-- maps of this file are built on that description, which stays hidden from consumers.
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Filtration
-- The fibration comparison cochain map is the coefficient pairing cochain map, a graded cochain map
-- followed by the cubical identification; that description is hidden from consumers.
import all TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap

/-!
# Brown's theorem on spectral sequences

Let `C ⊆ B` be a relative CW complex, `M` a Brown model at `b` (`TauCeti.BrownModel`) whose
generators of index `n` go to chains over the `n`-skeleton of `C`, and `p : E → B` a continuous
map. The fibration comparison of `M` (`TauCeti.BrownModel.fibrationComparison`)

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

preserves degrees (`TauCeti.BrownModel.isHomogeneous_fibrationComparison`), so it is a cochain map
from the twisted complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p` to
the normalized cubical chains of the total space `E'` of the Moore-path replacement of `p`,
reindexed as a cochain complex (`TauCeti.BrownModel.fibrationComparisonCochainMap`). It carries
the index filtration of the twisted complex, by the generators of index at most `q`, into the
filtration of the chains of `E'` by the chains over the preimages of the skeleta of `C` under the
end point map (`TauCeti.BrownModel.factors_chainFiltration_fibrationComparisonCochainMap`). The
spectral sequences of these filtrations are the index spectral sequence of the twisted complex
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequence`) and the Serre spectral sequence on
cubical chains of the end point map `E' → B` (`TauCeti.TopCat.cubicalSerreSpectralSequence`), so
`Ψ` induces a morphism between them (`TauCeti.BrownModel.serreSpectralSequenceMap`).

This morphism is an isomorphism of spectral sequences, on every page from the first one on, as soon
as the comparison is a quasi-isomorphism on every stage: from the coefficients on the generators of
index at most `q` to the chains over the preimage of the `q`-skeleton, for every `q`
(`TauCeti.BrownModel.isIso_serreSpectralSequenceMap`). Indeed a morphism of filtered complexes
which is a quasi-isomorphism on every stage is an isomorphism of spectral sequences from the first
page on (`CochainComplex.isIso_spectralSequenceMap_hom_f_of_quasiIso`). The stage hypothesis is
stated on chains, as in Brown's theorem: every relative cycle at a stage is a relative boundary at
that stage (`TauCeti.BrownModel.IsStageBoundary`).

For Brown's model of a CW complex (`TauCeti.brownModel`) the stage hypothesis is Brown's theorem on
the stages of the skeletal filtrations
(`TauCeti.exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq`), so the
index spectral sequence with coefficients in the chains on the fibre `F'_b` is the Serre spectral
sequence of `E' → B` (`TauCeti.isIso_brownModel_serreSpectralSequenceMap`). This is the comparison
of spectral sequences in the fibration theorem of Barraud, Damian, Humilière and Oancea (BDHO
Theorem 7.2.1), for Brown's model. No fibration hypothesis on `p` is needed, nor that the end
points of `E'` lie in `C`: the two spectral sequences agree whether or not they converge to the
homology of `E'`.

On the second page, the index spectral sequence is the homology of the classical complex of the
cocycle on the cohomology of `C_*(F'_b)`
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`), whose entries
are the truncations of the entries of Brown's cocycle in the group ring of `π₁(B, b)`, acting
through the representation of the fundamental group on the homology of the fibre. So the second
page of the Serre spectral sequence of `E' → B` is the homology of that classical complex
(`TauCeti.brownModelSerreSecondPageXIso`). Identifying this complex with the cellular chains of
`C` with coefficients in the local system of fibre homology needs the comparison of the truncated
entries of Brown's cocycle with the cellular boundary with local coefficients, which is not made
here.

## Main definitions

* `TauCeti.BrownModel.fibrationComparisonCochainMap`: the fibration comparison, as a cochain map
  to the reindexed normalized cubical chain complex of `E'`.
* `TauCeti.BrownModel.serreSpectralSequenceMap`: the induced morphism from the index spectral
  sequence to the Serre spectral sequence on cubical chains of `E' → B`.
* `TauCeti.BrownModel.IsStageBoundary`: every relative cycle of the comparison at a stage is a
  relative boundary at that stage.
* `TauCeti.brownModelSerreSpectralSequenceIso`: for Brown's model of a CW complex, the
  isomorphism of spectral sequences.
* `TauCeti.brownModelSerreSecondPageXIso`: the second page of the Serre spectral sequence on
  cubical chains is the homology of the classical complex of Brown's cocycle.

## Main results

* `TauCeti.BrownModel.isHomogeneous_fibrationComparison`: the fibration comparison preserves
  degrees.
* `TauCeti.BrownModel.factors_chainFiltration_fibrationComparisonCochainMap`: it preserves the
  skeletal filtrations.
* `TauCeti.BrownModel.isIso_serreSpectralSequenceMap`: when the comparison is a
  quasi-isomorphism on every stage, the induced morphism of spectral sequences is an isomorphism.
* `TauCeti.isIso_brownModel_serreSpectralSequenceMap`: for Brown's model of a CW complex, the
  index spectral sequence is isomorphic to the Serre spectral sequence on cubical chains.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

universe u

namespace BrownModel

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {b : B} {H : Type*}
  {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-! ### The fibration comparison as a cochain map -/

/-- The fibration comparison of a Brown model sends a coefficient vector of total degree `n` to a
chain of degree `n`: a coefficient of degree `n + ind x` at the generator `x` is crossed with the
image of `x`, of degree `-ind x`. -/
theorem fibrationComparison_mem_cubicalChainModuleGrading (M : BrownModel B b H R P ind)
    (p : C(E, B)) {n : ℤ} {f : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hf : f ∈ rowFiniteTotalGrading
      (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind n) :
    M.fibrationComparison p f ∈ cubicalChainModuleGrading (MooreReplacement p) H R n := by
  rw [fibrationComparison_def]
  simpa only [add_zero] using coefficientPairing_mem_cubicalChainModuleGrading (j := 0)
    (fun x ↦ by simpa only [add_zero] using M.comparison_mem x) _ hf

/-- **The fibration comparison preserves degrees**, from the total grading of the twisted complex
to the grading of the chains of the total space of the Moore-path replacement. -/
theorem isHomogeneous_fibrationComparison (M : BrownModel B b H R P ind) (p : C(E, B)) :
    LinearMap.IsHomogeneous (M.fibrationComparison p)
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind)
      (cubicalChainModuleGrading (MooreReplacement p) H R) 0 :=
  fibrationComparison_def M p ▸ isHomogeneous_coefficientPairing M.comparison_mem _

/-- **The fibration comparison as a cochain map**, from the twisted complex of a Brown model `M`
with coefficients in the DG local system `C_*(F'_b)` of `p` to the normalized cubical chain
complex of the total space `E'` of the Moore-path replacement of `p`, reindexed as a cochain
complex in nonpositive degrees. -/
def fibrationComparisonCochainMap (M : BrownModel B b H R P ind) (p : C(E, B)) :
    M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).extend
        ComplexShape.embeddingDownNat :=
  coefficientPairingCochainMap M.cocycle M.comparison_mem M.linearCombination_comparison_m
    (Fiber.appendFromMap_op_smul (p := p))

/-- The cochain map `TauCeti.BrownModel.fibrationComparisonCochainMap` sends a coefficient vector
of total degree `-n` to its image under the fibration comparison, a chain of dimension `n`. -/
theorem fibrationComparisonCochainMap_f_apply (M : BrownModel B b H R P ind) (p : C(E, B))
    {n : ℕ} {i : ℤ} (h : ComplexShape.embeddingDownNat.f n = i)
    (x : (M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X i) :
    cubicalChainModuleLof (MooreReplacement p) H R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).extendXIso
        ComplexShape.embeddingDownNat h).hom (((M.fibrationComparisonCochainMap p).f i).hom x)) =
      M.fibrationComparison p (M.cocycle.coefficientCochainComplexXEquiv _ i x) := by
  rw [fibrationComparison_def]
  exact coefficientPairingCochainMap_f_apply _ _ _ _ h x

/-! ### The skeletal filtrations -/

section Filtration

variable [T2Space B] {C D : Set B} [RelCWComplex C D] (M : BrownModel B b H R P ind)
  (p : C(E, B))
  (hM : ∀ x, M.comparison x ∈ pathFromChainSkeleton b C H R (ind x))
  (hm : ∀ x y, ind x ≤ ind y → M.cocycle.m x y = 0)

include hM in
/-- The fibration comparison on the generators of index at most `q`, read as chains over the
preimage of the `q`-skeleton, after restricting the coefficients to these generators. -/
private def stageComparison (q : ℤ) :
    (P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) →ₗ[R]
      cubicalChainModule (preimageSkeleton C (endpoint p) q) H R :=
  (LinearEquiv.ofInjective (cubicalChainModuleLinearMap (G := H) (G' := H) R
      (ContinuousMap.subtypeVal (preimageSkeleton C (endpoint p) q)))
      (cubicalChainModuleLinearMap_injective Subtype.val_injective)).symm.toLinearMap ∘ₗ
    (M.fibrationComparison p ∘ₗ (Finsupp.supported _ R {x | ind x ≤ q}).subtype ∘ₗ
      Finsupp.restrictDom _ R {x | ind x ≤ q}).codRestrict _ fun f ↦
      LinearMap.mem_range.2 (mem_cubicalChainModuleSupportedIn_iff.1
        (M.fibrationComparison_mem_cubicalChainModuleSupportedIn p hM (by
          rw [rowFiniteIndexFiltration_eq_supported]
          exact (Finsupp.restrictDom _ R {x | ind x ≤ q} f).property)))

private theorem cubicalChainModuleLinearMap_stageComparison (q : ℤ) {f}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) ind q) :
    cubicalChainModuleLinearMap (G := H) (G' := H) R
        (ContinuousMap.subtypeVal (preimageSkeleton C (endpoint p) q))
        (stageComparison M p hM q f) =
      M.fibrationComparison p f := by
  rw [rowFiniteIndexFiltration_eq_supported] at hf
  rw [stageComparison, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  -- Restricting a vector of the stage `q` to the generators of index at most `q` fixes it.
  exact congrArg _ (congrArg Subtype.val
    (LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := R) _) ⟨f, hf⟩))

private theorem isHomogeneous_stageComparison (q : ℤ) :
    LinearMap.IsHomogeneous (stageComparison M p hM q)
      (rowFiniteIndexGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind q)
      (cubicalChainModuleGrading (preimageSkeleton C (endpoint p) q) H R) 0 :=
  LinearMap.isHomogeneous_def.mpr fun n f hf ↦
    (cubicalChainModuleLinearMap_isHomogeneous _).mem_of_injective
      (cubicalChainModuleLinearMap_injective Subtype.val_injective) (by
        rw [add_zero, add_zero, cubicalChainModuleLinearMap_stageComparison M p hM q
          (rowFiniteIndexGrading_le_rowFiniteIndexFiltration q n hf)]
        exact M.fibrationComparison_mem_cubicalChainModuleGrading p
          (rowFiniteIndexGrading_le_rowFiniteTotalGrading q n hf))

include hm in
private theorem cubicalChainModuleDifferential_stageComparison (q : ℤ) {f}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) ind q) :
    cubicalChainModuleDifferential _ H R (stageComparison M p hM q f) =
      stageComparison M p hM q (M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) f) :=
  cubicalChainModuleLinearMap_injective (G := H)
      (f := ContinuousMap.subtypeVal (preimageSkeleton C (endpoint p) q)) Subtype.val_injective (by
    rw [← cubicalChainModuleDifferential_linearMap,
      cubicalChainModuleLinearMap_stageComparison M p hM q hf,
      cubicalChainModuleLinearMap_stageComparison M p hM q
        (M.cocycle.coefficientDifferential_mem_rowFiniteIndexFiltration _ hm hf),
      M.fibrationComparison_coefficientDifferential])

include hm in
/-- The fibration comparison on the stage `q` of the index filtration, as a cochain map to the
reindexed normalized cubical chain complex of the preimage of the `q`-skeleton. -/
private def stageCochainMap (q : ℤ) :
    M.cocycle.indexCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q ⟶
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of (preimageSkeleton C (endpoint p) q))).extend ComplexShape.embeddingDownNat :=
  gradedCochainComplexHom (stageComparison M p hM q) (isHomogeneous_stageComparison M p hM q)
      (fun n f ↦ cubicalChainModuleDifferential_stageComparison M p hM hm q
        (rowFiniteIndexGrading_le_rowFiniteIndexFiltration q n f.property)) ≫
    (cubicalChainModuleCochainComplexIso _ H R).hom

include hm in
/-- On the stage `q` of the index filtration, the fibration comparison is the stage cochain map
followed by the inclusion of the chains over the preimage of the `q`-skeleton. -/
private theorem stageCochainMap_comp_chainFiltrationι (q : ℤ) :
    stageCochainMap M p hM hm q ≫
        chainFiltrationι (normalizedCubicalChainComplex R) (Y := TopCat.of (MooreReplacement p))
          (preimageSkeleton C (endpoint p)) q =
      M.cocycle.indexCochainComplexι
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q ≫
        M.fibrationComparisonCochainMap p := by
  have key : gradedCochainComplexHom (stageComparison M p hM q)
        (isHomogeneous_stageComparison M p hM q)
        (fun n f ↦ cubicalChainModuleDifferential_stageComparison M p hM hm q
          (rowFiniteIndexGrading_le_rowFiniteIndexFiltration q n f.property)) ≫
        cubicalChainModuleCochainComplexHom (G := H) (G' := H) R
          (ContinuousMap.subtypeVal (preimageSkeleton C (endpoint p) q)) =
      M.cocycle.indexCochainComplexι
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q ≫
        gradedCochainComplexHom (coefficientPairing M.comparison (Fiber.appendFromMap p b))
          (isHomogeneous_coefficientPairing M.comparison_mem _)
          (fun _ u ↦ (coefficientPairing_coefficientDifferential M.cocycle
            M.linearCombination_comparison_m (Fiber.appendFromMap_op_smul (p := p)) u).symm) := by
    refine gradedCochainComplex_hom_ext fun n x ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply]
    rw [cubicalChainModuleLinearMap_stageComparison M p hM q
      (rowFiniteIndexGrading_le_rowFiniteIndexFiltration q n
        (gradedCochainComplexXEquiv n x).property), fibrationComparison_def]
    refine Eq.trans ?_ (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply
      (coefficientPairing M.comparison (Fiber.appendFromMap p b)) _ _ n
        ((M.cocycle.indexCochainComplexι _ hm q).f n x)).symm
    exact congrArg _ (gradedCochainComplexInclusion_apply _ n x).symm
  rw [chainFiltrationι_def, TopPair.ofSubset_map]
  -- The two sides agree only after unfolding the graded cochain complexes, which `rw` does not
  -- see through; chain naturality of the cubical isomorphism with `key` instead.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom
      _).symm).trans (((reassoc_of% key) _).trans (Category.assoc _ _ _)))

include hM in
/-- **The fibration comparison preserves the skeletal filtrations**: it carries the stage `q` of
the index filtration of the twisted complex into the chains over the preimage of the `q`-skeleton
of `C`. -/
theorem factors_chainFiltration_fibrationComparisonCochainMap (q : ℤ) :
    (chainFiltration (normalizedCubicalChainComplex R) (Y := TopCat.of (MooreReplacement p))
        (preimageSkeleton C (endpoint p)) q).Factors
      ((M.cocycle.indexSubobject
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q).arrow ≫
        M.fibrationComparisonCochainMap p) := by
  rw [RowFiniteTwistingCocycle.indexSubobject_eq_mk, chainFiltration_def]
  exact (Subobject.mk_factors_iff _ _).2 ⟨(Subobject.underlyingIso _).hom ≫
    stageCochainMap M p hM hm q, (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (stageCochainMap_comp_chainFiltrationι M p hM hm q)).trans
        (Subobject.underlyingIso_hom_comp_eq_mk_assoc _ _)⟩

end Filtration

/-! ### The morphism of spectral sequences -/

section SpectralSequence

variable [T2Space B] {C D : Set B} [RelCWComplex C D] (M : BrownModel B b H R P ind)
  (p : C(E, B))
  (hM : ∀ x, M.comparison x ∈ pathFromChainSkeleton b C H R (ind x))
  (hm : ∀ x y, ind x ≤ ind y → M.cocycle.m x y = 0)

/-- The morphism of filtration functors induced by the fibration comparison, from the index
filtration of the twisted complex to the filtration of the chains of `E'` by the preimages of the
skeleta of `C`. -/
abbrev fibrationComparisonFiltrationMap :
    M.cocycle.indexFiltrationFunctor
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm ⟶
      CochainComplex.filtrationFunctor _ (monotone_chainFiltration (normalizedCubicalChainComplex R)
        (Y := TopCat.of (MooreReplacement p)) (monotone_preimageSkeleton (C := C) (endpoint p))) :=
  CochainComplex.filtrationFunctorMap _ _ (M.fibrationComparisonCochainMap p)
    (M.factors_chainFiltration_fibrationComparisonCochainMap p hM hm)

/-- **The morphism from the index spectral sequence to the Serre spectral sequence** induced by
the fibration comparison of a Brown model `M` whose generators of index `n` go to chains over the
`n`-skeleton of `C`: from the index spectral sequence of the twisted complex of `M` with
coefficients in the chains on the fibre `F'_b` of the Moore-path replacement of `p` to the Serre
spectral sequence on cubical chains of its end point map `E' → B`. -/
def serreSpectralSequenceMap :
    M.cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm ⟶
      TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (M.fibrationComparisonFiltrationMap p hM hm))

/-- `TauCeti.BrownModel.serreSpectralSequenceMap` is the morphism of spectral sequences of the
morphism of filtration functors induced by the fibration comparison. -/
theorem serreSpectralSequenceMap_def :
    M.serreSpectralSequenceMap p hM hm =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (M.fibrationComparisonFiltrationMap p hM hm)) :=
  (rfl)

/-- On the stage `q`, identified with the stage `F_q` of the index filtration and with the chains
over the preimage of the `q`-skeleton, the morphism of filtration functors is the stage cochain
map. -/
private theorem fibrationComparisonFiltrationMap_app_comp (q : ℤ) :
    (M.fibrationComparisonFiltrationMap p hM hm).app q ≫
        (CochainComplex.filtrationFunctorObjIsoOfEqMk _ _
          (chainFiltrationι (normalizedCubicalChainComplex R) (Y := TopCat.of (MooreReplacement p))
            (preimageSkeleton C (endpoint p)) q) (chainFiltration_def _ _ q)).hom =
      (M.cocycle.indexFiltrationFunctorObjIso _ hm q).hom ≫ stageCochainMap M p hM hm q := by
  refine (cancel_mono (chainFiltrationι (normalizedCubicalChainComplex R)
    (Y := TopCat.of (MooreReplacement p)) (preimageSkeleton C (endpoint p)) q)).1 ?_
  rw [Category.assoc, CochainComplex.filtrationFunctorObjIsoOfEqMk_hom_comp,
    CochainComplex.filtrationFunctorMap_app_comp]
  exact (M.cocycle.indexFiltrationFunctorObjIso_hom_comp_ι_assoc _ hm q _).symm.trans
    ((congrArg (_ ≫ ·) (stageCochainMap_comp_chainFiltrationι M p hM hm q).symm).trans
      (Category.assoc _ _ _).symm)

variable (C) in
/-- **The stage condition** at `q` for the fibration comparison of a Brown model `M` and a map `p`:
every relative cycle `(u, w)`, with `u` in the stage `q` of the index filtration, `w` a chain over
the preimage of the `q`-skeleton of `C`, `D u = 0` and `Ψ u = ∂ w`, is a relative boundary at that
stage: `(u, w) = (D u', Ψ u' + ∂ w')` for some `u'` and `w'` again at the stage `q`. This is the
comparison being a quasi-isomorphism on the stage `q`, stated on chains as in Brown's theorem. -/
def IsStageBoundary (q : ℤ) : Prop :=
  ∀ u ∈ rowFiniteIndexFiltration (R := R) ind q,
    ∀ w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q),
    M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0 →
    M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w →
    ∃ u' ∈ rowFiniteIndexFiltration (R := R) ind q,
      ∃ w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q),
        M.cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
          M.fibrationComparison p u' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' = w

variable (C) in
/-- The defining property of `IsStageBoundary`, the stage condition at `q`. -/
theorem isStageBoundary_iff {q : ℤ} : M.IsStageBoundary C p q ↔
    ∀ u ∈ rowFiniteIndexFiltration (R := R) ind q,
      ∀ w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q),
      M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0 →
      M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w →
      ∃ u' ∈ rowFiniteIndexFiltration (R := R) ind q,
        ∃ w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q),
          M.cocycle.coefficientDifferential
              (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
            M.fibrationComparison p u' +
              cubicalChainModuleDifferential (MooreReplacement p) H R w' = w :=
  (Iff.rfl)

/-- On every stage of the index filtration, the stage cochain map is a quasi-isomorphism as soon as
every relative cycle of the fibration comparison at that stage is a relative boundary at that
stage: this is the stage statement read on homogeneous elements. -/
private theorem quasiIso_stageCochainMap
    (hstage : ∀ q : ℤ, M.IsStageBoundary C p q)
    (q : ℤ) : QuasiIso (stageCochainMap M p hM hm q) := by
  have hpush := cubicalChainModuleLinearMap_isHomogeneous (G := H) (G' := H) (R := R)
    (ContinuousMap.subtypeVal (preimageSkeleton C (endpoint p) q))
  have hinj := cubicalChainModuleLinearMap_injective (G := H) (H := H) (R := R)
    (f := ContinuousMap.subtypeVal (preimageSkeleton C (endpoint p) q)) Subtype.val_injective
  have hD := M.cocycle.isHomogeneous_coefficientDifferential
    (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
  have hΨ := M.isHomogeneous_fibrationComparison (H := H) p
  rw [stageCochainMap]
  refine (quasiIso_iff_comp_right _ _).2 ((quasiIso_gradedCochainComplexHom_iff _ _ _).2 ?_)
  intro n x y hx hy hdx hxy
  have hxF := rowFiniteIndexGrading_le_rowFiniteIndexFiltration q (n + 1) hx
  -- Push the relative cycle forward to the chains of `E'` and use the stage statement there.
  obtain ⟨u, huF, w', hw', hdu, huw⟩ :=
    (M.isStageBoundary_iff C p).1 (hstage q) _ hxF _
      (mem_cubicalChainModuleSupportedIn_iff.2 ⟨y, rfl⟩) hdx (by
        rw [← cubicalChainModuleLinearMap_stageComparison M p hM q hxF, hxy,
          cubicalChainModuleDifferential_linearMap])
  obtain ⟨v, rfl⟩ := mem_cubicalChainModuleSupportedIn_iff.1 hw'
  -- The homogeneous components of `u` and `v` in the right degrees still work.
  have hun := decompose_mem_rowFiniteIndexFiltration
    (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) _ huF n
  refine ⟨_, Submodule.mem_inf.2 ⟨hun, SetLike.coe_mem _⟩,
    DirectSum.decompose (cubicalChainModuleGrading (preimageSkeleton C (endpoint p) q) H R) v
      (n - 1), SetLike.coe_mem _, ?_, ?_⟩
  · rw [hD.map_decompose, hdu, DirectSum.decompose_of_mem_same _
      (rowFiniteIndexGrading_le_rowFiniteTotalGrading q (n + 1) hx)]
  · refine hinj ?_
    have hdec := congrArg (fun z ↦ (DirectSum.decompose
      (cubicalChainModuleGrading (MooreReplacement p) H R) z n :
        cubicalChainModule (MooreReplacement p) H R)) huw
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ (by simpa using hpush.map_mem hy)] at hdec
    rw [map_add, cubicalChainModuleLinearMap_stageComparison M p hM q hun,
      ← cubicalChainModuleDifferential_linearMap, hpush.map_decompose, hΨ.map_decompose,
      add_zero, add_zero, ← hdec, decompose_cubicalChainModuleDifferential]

/-- **The index spectral sequence is the Serre spectral sequence when the fibration comparison is a
quasi-isomorphism on every stage.** Let `M` be a Brown model at `b` whose generators of index `n`
go to chains over the `n`-skeleton of `C`, and `p : E → B` a map. Suppose that, for every `q`,
every relative cycle `(u, w)` of the fibration comparison, with `u` in the stage `q` of the index
filtration and `w` a chain over the preimage of the `q`-skeleton, is a relative boundary at that
stage. Then the morphism from the index spectral sequence with coefficients in the chains on the
fibre `F'_b` to the Serre spectral sequence on cubical chains of `E' → B` is an isomorphism, on
every page from the first one on. -/
theorem isIso_serreSpectralSequenceMap
    (hstage : ∀ q : ℤ, M.IsStageBoundary C p q) :
    IsIso (M.serreSpectralSequenceMap p hM hm) :=
  SpectralSequence.Hom.isIso_of_isIso_hom_f _ fun pq ↦
    CochainComplex.isIso_spectralSequenceMap_hom_f_of_quasiIso _ (fun q ↦
      (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk _ _
        (fibrationComparisonFiltrationMap_app_comp M p hM hm q).symm)).2
        (quasiIso_stageCochainMap M p hM hm hstage q)) 2 le_rfl pq

end SpectralSequence

end BrownModel

/-! ### Brown's model of a CW complex -/

section Brown

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type u} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  (p : C(E, B))

/-- **Brown's theorem on spectral sequences.** Let `C ⊆ B` be a CW complex containing the path
component of `b` and `p : E → B` a continuous map. For Brown's model of `C`, the fibration
comparison induces an isomorphism from the index spectral sequence of the twisted complex with
coefficients in the chains on the fibre `F'_b` of the Moore-path replacement of `p` to the Serre
spectral sequence on cubical chains of the end point map `E' → B`, on every page from the first
one on. -/
theorem isIso_brownModel_serreSpectralSequenceMap :
    IsIso ((brownModel H R τ hC).serreSpectralSequenceMap p
      (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
      (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h)) :=
  BrownModel.isIso_serreSpectralSequenceMap _ p _ _ fun q _ hu _ hw hdu huw ↦
    exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq τ hC p q hu hw
      hdu huw

/-- **The index spectral sequence of Brown's model is the Serre spectral sequence**: for Brown's
model of a CW complex `C ⊆ B` containing the path component of `b` and a map `p : E → B`, the
isomorphism of spectral sequences induced by the fibration comparison, from the index spectral
sequence of the twisted complex with coefficients in the chains on the fibre `F'_b` of the
Moore-path replacement of `p` to the Serre spectral sequence on cubical chains of `E' → B`. -/
def brownModelSerreSpectralSequenceIso :
    (brownModel H R τ hC).cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) ≅
      TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R :=
  haveI := isIso_brownModel_serreSpectralSequenceMap (H := H) (R := R) τ hC p
  asIso ((brownModel H R τ hC).serreSpectralSequenceMap p
    (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
    (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h))

/-- The isomorphism `TauCeti.brownModelSerreSpectralSequenceIso` is the morphism of spectral
sequences induced by the fibration comparison. -/
@[simp]
theorem brownModelSerreSpectralSequenceIso_hom :
    (brownModelSerreSpectralSequenceIso (H := H) (R := R) τ hC p).hom =
      (brownModel H R τ hC).serreSpectralSequenceMap p
        (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) :=
  (rfl)

/-- **The second page of the Serre spectral sequence through Brown's model.** For Brown's model of
a CW complex `C ⊆ B` containing the path component of `b` and a map `p : E → B`, the object at
`(i, j)` of the page `3` of the Serre spectral sequence on cubical chains of `E' → B` (the
classical `E₂` page, in Mathlib's numbering of pages) is the homology in degree `j + 1` of the
classical complex of Brown's cocycle on the cohomology `H^{i + 2j + 1}` of the chains on the fibre
`F'_b`: in degree `q`, the finitely supported families indexed by the `q`-cells with values in
that cohomology, with the differential given by the truncations of the entries of Brown's cocycle
in the group ring of `π₁(B, b)`, acting through the representation of the fundamental group
(`TauCeti.RowFiniteTwistingCocycle.coe_indexCohomologyD_single_apply_eq_smul_linearCombination`). -/
noncomputable def brownModelSerreSecondPageXIso (i j : ℤ) :
    ((TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R).page 3).X (i, j) ≅
      (RowFiniteTwistingCocycle.indexCohomologyComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h)
        (i + 2 * j + 1)).homology (j + 1) :=
  ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ (i, j)).mapIso
      (brownModelSerreSpectralSequenceIso (H := H) (R := R) τ hC p).symm ≪≫
    RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ i j

/-- The second-page isomorphism through Brown's model is the image on the object at `(i, j)` of
page `3` of the inverse of `brownModelSerreSpectralSequenceIso`, followed by the second-page
isomorphism `RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology` of the index
spectral sequence. -/
theorem brownModelSerreSecondPageXIso_eq (i j : ℤ) :
    brownModelSerreSecondPageXIso (H := H) (R := R) τ hC p i j =
      ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ (i, j)).mapIso
          (brownModelSerreSpectralSequenceIso (H := H) (R := R) τ hC p).symm ≪≫
        RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ i j :=
  (rfl)

end Brown

end TauCeti
