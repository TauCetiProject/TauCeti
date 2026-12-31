/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.Analysis.Convex.StdSimplex.EuclideanLipschitz
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Native Lipschitz singular chains

The Lipschitz simplices of an extended metric space form a subcomplex of its
singular simplicial set. The chain complex is the native simplicial chain complex
with integer coefficients. Lipschitz constants refer to Euclidean barycentric
coordinates.

See Riedweg and Schäppi, *Singular (Lipschitz) homology and homology of integral
currents*, §2.2, and Leuzinger and Young, *Filling functions of arithmetic
groups*, §2.4.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial NNReal ENNReal

universe u

namespace TauCeti.TopCat

open _root_.TopCat TauCeti.Convexity.StdSimplex

/-- The Lipschitz singular simplices form a simplicial subcomplex of the singular set. -/
def lipschitzSingularSubcomplex (Y : Type u) [PseudoEMetricSpace Y] :
    (toSSet.obj (of Y)).Subcomplex where
  obj n := {σ | TauCeti.Convexity.StdSimplex.LipschitzWeights ((of Y).toSSetObjEquiv n σ)}
  map f σ hσ := by
    have h := TauCeti.Convexity.StdSimplex.LipschitzWeights.comp_map hσ f.unop
    -- Membership in the subcomplex being defined is the weight bound of the underlying
    -- simplex. Expose that predicate so the naturality formula can rewrite its simplex.
    change TauCeti.Convexity.StdSimplex.LipschitzWeights
      ((of Y).toSSetObjEquiv _ ((toSSet.obj (of Y)).map f σ))
    have he : ⇑((of Y).toSSetObjEquiv _ ((toSSet.obj (of Y)).map f σ)) =
        fun x ↦ ((of Y).toSSetObjEquiv _ σ) (x.map f.unop) :=
      funext (toSSetObjEquiv_naturality_apply f.unop σ)
    rw [he]
    exact h

/-- Membership in the subcomplex is precisely the Euclidean Lipschitz condition. -/
@[simp]
theorem mem_lipschitzSingularSubcomplex_iff (Y : Type u) [PseudoEMetricSpace Y]
    {n : SimplexCategoryᵒᵖ} (σ : (toSSet.obj (of Y)).obj n) :
    σ ∈ (lipschitzSingularSubcomplex Y).obj n ↔
      TauCeti.Convexity.StdSimplex.LipschitzWeights ((of Y).toSSetObjEquiv n σ) := by
  rfl

/-- A native Lipschitz singular simplex of degree `n` in an extended metric space. -/
abbrev LipschitzSingularSimplex (Y : Type u) [PseudoEMetricSpace Y] (n : ℕ) :=
  (lipschitzSingularSubcomplex Y).toSSet _⦋n⦌


/-- The integral Lipschitz singular chain complex, using native simplicial chains. -/
abbrev lipschitzSingularChainComplex (Y : Type u) [PseudoEMetricSpace Y] :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (lipschitzSingularSubcomplex Y).toSSet.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- Inclusion of Lipschitz chains into native integral singular chains. -/
def lipschitzSingularChainInclusion (Y : Type u) [PseudoEMetricSpace Y] :
    lipschitzSingularChainComplex Y ⟶
      ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (of Y) :=
  SSet.chainComplexMap (lipschitzSingularSubcomplex Y).ι (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- The Lipschitz chain inclusion is the chain map induced by the subcomplex inclusion. -/
theorem lipschitzSingularChainInclusion_eq_chainComplexMap (Y : Type u) [PseudoEMetricSpace Y] :
    lipschitzSingularChainInclusion Y =
      SSet.chainComplexMap (lipschitzSingularSubcomplex Y).ι (ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  rfl

/-- The integral Lipschitz singular chains include degreewise into the native singular chains. -/
instance mono_lipschitzSingularChainInclusion_f (Y : Type u) [PseudoEMetricSpace Y] (n : ℕ) :
    Mono ((lipschitzSingularChainInclusion Y).f n) :=
  inferInstanceAs (Mono ((SSet.chainComplexMap
    (SSetPair.of (lipschitzSingularSubcomplex Y).ι).hom (ModuleCat.of ℤ (ULift.{u} ℤ))).f n))

/-- The inclusion of Lipschitz singular chains is a monomorphism of chain complexes. -/
instance mono_lipschitzSingularChainInclusion (Y : Type u) [PseudoEMetricSpace Y] :
    Mono (lipschitzSingularChainInclusion Y) :=
  HomologicalComplex.mono_of_mono_f _ inferInstance

variable {Y Z W : Type u} [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] [PseudoEMetricSpace W]

/-- A Lipschitz function acts on the subcomplex of Lipschitz singular simplices. -/
def _root_.LipschitzWith.lipschitzSingularSubcomplexMap {K : ℝ≥0} {f : Y → Z}
    (hf : LipschitzWith K f) :
    (lipschitzSingularSubcomplex Y).toSSet ⟶ (lipschitzSingularSubcomplex Z).toSSet :=
  SSet.Subcomplex.lift
    ((lipschitzSingularSubcomplex Y).ι ≫ toSSet.map (ofHom ⟨f, hf.continuous⟩)) (by
      rintro n _ ⟨σ, rfl⟩
      -- The range witness has been substituted. Its image under the inclusion and the
      -- singular map is the pushforward of the underlying simplex.
      rw [mem_lipschitzSingularSubcomplex_iff]
      change TauCeti.Convexity.StdSimplex.LipschitzWeights ((of Z).toSSetObjEquiv n
        ((toSSet.map (ofHom ⟨f, hf.continuous⟩)).app n σ.val))
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
      obtain ⟨C, hC⟩ := TauCeti.Convexity.StdSimplex.lipschitzWeights_iff.1
        ((mem_lipschitzSingularSubcomplex_iff Y σ.val).1 σ.property)
      refine TauCeti.Convexity.StdSimplex.lipschitzWeights_iff.2 ⟨K * C,
        TauCeti.Convexity.StdSimplex.lipschitzWithWeights_iff.2
          fun x y ↦ (hf _ _).trans ?_⟩
      rw [ENNReal.coe_mul, mul_assoc]
      gcongr
      exact TauCeti.edist_le_mul_of_lipschitzWithWeights hC x y)

/-- The map induced by a Lipschitz function commutes with singular inclusion. -/
@[reassoc (attr := simp)]
theorem _root_.LipschitzWith.lipschitzSingularSubcomplexMap_ι {K : ℝ≥0} {f : Y → Z}
    (hf : LipschitzWith K f) :
    hf.lipschitzSingularSubcomplexMap ≫ (lipschitzSingularSubcomplex Z).ι =
      (lipschitzSingularSubcomplex Y).ι ≫ toSSet.map (ofHom ⟨f, hf.continuous⟩) :=
  SSet.Subcomplex.lift_ι _ _

/-- The identity induces the identity of the subcomplex of Lipschitz singular simplices. -/
@[simp]
theorem _root_.LipschitzWith.lipschitzSingularSubcomplexMap_id :
    (LipschitzWith.id (X := Y)).lipschitzSingularSubcomplexMap = 𝟙 _ := by
  -- Both sides send a Lipschitz simplex to the same underlying singular simplex.
  ext n σ
  rfl

/-- The map of Lipschitz singular subcomplexes induced by a composite is the composite of the
induced maps. -/
theorem _root_.LipschitzWith.lipschitzSingularSubcomplexMap_comp {K L : ℝ≥0} {f : Y → Z}
    {g : Z → W} (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    (hg.comp hf).lipschitzSingularSubcomplexMap =
      hf.lipschitzSingularSubcomplexMap ≫ hg.lipschitzSingularSubcomplexMap := by
  -- Both sides send a Lipschitz simplex to the same underlying singular simplex.
  ext n σ
  rfl

/-- For an isometry `f : Y → Z`, a singular simplex of `Y` is Lipschitz exactly when its image in
`Z` is. -/
theorem _root_.Isometry.lipschitzSingularSubcomplex_preimage {f : Y → Z} (hf : Isometry f) :
    (lipschitzSingularSubcomplex Z).preimage (toSSet.map (ofHom ⟨f, hf.continuous⟩)) =
      lipschitzSingularSubcomplex Y := by
  ext n σ
  rw [SSet.Subcomplex.preimage_obj, Set.mem_preimage, mem_lipschitzSingularSubcomplex_iff,
    mem_lipschitzSingularSubcomplex_iff, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  simp only [lipschitzWeights_iff, lipschitzWithWeights_iff, ConcreteCategory.hom_ofHom,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf.edist_eq]

/-- A singular simplex of a subspace `A` of `Y` is Lipschitz exactly when it is Lipschitz as a
simplex of `Y`. -/
@[simp]
theorem lipschitzSingularSubcomplex_preimage_subtypeVal (A : Set Y) :
    (lipschitzSingularSubcomplex Y).preimage
        (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) =
      lipschitzSingularSubcomplex A :=
  isometry_subtypeVal.lipschitzSingularSubcomplex_preimage

/-- The induced map of integral Lipschitz singular chain complexes. -/
def _root_.LipschitzWith.lipschitzSingularChainMap {K : ℝ≥0} {f : Y → Z}
    (hf : LipschitzWith K f) :
    lipschitzSingularChainComplex Y ⟶ lipschitzSingularChainComplex Z :=
  SSet.chainComplexMap (hf.lipschitzSingularSubcomplexMap) (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- The Lipschitz chain map is the chain map induced by the Lipschitz subcomplex map. -/
theorem _root_.LipschitzWith.lipschitzSingularChainMap_eq_chainComplexMap {K : ℝ≥0} {f : Y → Z}
    (hf : LipschitzWith K f) :
    hf.lipschitzSingularChainMap =
      SSet.chainComplexMap (hf.lipschitzSingularSubcomplexMap) (ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  rfl

/-- Mapping Lipschitz chains by the identity gives the identity chain map. -/
@[simp]
theorem lipschitzSingularChainMap_id :
    LipschitzWith.lipschitzSingularChainMap (LipschitzWith.id (X := Y)) =
      𝟙 (lipschitzSingularChainComplex Y) := by
  simp [LipschitzWith.lipschitzSingularChainMap]

/-- Mapping Lipschitz chains by a composite gives the composite of the chain maps. -/
theorem _root_.LipschitzWith.lipschitzSingularChainMap_comp {K L : ℝ≥0} {f : Y → Z} {g : Z → W}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    (hg.comp hf).lipschitzSingularChainMap =
      hf.lipschitzSingularChainMap ≫ hg.lipschitzSingularChainMap := by
  simp [LipschitzWith.lipschitzSingularChainMap, hf.lipschitzSingularSubcomplexMap_comp hg]

/-- Lipschitz pushforward is the restriction of ordinary singular pushforward. -/
@[reassoc (attr := simp)]
theorem _root_.LipschitzWith.lipschitzSingularChainMap_inclusion {K : ℝ≥0} {f : Y → Z}
    (hf : LipschitzWith K f) :
    hf.lipschitzSingularChainMap ≫ lipschitzSingularChainInclusion Z =
      lipschitzSingularChainInclusion Y ≫
        ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (ofHom ⟨f, hf.continuous⟩) := by
  -- Ordinary singular pushforward applies the simplicial chain functor to the singular map.
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))
  change F.map (hf.lipschitzSingularSubcomplexMap) ≫ F.map (lipschitzSingularSubcomplex Z).ι =
    F.map (lipschitzSingularSubcomplex Y).ι ≫ F.map (toSSet.map (ofHom ⟨f, hf.continuous⟩))
  rw [← F.map_comp, ← F.map_comp, LipschitzWith.lipschitzSingularSubcomplexMap_ι]

/-- Degree-`n` Lipschitz chains have a unique finitely supported expansion with integral
coefficients on the Lipschitz singular simplices. -/
def lipschitzSingularChainCoefficients {n : ℕ} :
    (lipschitzSingularChainComplex Y).X n ≃ₗ[ℤ]
      ((lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌) →₀ ℤ) :=
  ((lipschitzSingularSubcomplex Y).toSSet.chainsLinearEquivFinsupp (ULift.{u} ℤ) n).trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)

/-- Lipschitz pushforward pushes the finitely supported coefficient function
along the induced map of simplices. -/
theorem _root_.LipschitzWith.lipschitzSingularChainCoefficients_map {K : ℝ≥0} {g : Y → Z}
    (hg : LipschitzWith K g) (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainCoefficients ((hg.lipschitzSingularChainMap).f n c) =
      (lipschitzSingularChainCoefficients c).mapDomain
        ((hg.lipschitzSingularSubcomplexMap).app _) := by
  unfold lipschitzSingularChainCoefficients LipschitzWith.lipschitzSingularChainMap
  rw [LinearEquiv.trans_apply, SSet.chainsLinearEquivFinsupp_chainComplexMap_f,
    LinearEquiv.trans_apply]
  symm
  exact Finsupp.mapDomain_mapRange _ _ _ (map_zero ULift.moduleEquiv)
    (map_add ULift.moduleEquiv)

/-- The coefficient expansion of a simplex generator is `Finsupp.single σ a`. -/
@[simp]
theorem lipschitzSingularChainCoefficients_ι {n : ℕ}
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌)) (a : ℤ) :
    lipschitzSingularChainCoefficients
      ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a)) = Finsupp.single σ a := by
  rw [lipschitzSingularChainCoefficients, LinearEquiv.trans_apply,
    SSet.chainsLinearEquivFinsupp_ιChainComplex]
  -- Expose the mapRange underlying the coefficient equivalence so that
  -- Finsupp.mapRange_single can compute its action on the single coefficient.
  change Finsupp.mapRange (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)
    (map_zero ULift.moduleEquiv) _ = _
  rw [Finsupp.mapRange_single]
  rfl

/-- A single coefficient represents the native simplex generator with that coefficient. -/
@[simp]
theorem lipschitzSingularChainCoefficients_symm_single {n : ℕ}
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌)) (a : ℤ) :
    lipschitzSingularChainCoefficients.symm (Finsupp.single σ a) =
      (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a) :=
  lipschitzSingularChainCoefficients.symm_apply_eq.2
    (lipschitzSingularChainCoefficients_ι σ a).symm

/-- The support of a Lipschitz chain is the union of images of its nonzero simplices. -/
def lipschitzSingularChainSupport {n : ℕ} (c : (lipschitzSingularChainComplex Y).X n) : Set Y :=
  ⋃ σ ∈ (lipschitzSingularChainCoefficients c).support,
    Set.range ((of Y).toSSetObjEquiv _ σ.val)

/-- A point belongs to the chain support exactly when a nonzero simplex contains it. -/
theorem mem_lipschitzSingularChainSupport_iff {n : ℕ}
    (c : (lipschitzSingularChainComplex Y).X n) (y : Y) :
    y ∈ lipschitzSingularChainSupport c ↔
      ∃ σ, lipschitzSingularChainCoefficients c σ ≠ 0 ∧
        ∃ x, (of Y).toSSetObjEquiv _ σ.val x = y := by
  classical
  simp [lipschitzSingularChainSupport, Finsupp.mem_support_iff]

/-- A Lipschitz singular chain has compact support. -/
theorem isCompact_lipschitzSingularChainSupport {n : ℕ}
    (c : (lipschitzSingularChainComplex Y).X n) :
    IsCompact (lipschitzSingularChainSupport c) := by
  classical
  unfold lipschitzSingularChainSupport
  exact (lipschitzSingularChainCoefficients c).support.finite_toSet.isCompact_biUnion
    fun σ _ ↦ isCompact_range ((of Y).toSSetObjEquiv _ σ.val).continuous

/-- The constant Lipschitz zero-simplex at a point. -/
def lipschitzPointSimplex (y : Y) : LipschitzSingularSimplex Y 0 :=
  let X := _root_.TopCat.of Y
  let f : C(StdSimplex ℝ (Fin 1), Y) := ContinuousMap.const _ y
  let σ := (X.toSSetObjEquiv (.op ⦋0⦌)).symm f
  ⟨σ, by
    rw [mem_lipschitzSingularSubcomplex_iff, Equiv.apply_symm_apply]
    exact lipschitzWeights_iff.2 ⟨0, lipschitzWithWeights_iff.2 fun _ _ ↦ by simp [f]⟩⟩

/-- The singular realization of the point simplex is constant with value the given point. -/
theorem toSSetObjEquiv_lipschitzPointSimplex_apply (y : Y) (t : StdSimplex ℝ (Fin 1)) :
    (of Y).toSSetObjEquiv (.op ⦋0⦌) (lipschitzPointSimplex y).val t = y := by
  simp [lipschitzPointSimplex]

/-- The underlying singular simplex is the one corresponding to the constant map. -/
@[simp]
theorem lipschitzPointSimplex_val (y : Y) :
    (lipschitzPointSimplex y).val =
      ((of Y).toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ y) := (rfl)

/-- The native zero-chain with coefficient one at the given point. -/
def lipschitzPointChain (y : Y) : (lipschitzSingularChainComplex Y).X 0 :=
  (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
    (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (lipschitzPointSimplex y) (ULift.up 1)

/-- The point chain is the unit generator at the point simplex. -/
theorem lipschitzPointChain_def (y : Y) :
    lipschitzPointChain y = (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (lipschitzPointSimplex y) (ULift.up 1) := (rfl)

/-- The faces of a Lipschitz simplex are the faces of its underlying singular simplex. -/
theorem lipschitzSingularSubcomplex_δ_val {n : ℕ} (i : Fin (n + 2))
    (σ : LipschitzSingularSimplex Y (n + 1)) :
    ((lipschitzSingularSubcomplex Y).toSSet.δ i σ).val = (toSSet.obj (of Y)).δ i σ.val := (rfl)

/-- The boundary of a Lipschitz simplex with coefficient `a` is the alternating sum of its faces
with coefficient `a`. -/
theorem lipschitzSingularChainComplex_d_ιChainComplex {n : ℕ}
    (σ : LipschitzSingularSimplex Y (n + 1)) (a : ℤ) :
    (lipschitzSingularChainComplex Y).d (n + 1) n
      ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
          ((lipschitzSingularSubcomplex Y).toSSet.δ i σ) (ULift.up a) :=
  SSet.ιChainComplex_d_apply _ _ σ _

/-- The boundary of a Lipschitz one-simplex `σ` with coefficient `a` is
`a ⟨σ(e₁)⟩ - a ⟨σ(e₀)⟩`, written with the two faces of `σ`. -/
theorem lipschitzSingularChainComplex_d_ιChainComplex_one (σ : LipschitzSingularSimplex Y 1)
    (a : ℤ) :
    (lipschitzSingularChainComplex Y).d 1 0 ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a)) =
      (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
          ((lipschitzSingularSubcomplex Y).toSSet.δ 0 σ) (ULift.up a) -
        (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
          ((lipschitzSingularSubcomplex Y).toSSet.δ 1 σ) (ULift.up a) := by
  rw [lipschitzSingularChainComplex_d_ιChainComplex, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Total coefficient of a Lipschitz zero-chain. -/
def lipschitzZeroChainAugmentation : (lipschitzSingularChainComplex Y).X 0 →ₗ[ℤ] ℤ :=
  (Finsupp.lsum ℤ (fun _ ↦ LinearMap.id)).comp lipschitzSingularChainCoefficients.toLinearMap

/-- The augmentation of a generator is its coefficient. -/
@[simp] theorem lipschitzZeroChainAugmentation_ι (σ : LipschitzSingularSimplex Y 0) (a : ℤ) :
    lipschitzZeroChainAugmentation ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a)) = a := by
  rw [lipschitzZeroChainAugmentation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    lipschitzSingularChainCoefficients_ι, Finsupp.lsum_single, LinearMap.id_apply]

/-- The augmentation is the sum of the coefficients of the chain. -/
theorem lipschitzZeroChainAugmentation_apply (c : (lipschitzSingularChainComplex Y).X 0) :
    lipschitzZeroChainAugmentation c =
      (lipschitzSingularChainCoefficients c).sum (fun _ a ↦ a) := by
  rw [lipschitzZeroChainAugmentation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lsum_apply]
  rfl

/-- The total coefficient of a point chain is one. -/
@[simp] theorem lipschitzZeroChainAugmentation_lipschitzPointChain (y : Y) :
    lipschitzZeroChainAugmentation (lipschitzPointChain y) = 1 := by
  unfold lipschitzPointChain
  exact lipschitzZeroChainAugmentation_ι _ _

/-- Every degree-one boundary has total coefficient zero. -/
theorem lipschitzZeroChainAugmentation_boundary (c : (lipschitzSingularChainComplex Y).X 1) :
    lipschitzZeroChainAugmentation ((lipschitzSingularChainComplex Y).d 1 0 c) = 0 := by
  let L := (lipschitzSingularSubcomplex Y).toSSet
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let ε : (L.chainComplex R).X 0 ⟶ R :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp lipschitzZeroChainAugmentation)
  have hε (σ : L _⦋0⦌) : L.ιChainComplex (R := R) σ ≫ ε = 𝟙 R := by
    ext a
    cases a with
    | up a =>
      -- The target coefficient object is lifted, so extensionality reads its integer component.
      change lipschitzZeroChainAugmentation (L.ιChainComplex (R := R) σ (ULift.up a)) = a
      exact lipschitzZeroChainAugmentation_ι _ _
  let ε₀ : (∐ (fun _ : SSet.π₀ L ↦ R)) ⟶ R := Limits.Sigma.desc (fun _ ↦ 𝟙 R)
  have hcomp : ε = SSet.π₀.fromChainComplexXZero L R ≫ ε₀ := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [hε, SSet.π₀.comp_fromChainComplexXZero_assoc]
    simp [ε₀]
  have h : (L.chainComplex R).d 1 0 ≫ ε = 0 := by
    rw [hcomp, ← Category.assoc, SSet.π₀.d_fromChainComplexXZero, Limits.zero_comp]
  have he := congrArg (fun k ↦ (k c).down) h
  rw [ConcreteCategory.comp_apply] at he
  -- Applying the lifted augmentation and reading its integer component gives the original map.
  exact he

end TauCeti.TopCat
