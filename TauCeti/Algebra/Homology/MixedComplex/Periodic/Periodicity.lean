/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.Restriction.Colimits
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.HomologySequence
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.Basic

/-!
# The periodicity of periodic cyclic homology

For a mixed complex `(M, b, B)`, multiplication by the formal variable `u` of degree `-2` is
invertible on Laurent series. So it is an isomorphism of chain complexes from the periodic cyclic
complex `CP(M) = (M((u)), b + u B)`, reindexed by `n ↦ n + 2`, onto `CP(M)` itself, and it
induces an isomorphism `u : HP_n(M) ≅ HP_{n - 2}(M)` for every `n ∈ ℤ`, naturally in `M`.

On the stage `u ^ (-r) CC⁻(M)` of `CP(M)`, multiplication by `u` moves the coefficient of
`u ^ (i - r)` to that of `u ^ (i + 1 - r)` (`TauCeti.MixedComplex.periodicCyclicStageU`). Unlike
on `CC⁻(M)`, it does not lose the coefficient of the lowest power: its inverse sends the stage `r`
to the stage `r + 1`, reindexed by `n ↦ n + 2`, renumbering the coefficients
(`TauCeti.MixedComplex.periodicCyclicStageUInv`). The inverse followed by multiplication by
`u` is the inclusion of the stage `r` into the stage `r + 1`, and multiplication by `u` followed
by the inverse is that inclusion reindexed by `n ↦ n + 2`. Passing to the colimit over `r`, the
two maps are mutually inverse isomorphisms of chain complexes. The reindexed complex `CP(M)[-2]`
is the colimit of the reindexed stages since restriction of complexes preserves colimits
(`HomologicalComplex.isColimitRestrictionCocone`).

## Main definitions

* `TauCeti.MixedComplex.periodicCyclicStageU`: multiplication by `u` on the stage
  `u ^ (-r) CC⁻(M)`.
* `TauCeti.MixedComplex.periodicCyclicStageUInv`: the inverse of multiplication by `u`, from the
  stage `r` to the stage `r + 1` reindexed by `n ↦ n + 2`.
* `TauCeti.MixedComplex.periodicCyclicShiftTwo`: the complex `CP(M)[-2]`, with `CP(M)_{n + 2}` in
  degree `n`.
* `TauCeti.MixedComplex.periodicCyclicShiftTwoDesc`: the chain map out of `CP(M)[-2]` given by
  compatible chain maps out of the reindexed stages.
* `TauCeti.MixedComplex.periodicCyclicU`: multiplication by `u`, the chain map
  `CP(M)[-2] ⟶ CP(M)`.
* `TauCeti.MixedComplex.periodicCyclicUIso`: multiplication by `u` as an isomorphism of chain
  complexes.
* `TauCeti.MixedComplex.periodicCyclicHomologyU`: the map `u : HP_n(M) ⟶ HP_{n - 2}(M)`.
* `TauCeti.MixedComplex.periodicCyclicHomologyUIso`: the periodicity isomorphism
  `HP_n(M) ≅ HP_{n - 2}(M)`.
* `TauCeti.MixedComplex.periodicCyclicHomologyUNatTrans`: the map `u : HP_n ⟶ HP_{n - 2}` as a
  natural transformation.

## Main results

* `TauCeti.MixedComplex.toPeriodicCyclicShiftTwo_periodicCyclicU`: multiplication by `u` on
  `CP(M)` restricts to multiplication by `u` on each stage.
* `TauCeti.MixedComplex.periodicCyclicU_naturality`,
  `TauCeti.MixedComplex.periodicCyclicHomologyU_naturality`: naturality in `M`.
* `TauCeti.MixedComplex.homologyMap_toPeriodicCyclic_periodicCyclicHomologyU`: on the classes
  coming from the stage `r`, the map `u` on `HP` is induced by multiplication by `u` on that
  stage.
* `TauCeti.MixedComplex.negativeCyclicU_negativeCyclicToPeriodicCyclic`,
  `TauCeti.MixedComplex.negativeCyclicHomologyU_homologyMap_negativeCyclicToPeriodicCyclic`: the
  canonical maps `CC⁻(M) ⟶ CP(M)` and `HC⁻_n(M) ⟶ HP_n(M)` commute with multiplication by `u`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

section Stages

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]
  (M : MixedComplex C)

/-- Multiplication by `u` on the stage `u ^ (-r) CC⁻(M)`, the chain map from the stage reindexed by
`n ↦ n + 2` to the stage. It moves the coefficient of `u ^ (i - r)` to that of `u ^ (i + 1 - r)`,
the new coefficient of `u ^ (-r)` being zero. -/
noncomputable def periodicCyclicStageU (r : ℕ) :
    (M.periodicCyclicStage r).restriction (ComplexShape.embeddingDown'Add 1 2) ⟶
      M.periodicCyclicStage r where
  f n := M.periodicCyclicStageLift fun
    | 0 => 0
    | i + 1 => M.periodicCyclicStageπ r (n + 2) i ≫ (M.complex.XIsoOfEq (by omega)).hom
  comm' n m _ := by
    ext (_ | _ | i) <;> simp

/-- The `u ^ (-r)`-coefficient of multiplication by `u` on the stage `r` is zero. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageU_f_π_zero (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStageU r).f n ≫ M.periodicCyclicStageπ r n 0 = 0 :=
  M.periodicCyclicStageLift_π _ 0

/-- Multiplication by `u` on the stage `r` moves the coefficient of `u ^ (i - r)` to that of
`u ^ (i + 1 - r)`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageU_f_π_succ (r : ℕ) (n : ℤ) (i : ℕ) :
    (M.periodicCyclicStageU r).f n ≫ M.periodicCyclicStageπ r n (i + 1) =
      M.periodicCyclicStageπ r (n + 2) i ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.periodicCyclicStageLift_π _ (i + 1)

/-- Dropping the coefficient of `u ^ (-(r + 1))` from `u x`, for `x` in the stage `r + 1`: the
result is `u` times the tail of `x`, plus `u` times the lowest term of `x`. -/
@[reassoc]
lemma periodicCyclicStageU_f_tail (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStageU (r + 1)).f n ≫ M.periodicCyclicStageTail r n =
      M.periodicCyclicStageTail r (n + 2) ≫ (M.periodicCyclicStageU r).f n +
        M.periodicCyclicStageπ (r + 1) (n + 2) 0 ≫
          (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫ M.periodicCyclicStageιZero r n := by
  ext (_ | i) <;> simp

/-- The inverse of multiplication by `u`, from the stage `u ^ (-r) CC⁻(M)` to the stage
`u ^ (-(r + 1)) CC⁻(M)` reindexed by `n ↦ n + 2`. Both have `CC⁻(M)_{n - 2 r}` in degree `n`, and
the coefficient of `u ^ (i - r)` is sent to that of `u ^ (i - (r + 1))`. -/
noncomputable def periodicCyclicStageUInv (r : ℕ) :
    M.periodicCyclicStage r ⟶
      (M.periodicCyclicStage (r + 1)).restriction (ComplexShape.embeddingDown'Add 1 2) where
  f n := M.periodicCyclicStageLift (r := r + 1) (n := n + 2) fun i ↦
    M.periodicCyclicStageπ r n i ≫ (M.complex.XIsoOfEq (by omega)).hom
  comm' n m _ := by
    refine M.periodicCyclicStage_hom_ext (r := r + 1) (n := m + 2) fun i ↦ ?_
    rcases i with _ | i <;> simp

/-- The inverse of multiplication by `u` sends the coefficient of `u ^ (i - r)` on the stage `r`
to that of `u ^ (i - (r + 1))` on the stage `r + 1`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageUInv_f_π (r : ℕ) (n : ℤ) (i : ℕ) :
    (M.periodicCyclicStageUInv r).f n ≫ M.periodicCyclicStageπ (r + 1) (n + 2) i =
      M.periodicCyclicStageπ r n i ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.periodicCyclicStageLift_π _ i

/-- The inverse of multiplication by `u`, followed by multiplication by `u`, is the inclusion of
the stage `r` into the stage `r + 1`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageUInv_comp_periodicCyclicStageU (r : ℕ) :
    M.periodicCyclicStageUInv r ≫ M.periodicCyclicStageU (r + 1) =
      M.periodicCyclicStageInclusion r := by
  ext n : 1
  ext (_ | i) <;> simp

/-- Multiplication by `u`, followed by its inverse, is the inclusion of the stage `r` into the
stage `r + 1`, reindexed by `n ↦ n + 2`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageU_comp_periodicCyclicStageUInv (r : ℕ) :
    M.periodicCyclicStageU r ≫ M.periodicCyclicStageUInv r =
      HomologicalComplex.restrictionMap (M.periodicCyclicStageInclusion r) _ := by
  ext n : 1
  refine M.periodicCyclicStage_hom_ext (r := r + 1) (n := n + 2) fun i ↦ ?_
  rcases i with _ | i <;> simp

/-- The inverse of multiplication by `u` commutes with the stage inclusions. -/
@[reassoc]
lemma periodicCyclicStageInclusion_comp_periodicCyclicStageUInv (r : ℕ) :
    M.periodicCyclicStageInclusion r ≫ M.periodicCyclicStageUInv (r + 1) =
      M.periodicCyclicStageUInv r ≫
        HomologicalComplex.restrictionMap (M.periodicCyclicStageInclusion (r + 1)) _ := by
  ext n : 1
  refine M.periodicCyclicStage_hom_ext (r := r + 2) (n := n + 2) fun i ↦ ?_
  rcases i with _ | i <;> simp

variable {M} {N : MixedComplex C}

/-- Multiplication by `u` on the stages is natural in the mixed complex. -/
@[reassoc]
lemma periodicCyclicStageU_naturality (f : M ⟶ N) (r : ℕ) :
    HomologicalComplex.restrictionMap (periodicCyclicStageMap f r) _ ≫ N.periodicCyclicStageU r =
      M.periodicCyclicStageU r ≫ periodicCyclicStageMap f r := by
  ext n : 1
  ext (_ | i) <;> simp [HomologicalComplex.XIsoOfEq_hom_naturality]

end Stages

section Colimit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]
  [HasColimitsOfShape ℕ C] (M : MixedComplex C)

/-- The complex `CP(M)[-2]`: its term in degree `n` is `CP(M)_{n + 2}`, with the differential of
`CP(M)`. It is the restriction of `CP(M)` along the renumbering `n ↦ n + 2` of chain complexes
indexed by `ℤ`, and the source of multiplication by `u`. -/
noncomputable abbrev periodicCyclicShiftTwo : ChainComplex C ℤ :=
  M.periodicCyclic.restriction (ComplexShape.embeddingDown'Add 1 2)

/-- The map from the stage `u ^ (-r) CC⁻(M)`, reindexed by `n ↦ n + 2`, to `CP(M)[-2]`. -/
noncomputable abbrev toPeriodicCyclicShiftTwo (r : ℕ) :
    (M.periodicCyclicStage r).restriction (ComplexShape.embeddingDown'Add 1 2) ⟶
      M.periodicCyclicShiftTwo :=
  HomologicalComplex.restrictionMap (M.toPeriodicCyclic r) _

/-- The maps from the reindexed stages to `CP(M)[-2]` are compatible with the reindexed stage
inclusions. -/
@[reassoc (attr := simp)]
lemma restrictionMap_periodicCyclicStageInclusion_comp_toPeriodicCyclicShiftTwo (r : ℕ) :
    HomologicalComplex.restrictionMap (M.periodicCyclicStageInclusion r)
        (ComplexShape.embeddingDown'Add 1 2) ≫ M.toPeriodicCyclicShiftTwo (r + 1) =
      M.toPeriodicCyclicShiftTwo r := by
  rw [← HomologicalComplex.restrictionMap_comp, periodicCyclicStageInclusion_comp_toPeriodicCyclic]

/-- `CP(M)[-2]` is the colimit of the stages reindexed by `n ↦ n + 2`. -/
noncomputable def isColimitPeriodicCyclicShiftTwo :
    IsColimit (HomologicalComplex.restrictionCocone (ComplexShape.embeddingDown'Add 1 2)
      (colimit.cocone M.periodicCyclicDiagram)) :=
  HomologicalComplex.isColimitRestrictionCocone _ (colimit.isColimit _)

/-- Two chain maps out of `CP(M)[-2]` agreeing on every reindexed stage are equal. -/
lemma periodicCyclicShiftTwo_hom_ext {K : ChainComplex C ℤ} {f g : M.periodicCyclicShiftTwo ⟶ K}
    (h : ∀ r, M.toPeriodicCyclicShiftTwo r ≫ f = M.toPeriodicCyclicShiftTwo r ≫ g) : f = g :=
  M.isColimitPeriodicCyclicShiftTwo.hom_ext h

/-- The chain map out of `CP(M)[-2]` given by chain maps out of the reindexed stages compatible
with the reindexed stage inclusions. -/
noncomputable def periodicCyclicShiftTwoDesc {K : ChainComplex C ℤ}
    (g : ∀ r, (M.periodicCyclicStage r).restriction (ComplexShape.embeddingDown'Add 1 2) ⟶ K)
    (hg : ∀ r, HomologicalComplex.restrictionMap (M.periodicCyclicStageInclusion r) _ ≫
      g (r + 1) = g r) : M.periodicCyclicShiftTwo ⟶ K :=
  M.isColimitPeriodicCyclicShiftTwo.desc
    { pt := K
      ι := NatTrans.ofSequence g fun r ↦ by
        rw [HomologicalComplex.restrictionDiagram_map, periodicCyclicDiagram_map_succ]
        exact (hg r).trans (Category.comp_id _).symm }

/-- The chain map out of `CP(M)[-2]` built from chain maps out of the reindexed stages restricts
to them. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclicShiftTwo_periodicCyclicShiftTwoDesc {K : ChainComplex C ℤ}
    (g : ∀ r, (M.periodicCyclicStage r).restriction (ComplexShape.embeddingDown'Add 1 2) ⟶ K)
    (hg : ∀ r, HomologicalComplex.restrictionMap (M.periodicCyclicStageInclusion r) _ ≫
      g (r + 1) = g r) (r : ℕ) :
    M.toPeriodicCyclicShiftTwo r ≫ M.periodicCyclicShiftTwoDesc g hg = g r :=
  M.isColimitPeriodicCyclicShiftTwo.fac _ r

/-- Multiplication by `u`, the chain map `CP(M)[-2] ⟶ CP(M)`, acting on each stage
`u ^ (-r) CC⁻(M)` by `TauCeti.MixedComplex.periodicCyclicStageU`. -/
noncomputable def periodicCyclicU : M.periodicCyclicShiftTwo ⟶ M.periodicCyclic :=
  M.periodicCyclicShiftTwoDesc (fun r ↦ M.periodicCyclicStageU r ≫ M.toPeriodicCyclic r)
    fun r ↦ by
      rw [← periodicCyclicStageU_comp_periodicCyclicStageUInv, Category.assoc,
        periodicCyclicStageUInv_comp_periodicCyclicStageU_assoc,
        periodicCyclicStageInclusion_comp_toPeriodicCyclic]

/-- Multiplication by `u` on `CP(M)` restricts to multiplication by `u` on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclicShiftTwo_periodicCyclicU (r : ℕ) :
    M.toPeriodicCyclicShiftTwo r ≫ M.periodicCyclicU =
      M.periodicCyclicStageU r ≫ M.toPeriodicCyclic r :=
  M.toPeriodicCyclicShiftTwo_periodicCyclicShiftTwoDesc _ _ r

/-- The canonical map `CC⁻(M) ⟶ CP(M)` commutes with multiplication by `u`. -/
@[reassoc]
lemma negativeCyclicU_negativeCyclicToPeriodicCyclic :
    M.negativeCyclicU ≫ M.negativeCyclicToPeriodicCyclic =
      HomologicalComplex.restrictionMap M.negativeCyclicToPeriodicCyclic _ ≫
        M.periodicCyclicU := by
  have h : M.negativeCyclicU ≫ M.periodicCyclicStageZeroIso.inv =
      HomologicalComplex.restrictionMap M.periodicCyclicStageZeroIso.inv _ ≫
        M.periodicCyclicStageU 0 := by
    ext n : 1
    ext (_ | i) <;> simp
  rw [negativeCyclicToPeriodicCyclic_def, reassoc_of% h, HomologicalComplex.restrictionMap_comp,
    Category.assoc, toPeriodicCyclicShiftTwo_periodicCyclicU]

/-- The inverse of multiplication by `u`, the chain map `CP(M) ⟶ CP(M)[-2]`, sending the stage
`r` to the stage `r + 1` by `TauCeti.MixedComplex.periodicCyclicStageUInv`. -/
noncomputable def periodicCyclicUInv : M.periodicCyclic ⟶ M.periodicCyclicShiftTwo :=
  M.periodicCyclicDesc (fun r ↦ M.periodicCyclicStageUInv r ≫ M.toPeriodicCyclicShiftTwo (r + 1))
    fun r ↦ by
      rw [periodicCyclicStageInclusion_comp_periodicCyclicStageUInv_assoc,
        restrictionMap_periodicCyclicStageInclusion_comp_toPeriodicCyclicShiftTwo]

/-- The inverse of multiplication by `u` on `CP(M)` restricts to that on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_periodicCyclicUInv (r : ℕ) :
    M.toPeriodicCyclic r ≫ M.periodicCyclicUInv =
      M.periodicCyclicStageUInv r ≫ M.toPeriodicCyclicShiftTwo (r + 1) :=
  M.toPeriodicCyclic_periodicCyclicDesc _ _ r

/-- Multiplication by `u` is an isomorphism of chain complexes `CP(M)[-2] ≅ CP(M)`: on Laurent
series, `u` is invertible. -/
@[expose, simps]
noncomputable def periodicCyclicUIso : M.periodicCyclicShiftTwo ≅ M.periodicCyclic where
  hom := M.periodicCyclicU
  inv := M.periodicCyclicUInv
  hom_inv_id := M.periodicCyclicShiftTwo_hom_ext fun r ↦ by
    rw [toPeriodicCyclicShiftTwo_periodicCyclicU_assoc, toPeriodicCyclic_periodicCyclicUInv,
      periodicCyclicStageU_comp_periodicCyclicStageUInv_assoc,
      restrictionMap_periodicCyclicStageInclusion_comp_toPeriodicCyclicShiftTwo, Category.comp_id]
  inv_hom_id := M.periodicCyclic_hom_ext fun r ↦ by
    rw [toPeriodicCyclic_periodicCyclicUInv_assoc, toPeriodicCyclicShiftTwo_periodicCyclicU,
      periodicCyclicStageUInv_comp_periodicCyclicStageU_assoc,
      periodicCyclicStageInclusion_comp_toPeriodicCyclic, Category.comp_id]

instance : IsIso M.periodicCyclicU :=
  M.periodicCyclicUIso.isIso_hom

/-- For a cycle `z` of `CP(M)_n`, its image `u z` in `CP(M)_{n - 2}` is a cycle. -/
lemma comp_periodicCyclicU_f_d_eq_zero {n : ℤ} {A : C} (z : A ⟶ M.periodicCyclic.X n)
    (hz : z ≫ M.periodicCyclic.d n (n - 1) = 0) :
    (z ≫ (M.periodicCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
        M.periodicCyclicU.f (n - 2)) ≫ M.periodicCyclic.d (n - 2) (n - 3) = 0 :=
  ChainComplex.comp_XIsoOfEq_hom_f_d_eq_zero M.periodicCyclicU (sub_add_cancel n 2) (by omega) z hz

variable {M} {N : MixedComplex C}

/-- The restriction of `CP(f)` to `CP(M)[-2] ⟶ CP(N)[-2]` restricts to the map induced by `f` on
each reindexed stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclicShiftTwo_comp_restrictionMap_periodicCyclicMap (f : M ⟶ N) (r : ℕ) :
    M.toPeriodicCyclicShiftTwo r ≫
        HomologicalComplex.restrictionMap (periodicCyclicMap f)
          (ComplexShape.embeddingDown'Add 1 2) =
      HomologicalComplex.restrictionMap (periodicCyclicStageMap f r) _ ≫
        N.toPeriodicCyclicShiftTwo r := by
  rw [← HomologicalComplex.restrictionMap_comp, toPeriodicCyclic_comp_periodicCyclicMap,
    HomologicalComplex.restrictionMap_comp]

/-- Multiplication by `u` is natural: `CP(f)[-2] ≫ u_N = u_M ≫ CP(f)`, where `CP(f)[-2]` is the
restriction of `CP(f)`. -/
@[reassoc]
lemma periodicCyclicU_naturality (f : M ⟶ N) :
    HomologicalComplex.restrictionMap (periodicCyclicMap f) _ ≫ N.periodicCyclicU =
      M.periodicCyclicU ≫ periodicCyclicMap f :=
  M.periodicCyclicShiftTwo_hom_ext fun r ↦ by
    rw [toPeriodicCyclicShiftTwo_periodicCyclicU_assoc, toPeriodicCyclic_comp_periodicCyclicMap,
      toPeriodicCyclicShiftTwo_comp_restrictionMap_periodicCyclicMap_assoc,
      toPeriodicCyclicShiftTwo_periodicCyclicU, periodicCyclicStageU_naturality_assoc]

end Colimit

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasProductsOfShape ℕ C] [HasColimitsOfShape ℕ C] (M : MixedComplex C)

/-- The map `u : HP_n(M) ⟶ HP_{n - 2}(M)` induced by multiplication by `u`, through the
identification of `HP_n(M)` with the homology of `CP(M)[-2]` in degree `n - 2`. It is an
isomorphism, `TauCeti.MixedComplex.periodicCyclicHomologyUIso`. -/
noncomputable def periodicCyclicHomologyU (n : ℤ) :
    M.periodicCyclic.homology n ⟶ M.periodicCyclic.homology (n - 2) :=
  (M.periodicCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).inv ≫
    HomologicalComplex.homologyMap M.periodicCyclicU (n - 2)

/-- The map `u : HP_n(M) ⟶ HP_{n - 2}(M)` is the map induced by multiplication by `u` on homology,
through the identification of `HP_n(M)` with the homology of `CP(M)[-2]` in degree `n - 2`. -/
lemma periodicCyclicHomologyU_def (n : ℤ) :
    M.periodicCyclicHomologyU n =
      (M.periodicCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).inv ≫
        HomologicalComplex.homologyMap M.periodicCyclicU (n - 2) := by
  rw [periodicCyclicHomologyU]

instance (n : ℤ) : IsIso (M.periodicCyclicHomologyU n) := by
  rw [periodicCyclicHomologyU_def]
  infer_instance

/-- The **periodicity of periodic cyclic homology**: multiplication by `u` is an isomorphism
`HP_n(M) ≅ HP_{n - 2}(M)` for every `n ∈ ℤ`. -/
noncomputable def periodicCyclicHomologyUIso (n : ℤ) :
    M.periodicCyclic.homology n ≅ M.periodicCyclic.homology (n - 2) :=
  asIso (M.periodicCyclicHomologyU n)

@[simp]
lemma periodicCyclicHomologyUIso_hom (n : ℤ) :
    (M.periodicCyclicHomologyUIso n).hom = M.periodicCyclicHomologyU n := by
  rw [periodicCyclicHomologyUIso, asIso_hom]

/-- The inverse of the periodicity isomorphism is induced by the inverse of multiplication by `u`
on `CP(M)`. -/
lemma periodicCyclicHomologyUIso_inv (n : ℤ) :
    (M.periodicCyclicHomologyUIso n).inv =
      HomologicalComplex.homologyMap M.periodicCyclicUInv (n - 2) ≫
        (M.periodicCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).hom := by
  refine Iso.inv_ext ?_
  rw [periodicCyclicHomologyUIso_hom, periodicCyclicHomologyU_def, Category.assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, ← periodicCyclicUIso_hom, ← periodicCyclicUIso_inv,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp, Iso.inv_hom_id]

/-- The map `u : HP_n(M) ⟶ HP_{n - 2}(M)` sends the class of a cycle `z` of `CP(M)_n` to the class
of `u z`. -/
@[reassoc]
theorem liftCycles_homologyπ_periodicCyclicHomologyU {n : ℤ} {A : C}
    (z : A ⟶ M.periodicCyclic.X n) (hz : z ≫ M.periodicCyclic.d n (n - 1) = 0) :
    M.periodicCyclic.liftCycles z (n - 1) (by simp) hz ≫ M.periodicCyclic.homologyπ n ≫
        M.periodicCyclicHomologyU n =
      M.periodicCyclic.liftCycles
          (z ≫ (M.periodicCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
            M.periodicCyclicU.f (n - 2)) (n - 3) (by simp; omega)
          (M.comp_periodicCyclicU_f_d_eq_zero z hz) ≫
        M.periodicCyclic.homologyπ (n - 2) := by
  rw [periodicCyclicHomologyU_def]
  exact ChainComplex.liftCycles_homologyπ_restrictionAddHomologyIso_inv_homologyMap
    M.periodicCyclicU (sub_add_cancel n 2) z (n - 3) (n - 1) (by simp; omega) (by simp) hz

/-- On the classes coming from the stage `u ^ (-r) CC⁻(M)`, the map `u : HP_n(M) ⟶ HP_{n - 2}(M)`
is induced by multiplication by `u` on that stage. -/
@[reassoc]
theorem homologyMap_toPeriodicCyclic_periodicCyclicHomologyU (r : ℕ) (n : ℤ) :
    HomologicalComplex.homologyMap (M.toPeriodicCyclic r) n ≫ M.periodicCyclicHomologyU n =
      ((M.periodicCyclicStage r).restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).inv ≫
        HomologicalComplex.homologyMap (M.periodicCyclicStageU r) (n - 2) ≫
          HomologicalComplex.homologyMap (M.toPeriodicCyclic r) (n - 2) := by
  rw [periodicCyclicHomologyU_def, ChainComplex.homologyMap_restrictionAddHomologyIso_inv_assoc,
    ← HomologicalComplex.homologyMap_comp, toPeriodicCyclicShiftTwo_periodicCyclicU,
    HomologicalComplex.homologyMap_comp]

/-- The canonical map `HC⁻_n(M) ⟶ HP_n(M)` commutes with multiplication by `u`. -/
@[reassoc]
theorem negativeCyclicHomologyU_homologyMap_negativeCyclicToPeriodicCyclic (n : ℤ) :
    M.negativeCyclicHomologyU n ≫
        HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic (n - 2) =
      HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n ≫
        M.periodicCyclicHomologyU n := by
  rw [negativeCyclicHomologyU_def, periodicCyclicHomologyU_def, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, negativeCyclicU_negativeCyclicToPeriodicCyclic,
    HomologicalComplex.homologyMap_comp,
    ChainComplex.homologyMap_restrictionAddHomologyIso_inv_assoc]

variable {M} {N : MixedComplex C}

/-- The map `u` on periodic cyclic homology is natural in `M`. -/
@[reassoc]
theorem periodicCyclicHomologyU_naturality (f : M ⟶ N) (n : ℤ) :
    M.periodicCyclicHomologyU n ≫ HomologicalComplex.homologyMap (periodicCyclicMap f) (n - 2) =
      HomologicalComplex.homologyMap (periodicCyclicMap f) n ≫ N.periodicCyclicHomologyU n := by
  rw [periodicCyclicHomologyU_def, periodicCyclicHomologyU_def, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← periodicCyclicU_naturality,
    HomologicalComplex.homologyMap_comp,
    ChainComplex.homologyMap_restrictionAddHomologyIso_inv_assoc]

variable (C) in
/-- The map `u : HP_n ⟶ HP_{n - 2}` as a natural transformation between functors on mixed
complexes. -/
noncomputable def periodicCyclicHomologyUNatTrans (n : ℤ) :
    periodicCyclicFunctor C ⋙ HomologicalComplex.homologyFunctor C _ n ⟶
      periodicCyclicFunctor C ⋙ HomologicalComplex.homologyFunctor C _ (n - 2) where
  app M := M.periodicCyclicHomologyU n
  naturality _ _ f := (periodicCyclicHomologyU_naturality f n).symm

variable (M) in
@[simp]
lemma periodicCyclicHomologyUNatTrans_app (n : ℤ) :
    (periodicCyclicHomologyUNatTrans C n).app M = M.periodicCyclicHomologyU n := (rfl)

instance (n : ℤ) : IsIso (periodicCyclicHomologyUNatTrans C n) :=
  have (M : MixedComplex C) : IsIso ((periodicCyclicHomologyUNatTrans C n).app M) := by
    rw [periodicCyclicHomologyUNatTrans_app]
    exact inferInstanceAs (IsIso (M.periodicCyclicHomologyU n))
  NatIso.isIso_of_isIso_app _

end Homology

end MixedComplex

end TauCeti
