/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.DistinctFiberPower
public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Ordered branches of strict normal crossings data

For a strict normal crossings datum `C : X.SNCData`, define its *branch scheme*
`C.branches = ∐ i, (C.comp i).subscheme` with the finite unramified projection `C.branchMap`.
Its scheme-theoretic image is defined by the intersection of the component ideals.
This intersection equals the divisor product
when the datum is transverse and the ambient stalks along it are regular. The induced map
`C.branchToDivisor` to the divisor is finite, unramified and surjective.

The ordered distinct `m`-th fibre power `distinctFiberPower C.branchMap m` decomposes canonically
as the disjoint union, over all injections `a : Fin m ↪ C.ι`, of the intersections
`(C.stratum (Finset.univ.map a)).subscheme` (`C.distinctFiberPowerIsoSigma`). When `C` is
relatively transverse along a morphism `f : X ⟶ S` smooth of relative dimension `n`, this scheme
is smooth of relative dimension `n - m` over `S` for `m ≤ n`, and empty for `m > n`.

The branch scheme and the ordered distinct fibre powers commute with base change
(`branchesBaseChangeIso` and `distinctFiberPowerBaseChangeIso`). On each stratum summand,
the first projection of the distinct fibre power comparison is the stratum's subscheme map
followed by its inclusion into the original distinct fibre power.

The file closes with the empty-divisor check (`isEmpty_distinctFiberPower_of_isEmpty`) and the
coordinate-axes check `V(xy) ⊂ 𝔸²_k`
(`card_two_and_isEmpty_three_distinctFiberPower_coordHyperplaneSNCData`).

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.SNCData

universe u

variable {X S : Scheme.{u}} (C : X.SNCData)

/-- The branch scheme of a strict normal crossings datum: the disjoint union of its components. -/
noncomputable abbrev branches : Scheme.{u} := ∐ fun i : C.ι ↦ (C.comp i).subscheme

/-- The finite unramified morphism from `C.branches` to `X` induced by the component inclusions. -/
noncomputable def branchMap : C.branches ⟶ X := Sigma.desc fun i : C.ι ↦ (C.comp i).subschemeι

/-- Restricting `C.branchMap` to the `i`-th summand recovers the `i`-th component inclusion. -/
@[reassoc (attr := simp)] theorem sigmaι_branchMap (i : C.ι) :
    Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i ≫ C.branchMap = (C.comp i).subschemeι :=
  Sigma.ι_comp_desc _ i

/-- The branch morphism of a strict normal crossings datum is finite. -/
instance isFinite_branchMap : IsFinite C.branchMap :=
  TauCeti.IsFinite.sigmaDesc fun _ ↦ inferInstance

/-- The branch morphism of a strict normal crossings datum is formally unramified. -/
instance formallyUnramified_branchMap : FormallyUnramified C.branchMap :=
  have : IsZariskiLocalAtSource @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance

/-- The branch morphism of a strict normal crossings datum is unramified. -/
instance unramified_branchMap : Unramified C.branchMap where

/-- The kernel of `C.branchMap` is the intersection of the component ideal sheaves. -/
theorem ker_branchMap_eq_iInf : C.branchMap.ker = ⨅ i : C.ι, C.comp i := by
  refine (C.branchMap.iInf_ker_openCover_map_comp
    (sigmaOpenCover fun i : C.ι ↦ (C.comp i).subscheme)).symm.trans ?_
  have h (i : C.ι) :
      (Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i ≫ C.branchMap).ker = C.comp i := by
    rw [C.sigmaι_branchMap, IdealSheafData.ker_subschemeι]
  -- The cover is indexed by the summands, with `Sigma.ι` as its structure maps.
  exact iInf_congr h

/-- The finite unramified morphism from the branch scheme `C.branches` to the closed subscheme
cut out by `C.divisor`. -/
noncomputable def branchToDivisor : C.branches ⟶ C.divisor.subscheme :=
  IsClosedImmersion.lift C.divisor.subschemeι C.branchMap <| by
    rw [IdealSheafData.ker_subschemeι, C.ker_branchMap_eq_iInf]
    exact le_iInf (divisor_le_comp C)

/-- `branchToDivisor` lies over `C.branchMap`. -/
@[reassoc (attr := simp)] theorem branchToDivisor_subschemeι :
    C.branchToDivisor ≫ C.divisor.subschemeι = C.branchMap :=
  IsClosedImmersion.lift_fac _ _ _

/-- On each summand `i`, `branchToDivisor` is the canonical inclusion into `C.divisor`. -/
@[reassoc (attr := simp)] theorem sigmaι_branchToDivisor (i : C.ι) :
    Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i ≫ C.branchToDivisor =
      IdealSheafData.inclusion (divisor_le_comp C i) := by
  rw [← cancel_mono C.divisor.subschemeι, Category.assoc, C.branchToDivisor_subschemeι,
    C.sigmaι_branchMap, IdealSheafData.inclusion_subschemeι]

/-- At a point of the `i`-th branch, the map to the ambient scheme is the component inclusion. -/
@[simp] theorem subschemeι_branchToDivisor_sigmaι_apply (i : C.ι) (z : (C.comp i).subscheme) :
    C.divisor.subschemeι (C.branchToDivisor (Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i z)) =
      (C.comp i).subschemeι z := by
  rw [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
    ← Scheme.Hom.comp_apply, C.sigmaι_branchMap]

/-- `C.branchToDivisor` is finite. -/
instance isFinite_branchToDivisor : IsFinite C.branchToDivisor :=
  have : IsFinite (C.branchToDivisor ≫ C.divisor.subschemeι) := by
    rw [C.branchToDivisor_subschemeι]; infer_instance
  IsFinite.of_comp _ C.divisor.subschemeι

/-- `C.branchToDivisor` is formally unramified. -/
instance formallyUnramified_branchToDivisor : FormallyUnramified C.branchToDivisor :=
  have : FormallyUnramified (C.branchToDivisor ≫ C.divisor.subschemeι) := by
    rw [C.branchToDivisor_subschemeι]; infer_instance
  FormallyUnramified.of_comp _ C.divisor.subschemeι

/-- `C.branchToDivisor` is unramified. -/
instance unramified_branchToDivisor : Unramified C.branchToDivisor where

/-- `C.branchToDivisor` is surjective on underlying topological spaces. -/
instance surjective_branchToDivisor : Surjective C.branchToDivisor := ⟨fun y ↦ by
  have hy : C.divisor.subschemeι y ∈ C.divisor.support :=
    C.divisor.range_subschemeι.le ⟨y, rfl⟩
  obtain ⟨i, hi⟩ := C.mem_support_divisor.mp hy
  obtain ⟨z, hz⟩ : C.divisor.subschemeι y ∈ Set.range (C.comp i).subschemeι := by
    rwa [IdealSheafData.range_subschemeι]
  refine ⟨Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i z,
    C.divisor.subschemeι.isClosedEmbedding.injective ?_⟩
  exact (C.subschemeι_branchToDivisor_sigmaι_apply i z).trans hz⟩

/-- For a transverse datum with regular ambient stalks along the divisor, the scheme-theoretic
image of `C.branchMap` is `C.divisor`. -/
theorem IsTransverse.ker_branchMap {C : X.SNCData} (hC : C.IsTransverse)
    (hreg : ∀ x ∈ C.divisor.support, IsRegularLocalRing (X.presheaf.stalk x)) :
    C.branchMap.ker = C.divisor :=
  C.ker_branchMap_eq_iInf.trans (hC.iInf_comp_eq_divisor hreg)

/-- For a transverse datum with regular ambient stalks along the divisor, `C.branchToDivisor`
is scheme-theoretically dominant. -/
theorem IsTransverse.isSchemeTheoreticallyDominant_branchToDivisor {C : X.SNCData}
    (hC : C.IsTransverse)
    (hreg : ∀ x ∈ C.divisor.support, IsRegularLocalRing (X.presheaf.stalk x)) :
    IsSchemeTheoreticallyDominant C.branchToDivisor := by
  refine ⟨le_antisymm ?_ bot_le⟩
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion C.branchToDivisor C.divisor.subschemeι,
    C.branchToDivisor_subschemeι, hC.ker_branchMap hreg, ← IdealSheafData.le_map_iff_comap_le,
    IdealSheafData.map_bot, C.divisor.ker_subschemeι]

/-- The branch scheme of a transverse datum is regular. -/
theorem IsTransverse.isRegular_branches {C : X.SNCData} (hC : C.IsTransverse) :
    TauCeti.AlgebraicGeometry.IsRegular C.branches :=
  (isRegular_iff_openCover (sigmaOpenCover (fun i : C.ι ↦ (C.comp i).subscheme))).mpr
    hC.isRegular_comp

section Decomposition

private noncomputable abbrev ιSub (i : C.ι) : (C.comp i).subscheme ⟶ C.branches :=
  Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i

private abbrev tStr {m : ℕ} (a : Fin m → C.ι) : X.IdealSheafData := ⨆ k : Fin m, C.comp (a k)

private lemma tStr_eq_stratum_map {m : ℕ} (a : Fin m ↪ C.ι) :
    C.tStr a = C.stratum (Finset.univ.map a) := (C.stratum_univ_map a).symm

private noncomputable def stratumIsoTStr {m : ℕ} (a : Fin m ↪ C.ι) :
    (C.stratum (Finset.univ.map a)).subscheme ≅ (C.tStr a).subscheme :=
  eqToIso (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm)

@[reassoc (attr := simp)] private lemma stratumIsoTStr_hom_subschemeι {m : ℕ}
    (a : Fin m ↪ C.ι) :
    (C.stratumIsoTStr a).hom ≫ (C.tStr a).subschemeι =
      (C.stratum (Finset.univ.map a)).subschemeι :=
  IdealSheafData.eqToHom_subschemeι (C.tStr_eq_stratum_map a).symm

@[reassoc (attr := simp)] private lemma stratumIsoTStr_hom_inclusion {m : ℕ} (a : Fin m ↪ C.ι)
    (k : Fin m) :
    (C.stratumIsoTStr a).hom ≫
        IdealSheafData.inclusion (le_iSup (fun r ↦ C.comp (a r)) k) =
      IdealSheafData.inclusion (C.comp_le_stratum_map a k) := by
  rw [← cancel_mono (C.comp (a k)).subschemeι, Category.assoc,
    IdealSheafData.inclusion_subschemeι, IdealSheafData.inclusion_subschemeι]
  exact IdealSheafData.eqToHom_subschemeι (C.tStr_eq_stratum_map a).symm

private noncomputable def tupleLiftCoords {m : ℕ} (a : Fin m → C.ι) :
    Fin m → (Over.mk (C.tStr a).subschemeι ⟶ Over.mk C.branchMap) := fun k ↦
  Over.homMk (IdealSheafData.inclusion (le_iSup (fun j ↦ C.comp (a j)) k) ≫ C.ιSub (a k))
    (by rw [Category.assoc]; exact (congrArg (IdealSheafData.inclusion _ ≫ ·)
      (C.sigmaι_branchMap (a k))).trans (IdealSheafData.inclusion_subschemeι _))

private noncomputable def stratumToFP {m : ℕ} (a : Fin m → C.ι) :
    (C.tStr a).subscheme ⟶ (tensorPow (Over.mk C.branchMap) m).left :=
  (tensorPow.lift m (C.tupleLiftCoords a)).left

@[reassoc (attr := simp)] private lemma stratumToFP_hom {m : ℕ} (a : Fin m → C.ι) :
    C.stratumToFP a ≫ (tensorPow (Over.mk C.branchMap) m).hom = (C.tStr a).subschemeι :=
  Over.w (tensorPow.lift m (C.tupleLiftCoords a))

@[reassoc (attr := simp)] private lemma stratumToFP_π {m : ℕ} (a : Fin m → C.ι) (k : Fin m) :
    C.stratumToFP a ≫ (tensorPow.π (Over.mk C.branchMap) m k).left =
      IdealSheafData.inclusion (le_iSup (fun j ↦ C.comp (a j)) k) ≫ C.ιSub (a k) :=
  tensorPow.lift_left_comp_π_left m (C.tupleLiftCoords a) k

private noncomputable def tupleOpen {m : ℕ} (a : Fin m → C.ι) :
    (tensorPow (Over.mk C.branchMap) m).left.Opens :=
  ⟨⋂ k : Fin m, (tensorPow.π (Over.mk C.branchMap) m k).left ⁻¹' Set.range (C.ιSub (a k)),
    isOpen_iInter_of_finite fun k ↦
      (isClopen_range_sigmaι (fun j : C.ι ↦ (C.comp j).subscheme) (a k)).isOpen.preimage
        (tensorPow.π (Over.mk C.branchMap) m k).left.continuous⟩

private lemma mem_tupleOpen_iff {m : ℕ} (a : Fin m → C.ι)
    (x : (tensorPow (Over.mk C.branchMap) m).left) :
    x ∈ C.tupleOpen a ↔ ∀ k : Fin m,
      (tensorPow.π (Over.mk C.branchMap) m k).left x ∈ Set.range (C.ιSub (a k)) := by
  rw [← SetLike.mem_coe]; exact Set.mem_iInter

private lemma range_tupleOpen_π {m : ℕ} (a : Fin m → C.ι) (k : Fin m) :
    Set.range ((C.tupleOpen a).ι ≫ (tensorPow.π (Over.mk C.branchMap) m k).left) ⊆
      Set.range (C.ιSub (a k)) := by
  rintro _ ⟨x, rfl⟩
  exact (C.mem_tupleOpen_iff a ((C.tupleOpen a).ι x)).mp
    x.property k

private lemma lift_tupleOpen_π_subschemeι {m : ℕ} (a : Fin m → C.ι) (k : Fin m) :
    IsOpenImmersion.lift (C.ιSub (a k)) _ (C.range_tupleOpen_π a k) ≫ (C.comp (a k)).subschemeι =
      (C.tupleOpen a).ι ≫ (tensorPow (Over.mk C.branchMap) m).hom := by
  rw [← C.sigmaι_branchMap, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
  exact congrArg ((C.tupleOpen a).ι ≫ ·) (Over.w (tensorPow.π (Over.mk C.branchMap) m k))

private noncomputable def tupleOpenToStratum {m : ℕ} (a : Fin m → C.ι) :
    (C.tupleOpen a).toScheme ⟶ (C.tStr a).subscheme :=
  IsClosedImmersion.lift (C.tStr a).subschemeι
    ((C.tupleOpen a).ι ≫ (tensorPow (Over.mk C.branchMap) m).hom) <| by
    rw [IdealSheafData.ker_subschemeι]
    refine iSup_le fun k ↦ ?_
    rw [← IdealSheafData.ker_subschemeι (C.comp (a k)), ← C.lift_tupleOpen_π_subschemeι a k]
    exact Scheme.Hom.le_ker_comp _ (C.comp (a k)).subschemeι

private lemma tupleOpenToStratum_subschemeι {m : ℕ} (a : Fin m → C.ι) :
    C.tupleOpenToStratum a ≫ (C.tStr a).subschemeι =
      (C.tupleOpen a).ι ≫ (tensorPow (Over.mk C.branchMap) m).hom :=
  IsClosedImmersion.lift_fac _ _ _

private lemma tupleOpenToStratum_comp_stratumToFP {m : ℕ} (a : Fin m → C.ι) :
    C.tupleOpenToStratum a ≫ C.stratumToFP a = (C.tupleOpen a).ι := by
  apply tensorPow.left_hom_ext
  · rw [Category.assoc, C.stratumToFP_hom, C.tupleOpenToStratum_subschemeι]
  · intro k
    have heq : C.tupleOpenToStratum a ≫ IdealSheafData.inclusion (le_iSup (fun j ↦ C.comp (a j)) k)
        = IsOpenImmersion.lift (C.ιSub (a k)) _ (C.range_tupleOpen_π a k) := by
      rw [← cancel_mono (C.comp (a k)).subschemeι, Category.assoc,
        IdealSheafData.inclusion_subschemeι, C.tupleOpenToStratum_subschemeι,
        C.lift_tupleOpen_π_subschemeι a k]
    have h := congrArg (C.tupleOpenToStratum a ≫ ·) (C.stratumToFP_π a k)
    rw [← Category.assoc, ← Category.assoc, heq, IsOpenImmersion.lift_fac] at h; exact h

private lemma inclusion_ιSub_eq_of_eq {I : X.IdealSheafData} {i j : C.ι} (h : i = j)
    (hi : C.comp i ≤ I) (hj : C.comp j ≤ I) :
    IdealSheafData.inclusion hi ≫ C.ιSub i = IdealSheafData.inclusion hj ≫ C.ιSub j := by
  subst h; rfl

private lemma mem_distinctOpens_of_mem_tupleOpen {m : ℕ} (a : Fin m → C.ι)
    {x : (tensorPow (Over.mk C.branchMap) m).left} (hx : x ∈ C.tupleOpen a) :
    x ∈ distinctFiberPowerOpens C.branchMap m ↔ Function.Injective a := by
  constructor
  · intro h i j hij; by_contra hne
    have hdiag : C.stratumToFP a ≫ fiberPowerPairProj C.branchMap m i j =
        (IdealSheafData.inclusion (le_iSup (fun r ↦ C.comp (a r)) i) ≫ C.ιSub (a i)) ≫
          pullback.diagonal C.branchMap := by
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, fiberPowerPairProj_snd, C.stratumToFP_π,
          pullback.diagonal_snd, Category.comp_id]
        exact C.inclusion_ιSub_eq_of_eq hij.symm _ _
    obtain ⟨z, rfl⟩ : x ∈ Set.range (C.tupleOpen a).ι := by rwa [Scheme.Opens.range_ι]
    have hy : C.stratumToFP a (C.tupleOpenToStratum a z) = (C.tupleOpen a).ι z := by
      rw [← Scheme.Hom.comp_apply, C.tupleOpenToStratum_comp_stratumToFP]
    refine (mem_distinctFiberPowerOpens_iff C.branchMap m _).mp h i j hne ?_
    rw [← hy, ← Scheme.Hom.comp_apply, hdiag]; exact ⟨_, rfl⟩
  · intro hinj; rw [mem_distinctFiberPowerOpens_iff]; intro i j hij ⟨z, hz⟩
    have h1 := congrArg (pullback.fst C.branchMap C.branchMap) hz
    have h2 := congrArg (pullback.snd C.branchMap C.branchMap) hz
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst, ← Scheme.Hom.comp_apply,
      fiberPowerPairProj_fst] at h1
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd, ← Scheme.Hom.comp_apply,
      fiberPowerPairProj_snd] at h2
    obtain ⟨_, hui⟩ := (C.mem_tupleOpen_iff a x).mp hx i
    obtain ⟨_, huj⟩ := (C.mem_tupleOpen_iff a x).mp hx j
    have hi := congrArg (sigmaIndex fun r : C.ι ↦ (C.comp r).subscheme) (hui.trans h1.symm)
    have hj := congrArg (sigmaIndex fun r : C.ι ↦ (C.comp r).subscheme) (huj.trans h2.symm)
    simp only [sigmaIndex_ι] at hi hj; exact hij (hinj (hi.trans hj.symm))

private lemma stratumToFP_mem_tupleOpen {m : ℕ} (a : Fin m → C.ι) (y : (C.tStr a).subscheme) :
    C.stratumToFP a y ∈ C.tupleOpen a :=
  (C.mem_tupleOpen_iff a _).mpr fun k ↦ by
    rw [← Scheme.Hom.comp_apply, C.stratumToFP_π]
    exact ⟨_, rfl⟩

private lemma stratumToDistinctFiberPower_disj {m : ℕ} (a : Fin m ↪ C.ι)
    (t : (C.stratum (Finset.univ.map a)).subscheme) (i j : Fin m) (hij : i ≠ j) :
    pullback.lift (IdealSheafData.inclusion (C.comp_le_stratum_map a i) ≫ C.ιSub (a i))
      (IdealSheafData.inclusion (C.comp_le_stratum_map a j) ≫ C.ιSub (a j))
      (by simp) t ∉ Set.range (pullback.diagonal C.branchMap) := by
  have hmem := C.stratumToFP_mem_tupleOpen a ((C.stratumIsoTStr a).hom t)
  have hfac : ((C.stratumIsoTStr a).hom ≫ C.stratumToFP a) ≫ fiberPowerPairProj C.branchMap m i j =
      pullback.lift (IdealSheafData.inclusion (C.comp_le_stratum_map a i) ≫ C.ιSub (a i))
        (IdealSheafData.inclusion (C.comp_le_stratum_map a j) ≫ C.ιSub (a j)) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [← hfac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (mem_distinctFiberPowerOpens_iff C.branchMap m _).mp
    ((C.mem_distinctOpens_of_mem_tupleOpen a hmem).mpr a.injective) i j hij

/-- The canonical open-and-closed immersion of the intersection of the branches `a 0, …, a (m-1)`
into `distinctFiberPower C.branchMap m`. -/
noncomputable def stratumToDistinctFiberPower {m : ℕ} (a : Fin m ↪ C.ι) :
    (C.stratum (Finset.univ.map a)).subscheme ⟶ distinctFiberPower C.branchMap m :=
  distinctFiberPower.lift C.branchMap m (C.stratum (Finset.univ.map a)).subschemeι
    (fun k ↦ IdealSheafData.inclusion (C.comp_le_stratum_map a k) ≫ C.ιSub (a k))
    (fun _ ↦ by simp) (C.stratumToDistinctFiberPower_disj a)

/-- `stratumToDistinctFiberPower` lies over the closed immersion of the stratum into `X`. -/
@[reassoc (attr := simp)] theorem stratumToDistinctFiberPower_toBase {m : ℕ} (a : Fin m ↪ C.ι) :
    C.stratumToDistinctFiberPower a ≫ distinctFiberPower.toBase C.branchMap m =
      (C.stratum (Finset.univ.map a)).subschemeι := distinctFiberPower.lift_toBase _ _ _ _ _ _

/-- The `k`-th branch projection of `stratumToDistinctFiberPower` is the inclusion into `a k`. -/
@[reassoc (attr := simp)] theorem stratumToDistinctFiberPower_proj {m : ℕ} (a : Fin m ↪ C.ι)
    (k : Fin m) : C.stratumToDistinctFiberPower a ≫ distinctFiberPower.proj C.branchMap m k =
      IdealSheafData.inclusion (C.comp_le_stratum_map a k) ≫
        Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) (a k) :=
  distinctFiberPower.lift_proj _ _ _ _ _ _ _

private lemma stratumToDistinctFiberPower_ι {m : ℕ} (a : Fin m ↪ C.ι) :
    C.stratumToDistinctFiberPower a ≫ distinctFiberPower.ι C.branchMap m =
      (C.stratumIsoTStr a).hom ≫
        C.stratumToFP a := by
  apply tensorPow.left_hom_ext
  · rw [Category.assoc, ← distinctFiberPower.toBase_def, C.stratumToDistinctFiberPower_toBase,
      Category.assoc, C.stratumToFP_hom,
      C.stratumIsoTStr_hom_subschemeι]
  · intro k
    simp only [Category.assoc, C.stratumToFP_π]
    rw [← Category.assoc (C.stratumIsoTStr a).hom, C.stratumIsoTStr_hom_inclusion a k,
      ← distinctFiberPower.proj_def]
    exact C.stratumToDistinctFiberPower_proj a k

instance isClosedImmersion_stratumToDistinctFiberPower {m : ℕ} (a : Fin m ↪ C.ι) :
    IsClosedImmersion (C.stratumToDistinctFiberPower a) := by
  have : IsClosedImmersion (C.stratumToDistinctFiberPower a ≫
      distinctFiberPower.toBase C.branchMap m) := by
    rw [C.stratumToDistinctFiberPower_toBase]
    infer_instance
  exact IsClosedImmersion.of_comp _ (distinctFiberPower.toBase C.branchMap m)

instance isOpenImmersion_stratumToDistinctFiberPower {m : ℕ} (a : Fin m ↪ C.ι) :
    IsOpenImmersion (C.stratumToDistinctFiberPower a) := by
  have hr : Set.range (C.stratumToFP a) ⊆ Set.range (C.tupleOpen a).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact C.stratumToFP_mem_tupleOpen a y
  let h := IsOpenImmersion.lift (C.tupleOpen a).ι (C.stratumToFP a) hr
  have hfac : h ≫ (C.tupleOpen a).ι = C.stratumToFP a := IsOpenImmersion.lift_fac _ _ hr
  have : IsIso h := ⟨⟨C.tupleOpenToStratum a,
    by rw [← cancel_mono (C.tStr a).subschemeι, Category.assoc, C.tupleOpenToStratum_subschemeι,
      ← Category.assoc, hfac, C.stratumToFP_hom, Category.id_comp],
    by rw [← cancel_mono (C.tupleOpen a).ι, Category.assoc, hfac,
      C.tupleOpenToStratum_comp_stratumToFP, Category.id_comp]⟩⟩
  have : IsOpenImmersion (C.stratumToDistinctFiberPower a ≫ distinctFiberPower.ι C.branchMap m) :=
    by rw [C.stratumToDistinctFiberPower_ι, ← hfac]; infer_instance
  exact IsOpenImmersion.of_comp _ (distinctFiberPower.ι C.branchMap m)

private lemma disjoint_range_stratumToDistinctFiberPower {m : ℕ} :
    Pairwise (Function.onFun Disjoint fun a : Fin m ↪ C.ι ↦
      Set.range (C.stratumToDistinctFiberPower a)) := fun a b hab ↦
  Set.disjoint_iff.mpr fun _ ⟨⟨ya, hya⟩, ⟨yb, hyb⟩⟩ ↦ hab <| Function.Embedding.ext fun k ↦ by
    have hk := congrArg (distinctFiberPower.proj C.branchMap m k) (hya.trans hyb.symm)
    rw [← Scheme.Hom.comp_apply, C.stratumToDistinctFiberPower_proj,
      ← Scheme.Hom.comp_apply, C.stratumToDistinctFiberPower_proj] at hk
    simpa only [Scheme.Hom.comp_apply, sigmaIndex_ι] using
      congrArg (sigmaIndex fun j : C.ι ↦ (C.comp j).subscheme) hk

private lemma surjective_sigmaDesc_stratumToDistinctFiberPower (m : ℕ) :
    Surjective (Sigma.desc (C.stratumToDistinctFiberPower (m := m))) := ⟨fun x ↦ by
  let fam : (Fin m ↪ C.ι) → Scheme.{u} := fun a ↦ (C.stratum (Finset.univ.map a)).subscheme
  let f_idx : Fin m → C.ι := fun k ↦
    sigmaIndex (fun j : C.ι ↦ (C.comp j).subscheme) (distinctFiberPower.proj C.branchMap m k x)
  have hmem : distinctFiberPower.ι C.branchMap m x ∈ C.tupleOpen f_idx :=
    (C.mem_tupleOpen_iff f_idx _).mpr fun k ↦ by
      rw [← sigmaIndex_fiber (fun j : C.ι ↦ (C.comp j).subscheme) (f_idx k), Set.mem_preimage,
        Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, ← distinctFiberPower.proj_def]
  let a : Fin m ↪ C.ι := ⟨f_idx, (C.mem_distinctOpens_of_mem_tupleOpen f_idx hmem).mp
    (distinctFiberPower.ι_mem_distinctFiberPowerOpens C.branchMap m x)⟩
  let z : (C.tupleOpen a).toScheme := ⟨distinctFiberPower.ι C.branchMap m x, hmem⟩
  refine ⟨Sigma.ι fam a ((C.stratumIsoTStr a).inv (C.tupleOpenToStratum a z)),
    (distinctFiberPower.ι C.branchMap m).isOpenEmbedding.injective ?_⟩
  have hcomp : (Sigma.ι fam a ≫ Sigma.desc (C.stratumToDistinctFiberPower (m := m))) ≫
      distinctFiberPower.ι C.branchMap m =
      (C.stratumIsoTStr a).hom ≫
        C.stratumToFP a := by rw [Sigma.ι_comp_desc, C.stratumToDistinctFiberPower_ι]
  have hfac : C.tupleOpenToStratum a ≫ (C.stratumIsoTStr a).inv ≫ Sigma.ι fam a ≫
      Sigma.desc (C.stratumToDistinctFiberPower (m := m)) ≫ distinctFiberPower.ι C.branchMap m =
      (C.tupleOpen a).ι := by
    rw [← Category.assoc (Sigma.ι fam a), hcomp, Iso.inv_hom_id_assoc,
      C.tupleOpenToStratum_comp_stratumToFP]
  have hz := congrArg (fun k : (C.tupleOpen a).toScheme ⟶
      (tensorPow (Over.mk C.branchMap) m).left ↦ k z) hfac
  simp only [Scheme.Hom.comp_apply] at hz
  exact hz.trans (by simp only [z, Scheme.Opens.ι_apply])⟩

/-- **Decomposition of ordered distinct branches of a strict normal crossings datum.** The scheme
`distinctFiberPower C.branchMap m` is canonically isomorphic over `X` to the disjoint union, over
all injections `a : Fin m ↪ C.ι`, of the intersections `C.stratum (Finset.univ.map a)`. -/
noncomputable def distinctFiberPowerIsoSigma (m : ℕ) :
    distinctFiberPower C.branchMap m ≅
      ∐ fun a : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map a)).subscheme :=
  let fam : (Fin m ↪ C.ι) → Scheme.{u} := fun a ↦ (C.stratum (Finset.univ.map a)).subscheme
  let φ := Sigma.desc (C.stratumToDistinctFiberPower (m := m))
  haveI : IsOpenImmersion φ := isOpenImmersion_sigmaDesc fam
    (C.stratumToDistinctFiberPower (m := m)) C.disjoint_range_stratumToDistinctFiberPower
  haveI : Surjective φ := C.surjective_sigmaDesc_stratumToDistinctFiberPower m
  haveI : IsIso φ := (isIso_iff_isOpenImmersion_and_surjective φ).mpr ⟨inferInstance, inferInstance⟩
  (asIso φ).symm

/-- The inverse on a summand is the canonical map from that stratum. -/
@[reassoc (attr := simp)] theorem sigmaι_distinctFiberPowerIsoSigma_inv (m : ℕ)
    (a : Fin m ↪ C.ι) :
    Sigma.ι (fun b : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map b)).subscheme) a ≫
        (C.distinctFiberPowerIsoSigma m).inv = C.stratumToDistinctFiberPower a := by
  simp [distinctFiberPowerIsoSigma]

/-- On each summand `a`, `distinctFiberPowerIsoSigma.inv` maps to `X` as the closed immersion of
the corresponding stratum. -/
@[reassoc] theorem sigmaι_distinctFiberPowerIsoSigma_inv_toBase (m : ℕ)
    (a : Fin m ↪ C.ι) :
    Sigma.ι (fun b : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map b)).subscheme) a ≫
        (C.distinctFiberPowerIsoSigma m).inv ≫ distinctFiberPower.toBase C.branchMap m =
      (C.stratum (Finset.univ.map a)).subschemeι := by simp

/-- On each summand `a`, the `k`-th branch projection of `distinctFiberPowerIsoSigma.inv` is the
inclusion into the `a k`-th component. -/
@[reassoc] theorem sigmaι_distinctFiberPowerIsoSigma_inv_proj (m : ℕ)
    (a : Fin m ↪ C.ι) (k : Fin m) :
    Sigma.ι (fun b : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map b)).subscheme) a ≫
        (C.distinctFiberPowerIsoSigma m).inv ≫ distinctFiberPower.proj C.branchMap m k =
      IdealSheafData.inclusion (C.comp_le_stratum_map a k) ≫
        Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) (a k) := by
  simp

end Decomposition

section Transverse

variable {C} {f : X ⟶ S}

private lemma isoSigma_inv_comp_toBase_comp (m : ℕ) :
    (C.distinctFiberPowerIsoSigma m).inv ≫ distinctFiberPower.toBase C.branchMap m ≫ f =
      Sigma.desc fun a : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map a)).subschemeι ≫ f :=
  Sigma.hom_ext _ _ fun a ↦ by simp

private lemma isIso_subschemeι_zero (a : Fin 0 ↪ C.ι) :
    IsIso (C.stratum (Finset.univ.map a)).subschemeι := by
  have hmap : Finset.univ.map a = ∅ := by simp
  rw [hmap, stratum_empty]; infer_instance

/-- For a relatively transverse datum over a smooth base morphism,
`distinctFiberPower C.branchMap m` is smooth over `S`. -/
theorem IsRelativeTransverse.smooth_distinctFiberPower (hC : C.IsRelativeTransverse f) [Smooth f]
    (m : ℕ) : Smooth (distinctFiberPower.toBase C.branchMap m ≫ f) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth (C.distinctFiberPowerIsoSigma m).inv,
    C.isoSigma_inv_comp_toBase_comp m]
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) fun a ↦ ?_
  cases m with
  | zero =>
    have := C.isIso_subschemeι_zero a
    exact MorphismProperty.comp_mem @Smooth _ _ (inferInstance : Smooth _) ‹Smooth f›
  | succ m => exact hC.smooth_stratum (Finset.univ.map_nonempty.mpr ⟨0, Finset.mem_univ _⟩)

/-- For a relatively transverse datum on a scheme smooth of relative dimension `n` over `S`,
`distinctFiberPower C.branchMap m` is smooth of relative dimension `n - m` over `S` for all `m`. -/
theorem IsRelativeTransverse.smoothOfRelativeDimension_distinctFiberPower
    (hC : C.IsRelativeTransverse f) (n m : ℕ) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension (n - m) (distinctFiberPower.toBase C.branchMap m ≫ f) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (n - m))
    (C.distinctFiberPowerIsoSigma m).inv, C.isoSigma_inv_comp_toBase_comp m]
  refine IsZariskiLocalAtSource.sigmaDesc (P := @SmoothOfRelativeDimension.{u} (n - m)) fun a ↦ ?_
  cases m with
  | zero =>
    have := C.isIso_subschemeι_zero a
    rw [Nat.sub_zero]; simpa only [zero_add] using (inferInstance :
      SmoothOfRelativeDimension (0 + n) ((C.stratum (Finset.univ.map a)).subschemeι ≫ f))
  | succ m =>
    have hcard : (Finset.univ.map a).card = m + 1 := by rw [Finset.card_map, Finset.card_fin]
    have hJ := (isRelativeTransverse_iff_of_smoothOfRelativeDimension n).mp hC
      (Finset.univ.map a) (Finset.univ.map_nonempty.mpr ⟨0, Finset.mem_univ _⟩)
    choose U d hyU hd hdim using hJ.2
    have hcov : ⨆ y, (C.stratum (Finset.univ.map a)).subschemeι ⁻¹ᵁ U y = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩
    exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension (n - (m + 1)))
      _ hcov).mpr fun y ↦ (by have := hdim y; rw [hcard] at this; omega : d y = n - (m + 1)) ▸ hd y

/-- For a relatively transverse datum on a scheme smooth of relative dimension `n` over `S`,
`distinctFiberPower C.branchMap m` is empty for `m > n`. -/
theorem IsRelativeTransverse.isEmpty_distinctFiberPower (hC : C.IsRelativeTransverse f)
    (n m : ℕ) [SmoothOfRelativeDimension n f] (hm : n < m) :
    IsEmpty (distinctFiberPower C.branchMap m) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨a, y, -⟩ := sigmaι_jointly_surjective _ ((C.distinctFiberPowerIsoSigma m).hom x)
  have hcard : (Finset.univ.map a).card = m := by rw [Finset.card_map, Finset.card_fin]
  have hne : (Finset.univ.map a).Nonempty := by rw [← Finset.card_pos, hcard]; omega
  obtain ⟨_, d, -, -, hdim⟩ :=
    ((isRelativeTransverse_iff_of_smoothOfRelativeDimension n).mp hC _ hne).2 y
  omega

end Transverse

section BaseChange

variable {X' : Scheme.{u}} (g : X' ⟶ X)

/-- The branch scheme of the pulled-back datum, with its maps to the original branch scheme
and the new base, is a pullback. -/
theorem isPullback_comap_branchMap :
    IsPullback
      (Sigma.desc fun i : C.ι ↦
        IdealSheafData.subschemeMap ((C.comp i).comap g) (C.comp i) g
          ((C.comp i).le_map_comap g) ≫ Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i)
      (C.comap g).branchMap C.branchMap g :=
  IsUniversalColimit.isPullback_of_isColimit_right
    (FinitaryPreExtensive.isUniversal_finiteCoproducts
      (coproductIsCoproduct (fun i : C.ι ↦ (C.comp i).subscheme)))
    (fun i ↦ (C.comp i).subschemeι) C.branchMap g _ _
    (fun i ↦ ((C.comp i).isPullback_comap_subschemeι g).flip)
    (coproductIsCoproduct (fun i : C.ι ↦ ((C.comp i).comap g).subscheme)) C.sigmaι_branchMap

/-- **Base change of the branch scheme.** For any morphism `g : X' ⟶ X`, the branch scheme of
`C.comap g` is canonically isomorphic over `X'` to `C.branches ×_X X'`. -/
noncomputable def branchesBaseChangeIso :
    (C.comap g).branches ≅ pullback C.branchMap g :=
  (C.isPullback_comap_branchMap g).isoPullback

/-- The second projection of `branchesBaseChangeIso` is the branch map of `C.comap g`. -/
@[reassoc (attr := simp)] theorem branchesBaseChangeIso_hom_snd :
    (C.branchesBaseChangeIso g).hom ≫ pullback.snd C.branchMap g = (C.comap g).branchMap :=
  (C.isPullback_comap_branchMap g).isoPullback_hom_snd

/-- On each summand the first projection is the induced map followed by inclusion. -/
@[reassoc (attr := simp)] theorem sigmaι_branchesBaseChangeIso_hom_fst (i : C.ι) :
    Sigma.ι (fun j : (C.comap g).ι ↦ ((C.comap g).comp j).subscheme) i ≫
        (C.branchesBaseChangeIso g).hom ≫ pullback.fst C.branchMap g =
      IdealSheafData.subschemeMap ((C.comp i).comap g) (C.comp i) g
          ((C.comp i).le_map_comap g) ≫
        Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i := by
  rw [branchesBaseChangeIso, IsPullback.isoPullback_hom_fst, Sigma.ι_comp_desc]

/-- The inverse of `branchesBaseChangeIso` lies over `X'`. -/
@[reassoc (attr := simp)] theorem branchesBaseChangeIso_inv_branchMap :
    (C.branchesBaseChangeIso g).inv ≫ (C.comap g).branchMap = pullback.snd C.branchMap g := by
  rw [← C.branchesBaseChangeIso_hom_snd g, Iso.inv_hom_id_assoc]

/-- **Base change of ordered distinct branch schemes.** For any morphism `g : X' ⟶ X`,
`distinctFiberPower (C.comap g).branchMap m` is canonically isomorphic over `X'` to the pullback
of `distinctFiberPower C.branchMap m` along `g`. This covers étale base change on `X` and
arbitrary extensions of the base field. -/
noncomputable def distinctFiberPowerBaseChangeIso (m : ℕ) :
    distinctFiberPower (C.comap g).branchMap m ≅
      pullback (distinctFiberPower.toBase C.branchMap m) g :=
  distinctFiberPower.congrIso (C.comap g).branchMap (C.branchesBaseChangeIso g)
      (C.branchesBaseChangeIso_hom_snd g) m ≪≫
    distinctFiberPower.baseChangeIso C.branchMap g m

/-- The second projection of `distinctFiberPowerBaseChangeIso` is the structure map to `X'`. -/
@[reassoc (attr := simp)] theorem distinctFiberPowerBaseChangeIso_hom_snd (m : ℕ) :
    (C.distinctFiberPowerBaseChangeIso g m).hom ≫
        pullback.snd (distinctFiberPower.toBase C.branchMap m) g =
      distinctFiberPower.toBase (C.comap g).branchMap m := by
  simp [distinctFiberPowerBaseChangeIso]

/-- Each coordinate of `distinctFiberPowerBaseChangeIso.hom ≫ pullback.fst` matches
`proj ≫ branchesBaseChangeIso.hom ≫ pullback.fst`. -/
@[reassoc (attr := simp)] theorem distinctFiberPowerBaseChangeIso_hom_fst_proj (m : ℕ) (k : Fin m) :
    (C.distinctFiberPowerBaseChangeIso g m).hom ≫
        pullback.fst (distinctFiberPower.toBase C.branchMap m) g ≫
        distinctFiberPower.proj C.branchMap m k =
      distinctFiberPower.proj (C.comap g).branchMap m k ≫
        (C.branchesBaseChangeIso g).hom ≫ pullback.fst C.branchMap g := by
  simp [distinctFiberPowerBaseChangeIso]

/-- The inverse of `distinctFiberPowerBaseChangeIso` lies over `X'`. -/
@[reassoc (attr := simp)] theorem distinctFiberPowerBaseChangeIso_inv_toBase (m : ℕ) :
    (C.distinctFiberPowerBaseChangeIso g m).inv ≫
        distinctFiberPower.toBase (C.comap g).branchMap m =
      pullback.snd (distinctFiberPower.toBase C.branchMap m) g := by
  simp [distinctFiberPowerBaseChangeIso]

/-- The inverse comparison at each coordinate lifts the original coordinate to the base change
of the branch scheme and then identifies it with a branch of the pulled-back datum. -/
@[reassoc (attr := simp)] theorem distinctFiberPowerBaseChangeIso_inv_proj (m : ℕ) (k : Fin m) :
    (C.distinctFiberPowerBaseChangeIso g m).inv ≫
        distinctFiberPower.proj (C.comap g).branchMap m k =
      pullback.lift
          (pullback.fst (distinctFiberPower.toBase C.branchMap m) g ≫
            distinctFiberPower.proj C.branchMap m k)
          (pullback.snd (distinctFiberPower.toBase C.branchMap m) g)
          (by rw [Category.assoc, distinctFiberPower.proj_comp, pullback.condition]) ≫
        (C.branchesBaseChangeIso g).inv := by
  simp [distinctFiberPowerBaseChangeIso]

/-- Base change of ordered distinct branches commutes with reindexing along embeddings. -/
@[reassoc (attr := simp)] theorem mapEmb_distinctFiberPowerBaseChangeIso_hom {k m : ℕ}
    (a : Fin k ↪ Fin m) :
    distinctFiberPower.mapEmb (C.comap g).branchMap a ≫
        (C.distinctFiberPowerBaseChangeIso g k).hom =
      (C.distinctFiberPowerBaseChangeIso g m).hom ≫
        pullback.map (distinctFiberPower.toBase C.branchMap m) g
          (distinctFiberPower.toBase C.branchMap k) g
          (distinctFiberPower.mapEmb C.branchMap a) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  simp [distinctFiberPowerBaseChangeIso]

/-- `distinctFiberPowerBaseChangeIso` commutes with `forgetLast`. -/
@[reassoc (attr := simp)] theorem forgetLast_distinctFiberPowerBaseChangeIso_hom (m : ℕ) :
    distinctFiberPower.forgetLast (C.comap g).branchMap m ≫
        (C.distinctFiberPowerBaseChangeIso g m).hom =
      (C.distinctFiberPowerBaseChangeIso g (m + 1)).hom ≫
        pullback.map (distinctFiberPower.toBase C.branchMap (m + 1)) g
          (distinctFiberPower.toBase C.branchMap m) g
          (distinctFiberPower.forgetLast C.branchMap m) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  simpa only [distinctFiberPower.forgetLast_def] using
    C.mapEmb_distinctFiberPowerBaseChangeIso_hom g (k := m) Fin.castSuccEmb

@[reassoc]
private theorem stratum_subschemeMap_inclusion_comp {m : ℕ} (a : Fin m ↪ C.ι) (k : Fin m) :
    IdealSheafData.inclusion ((C.comap g).comp_le_stratum_map a k) ≫
        IdealSheafData.subschemeMap ((C.comp (a k)).comap g) (C.comp (a k)) g
          ((C.comp (a k)).le_map_comap g) =
      IdealSheafData.subschemeMap ((C.comap g).stratum (Finset.univ.map a))
          (C.stratum (Finset.univ.map a)) g
          (by rw [SNCData.stratum_comap]; exact (C.stratum _).le_map_comap g) ≫
        IdealSheafData.inclusion (C.comp_le_stratum_map a k) := by
  rw [← cancel_mono (C.comp (a k)).subschemeι]
  simp

/-- On the summand indexed by `a`, the first projection of `distinctFiberPowerBaseChangeIso`
is the stratum's subscheme map followed by its inclusion into the original distinct fibre
power. -/
@[reassoc (attr := simp)]
theorem stratumToDistinctFiberPower_comap_distinctFiberPowerBaseChangeIso_hom_fst
    {m : ℕ} (a : Fin m ↪ C.ι) :
    (C.comap g).stratumToDistinctFiberPower a ≫
        (C.distinctFiberPowerBaseChangeIso g m).hom ≫
        pullback.fst (distinctFiberPower.toBase C.branchMap m) g =
      IdealSheafData.subschemeMap ((C.comap g).stratum (Finset.univ.map a))
          (C.stratum (Finset.univ.map a)) g
          (by rw [SNCData.stratum_comap]; exact (C.stratum _).le_map_comap g) ≫
        C.stratumToDistinctFiberPower a := by
  apply distinctFiberPower.hom_ext C.branchMap m
  · simp [pullback.condition]
  · intro k
    simp only [Category.assoc, distinctFiberPowerBaseChangeIso_hom_fst_proj,
      stratumToDistinctFiberPower_proj_assoc, stratumToDistinctFiberPower_proj]
    rw [C.sigmaι_branchesBaseChangeIso_hom_fst g (a k),
      C.stratum_subschemeMap_inclusion_comp_assoc g a k]

end BaseChange

/-- For the empty divisor, `distinctFiberPower C.branchMap m` is empty for every `m ≥ 1`. -/
theorem isEmpty_distinctFiberPower_of_isEmpty [IsEmpty C.ι] {m : ℕ} (hm : 0 < m) :
    IsEmpty (distinctFiberPower C.branchMap m) :=
  have : IsEmpty C.branches :=
    ⟨fun x ↦ isEmptyElim (sigmaIndex (fun j : C.ι ↦ (C.comp j).subscheme) x)⟩
  distinctFiberPower.isEmpty_of_isEmpty C.branchMap hm

/-- **Check for `D = V(xy) ⊂ 𝔸²_k`.** The ordered double-branch scheme has two points, and the
triple-branch scheme is empty. -/
theorem card_two_and_isEmpty_three_distinctFiberPower_coordHyperplaneSNCData
    (k : Type u) [Field k] :
    let C := AffineSpace.coordHyperplaneSNCData (Spec (.of k))
      (Finset.univ : Finset (ULift.{u} (Fin 2)))
    Nat.card (distinctFiberPower C.branchMap 2) = 2 ∧
      IsEmpty (distinctFiberPower C.branchMap 3) := by
  intro C
  have hT := AffineSpace.isRelativeTransverse_coordHyperplaneSNCData
    (Spec (.of k)) (Finset.univ : Finset (ULift.{u} (Fin 2)))
  have : SmoothOfRelativeDimension 2 (𝔸(ULift.{u} (Fin 2); Spec (.of k)) ↘ Spec (.of k)) :=
    AffineSpace.smoothOfRelativeDimension_of_card_eq _ (by simp)
  refine ⟨?_, hT.isEmpty_distinctFiberPower 2 3 (by decide)⟩
  have hpt : ∀ a : Fin 2 ↪ C.ι, Nat.card (C.stratum (Finset.univ.map a)).subscheme = 1 := fun a ↦ by
    have huniv : (Finset.univ.map a).map (Function.Embedding.subtype (· ∈ (Finset.univ : Finset _)))
        = Finset.univ := Finset.eq_univ_of_card _ (by simp)
    rw [AffineSpace.coordHyperplaneSNCData_stratum, huniv]
    let σ := {i : ULift.{u} (Fin 2) // i ∉ (Finset.univ : Finset _)}
    have : IsEmpty σ := ⟨fun x ↦ x.property (Finset.mem_univ _)⟩
    let e := AffineSpace.coordStratumIso (Spec (.of k)) (Finset.univ : Finset (ULift.{u} (Fin 2)))
      ≪≫ AffineSpace.SpecIso σ (.of k)
      ≪≫ Scheme.Spec.mapIso
        ((MvPolynomial.isEmptyAlgEquiv k σ).toRingEquiv.toCommRingCatIso.symm.op)
    have : Unique (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))) := PrimeSpectrum.instUnique
    rw [Nat.card_congr e.hom.homeomorph.toEquiv, Nat.card_unique]
  have : ∀ a : Fin 2 ↪ C.ι, Finite (C.stratum (Finset.univ.map a)).subscheme :=
    fun a ↦ Nat.finite_of_card_ne_zero (by rw [hpt a]; exact one_ne_zero)
  rw [Nat.card_congr (C.distinctFiberPowerIsoSigma 2).hom.homeomorph.toEquiv,
    Nat.card_congr (sigmaMk _).symm.toEquiv, Nat.card_sigma]
  simp only [hpt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  have hce : C.ι ≃ Fin 2 := (Equiv.subtypeUnivEquiv Finset.mem_univ).trans Equiv.ulift
  rw [Fintype.card_congr (Equiv.embeddingCongr (Equiv.refl (Fin 2)) hce),
    Fintype.card_embedding_eq, Fintype.card_fin]; decide

end AlgebraicGeometry.Scheme.SNCData
