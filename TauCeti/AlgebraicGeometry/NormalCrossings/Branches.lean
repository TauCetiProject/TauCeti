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
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Ordered branches of strict normal crossings data

For a strict normal crossings datum `C : X.SNCData`, define its *branch scheme*
`C.branches = ∐ i, (C.comp i).subscheme` with the finite unramified projection `C.branchMap`.

The ordered distinct `m`-th fibre power `distinctFiberPower C.branchMap m` decomposes canonically
as the disjoint union, over all injections `a : Fin m ↪ C.ι`, of the intersections
`(C.stratum (Finset.univ.map a)).subscheme` (`C.distinctFiberPowerIsoSigma`). When `C` is
relatively transverse along a morphism `f : X ⟶ S` smooth of relative dimension `n`, this scheme
is smooth of relative dimension `n - m` over `S` for `m ≤ n`, and empty for `m > n`.

The file closes with the empty-divisor check (`isEmpty_distinctFiberPower_of_isEmpty`) and the
coordinate-axes check `V(xy) ⊂ 𝔸²_k` (`card_distinctFiberPower_coordAxes_two`).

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

/-- Each component `C.comp (a k)` lies in the stratum indexed by the image of `a`. -/
lemma comp_le_stratum_map {m : ℕ} (a : Fin m ↪ C.ι) (k : Fin m) :
    C.comp (a k) ≤ C.stratum (Finset.univ.map a) :=
  stratum_def C _ ▸ le_biSup C.comp (Finset.mem_map_of_mem a (Finset.mem_univ k))

section Decomposition

private noncomputable abbrev ιSub (i : C.ι) : (C.comp i).subscheme ⟶ C.branches :=
  Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i

private abbrev tStr {m : ℕ} (a : Fin m → C.ι) : X.IdealSheafData := ⨆ k : Fin m, C.comp (a k)

private lemma tStr_eq_stratum_map {m : ℕ} (a : Fin m ↪ C.ι) :
    C.tStr a = C.stratum (Finset.univ.map a) := by
  refine le_antisymm (iSup_le fun k ↦ C.comp_le_stratum_map a k) ?_
  rw [stratum_def, iSup₂_le_iff]
  rintro i hi; obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
  exact le_iSup (fun j ↦ C.comp (a j)) k

private lemma eqToHom_comp_inclusion {m : ℕ} (a : Fin m ↪ C.ι) (k : Fin m) :
    eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm) ≫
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

private lemma stratumToFP_hom {m : ℕ} (a : Fin m → C.ι) :
    C.stratumToFP a ≫ (tensorPow (Over.mk C.branchMap) m).hom = (C.tStr a).subschemeι :=
  Over.w (tensorPow.lift m (C.tupleLiftCoords a))

private lemma stratumToFP_π {m : ℕ} (a : Fin m → C.ι) (k : Fin m) :
    C.stratumToFP a ≫ (tensorPow.π (Over.mk C.branchMap) m k).left =
      IdealSheafData.inclusion (le_iSup (fun j ↦ C.comp (a j)) k) ≫ C.ιSub (a k) :=
  congrArg CommaMorphism.left (tensorPow.lift_comp_π m (C.tupleLiftCoords a) k)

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
    (by rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩) k

private lemma lift_tupleOpen_π_subschemeι {m : ℕ} (a : Fin m → C.ι) (k : Fin m) :
    IsOpenImmersion.lift (C.ιSub (a k)) _ (C.range_tupleOpen_π a k) ≫ (C.comp (a k)).subschemeι =
      (C.tupleOpen a).ι ≫ (tensorPow (Over.mk C.branchMap) m).hom := by
  have h := congrArg (· ≫ C.branchMap)
    (IsOpenImmersion.lift_fac (C.ιSub (a k)) _ (C.range_tupleOpen_π a k))
  rw [Category.assoc] at h
  have hw : (tensorPow.π (Over.mk C.branchMap) m k).left ≫ C.branchMap =
      (tensorPow (Over.mk C.branchMap) m).hom := Over.w (tensorPow.π (Over.mk C.branchMap) m k)
  exact (congrArg (_ ≫ ·) (C.sigmaι_branchMap (a k))).symm.trans
    (h.trans (by rw [Category.assoc, hw]))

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
  let g := (C.tupleOpen a).ι ≫ (tensorPow (Over.mk C.branchMap) m).hom
  let lhs : Over.mk g ⟶ tensorPow (Over.mk C.branchMap) m :=
    Over.homMk (C.tupleOpenToStratum a ≫ C.stratumToFP a) (by
      rw [Category.assoc, C.stratumToFP_hom, C.tupleOpenToStratum_subschemeι]; rfl)
  let rhs : Over.mk g ⟶ tensorPow (Over.mk C.branchMap) m := Over.homMk (C.tupleOpen a).ι
  exact congrArg CommaMorphism.left (tensorPow.hom_ext m lhs rhs fun k ↦ by
    apply Over.OverMorphism.ext
    have heq : C.tupleOpenToStratum a ≫ IdealSheafData.inclusion (le_iSup (fun j ↦ C.comp (a j)) k)
        = IsOpenImmersion.lift (C.ιSub (a k)) _ (C.range_tupleOpen_π a k) := by
      rw [← cancel_mono (C.comp (a k)).subschemeι, Category.assoc,
        IdealSheafData.inclusion_subschemeι, C.tupleOpenToStratum_subschemeι,
        C.lift_tupleOpen_π_subschemeι a k]
    have h := congrArg (C.tupleOpenToStratum a ≫ ·) (C.stratumToFP_π a k)
    rw [← Category.assoc, ← Category.assoc, heq, IsOpenImmersion.lift_fac] at h; exact h)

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
      · simp [C.stratumToFP_π]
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

private lemma stratumToDistinctFiberPower_disj {m : ℕ} (a : Fin m ↪ C.ι)
    (t : (C.stratum (Finset.univ.map a)).subscheme) (i j : Fin m) (hij : i ≠ j) :
    pullback.lift (IdealSheafData.inclusion (C.comp_le_stratum_map a i) ≫ C.ιSub (a i))
      (IdealSheafData.inclusion (C.comp_le_stratum_map a j) ≫ C.ιSub (a j))
      (by simp) t ∉ Set.range (pullback.diagonal C.branchMap) := by
  let e := eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm)
  have hmem : C.stratumToFP a (e t) ∈ C.tupleOpen a :=
    (C.mem_tupleOpen_iff a _).mpr fun k ↦ by
      rw [← Scheme.Hom.comp_apply, C.stratumToFP_π]; exact ⟨_, rfl⟩
  have hfac : (e ≫ C.stratumToFP a) ≫ fiberPowerPairProj C.branchMap m i j =
      pullback.lift (IdealSheafData.inclusion (C.comp_le_stratum_map a i) ≫ C.ιSub (a i))
        (IdealSheafData.inclusion (C.comp_le_stratum_map a j) ≫ C.ιSub (a j)) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, fiberPowerPairProj_fst, C.stratumToFP_π,
        pullback.lift_fst, ← Category.assoc, C.eqToHom_comp_inclusion a i]
    · rw [Category.assoc, Category.assoc, fiberPowerPairProj_snd, C.stratumToFP_π,
        pullback.lift_snd, ← Category.assoc, C.eqToHom_comp_inclusion a j]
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
      eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm) ≫
        C.stratumToFP a := by
  let e := eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm)
  let lhs : Over.mk (C.stratum (Finset.univ.map a)).subschemeι ⟶
      tensorPow (Over.mk C.branchMap) m :=
    Over.homMk (C.stratumToDistinctFiberPower a ≫ distinctFiberPower.ι C.branchMap m)
      (by rw [Category.assoc, ← distinctFiberPower.toBase_def]
          exact C.stratumToDistinctFiberPower_toBase a)
  let rhs : Over.mk (C.stratum (Finset.univ.map a)).subschemeι ⟶
      tensorPow (Over.mk C.branchMap) m :=
    Over.homMk (e ≫ C.stratumToFP a)
      (by rw [Category.assoc, C.stratumToFP_hom]
          exact IdealSheafData.eqToHom_subschemeι (C.tStr_eq_stratum_map a).symm)
  exact congrArg CommaMorphism.left (tensorPow.hom_ext m lhs rhs fun k ↦ by
    apply Over.OverMorphism.ext; rw [Over.comp_left, Over.comp_left]
    simp only [lhs, rhs, Over.homMk_left, Category.assoc, C.stratumToFP_π]
    rw [← Category.assoc e, C.eqToHom_comp_inclusion a k, ← distinctFiberPower.proj_def]
    exact C.stratumToDistinctFiberPower_proj a k)

private instance isOpenImmersion_stratumToDistinctFiberPower {m : ℕ} (a : Fin m ↪ C.ι) :
    IsOpenImmersion (C.stratumToDistinctFiberPower a) := by
  have hr : Set.range (C.stratumToFP a) ⊆ Set.range (C.tupleOpen a).ι := by
    rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι, SetLike.mem_coe, C.mem_tupleOpen_iff]
    exact fun k ↦ by rw [← Scheme.Hom.comp_apply, C.stratumToFP_π]; exact ⟨_, rfl⟩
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
    (by rw [← SetLike.mem_coe, ← distinctFiberPower.range_ι]; exact ⟨x, rfl⟩)⟩
  let e := eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a))
  have he : e ≫ eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm) = 𝟙 _ :=
    by simp [e]
  let z : (C.tupleOpen a).toScheme := ⟨distinctFiberPower.ι C.branchMap m x, hmem⟩
  refine ⟨Sigma.ι fam a (e (C.tupleOpenToStratum a z)),
    (distinctFiberPower.ι C.branchMap m).isOpenEmbedding.injective ?_⟩
  have hcomp : (Sigma.ι fam a ≫ Sigma.desc (C.stratumToDistinctFiberPower (m := m))) ≫
      distinctFiberPower.ι C.branchMap m =
      eqToHom (congrArg IdealSheafData.subscheme (C.tStr_eq_stratum_map a).symm) ≫
        C.stratumToFP a := by rw [Sigma.ι_comp_desc, C.stratumToDistinctFiberPower_ι]
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, hcomp,
    ← Scheme.Hom.comp_apply, ← Category.assoc, he, Category.id_comp,
    ← Scheme.Hom.comp_apply, C.tupleOpenToStratum_comp_stratumToFP]; rfl⟩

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

/-- On each summand `a`, `distinctFiberPowerIsoSigma.inv` maps to `X` as the closed immersion of
the corresponding stratum. -/
@[reassoc (attr := simp)] theorem distinctFiberPowerIsoSigma_inv_comp_toBase (m : ℕ)
    (a : Fin m ↪ C.ι) :
    Sigma.ι (fun b : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map b)).subscheme) a ≫
        (C.distinctFiberPowerIsoSigma m).inv ≫ distinctFiberPower.toBase C.branchMap m =
      (C.stratum (Finset.univ.map a)).subschemeι := by simp [distinctFiberPowerIsoSigma]

/-- On each summand `a`, the `k`-th branch projection of `distinctFiberPowerIsoSigma.inv` is the
inclusion into the `a k`-th component. -/
@[reassoc (attr := simp)] theorem distinctFiberPowerIsoSigma_inv_comp_proj (m : ℕ)
    (a : Fin m ↪ C.ι) (k : Fin m) :
    Sigma.ι (fun b : Fin m ↪ C.ι ↦ (C.stratum (Finset.univ.map b)).subscheme) a ≫
        (C.distinctFiberPowerIsoSigma m).inv ≫ distinctFiberPower.proj C.branchMap m k =
      IdealSheafData.inclusion (C.comp_le_stratum_map a k) ≫
        Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) (a k) := by
  simp [distinctFiberPowerIsoSigma]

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
`distinctFiberPower C.branchMap m` is smooth of relative dimension `n - m` over `S` for `m ≤ n`. -/
theorem IsRelativeTransverse.smoothOfRelativeDimension_distinctFiberPower
    (hC : C.IsRelativeTransverse f) (n m : ℕ) [SmoothOfRelativeDimension n f] (hm : m ≤ n) :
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
      _ hcov).mpr fun y ↦ (by have := hdim y; omega : d y = n - (m + 1)) ▸ hd y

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

/-- For the empty divisor, `distinctFiberPower C.branchMap m` is empty for every `m ≥ 1`. -/
theorem isEmpty_distinctFiberPower_of_isEmpty [IsEmpty C.ι] {m : ℕ} (hm : 0 < m) :
    IsEmpty (distinctFiberPower C.branchMap m) :=
  ⟨fun x ↦ isEmptyElim ((sigmaIndex (fun j : C.ι ↦ (C.comp j).subscheme))
    (distinctFiberPower.proj C.branchMap m ⟨0, hm⟩ x))⟩

/-- **Check for `D = V(xy) ⊂ 𝔸²_k`.** The ordered double-branch scheme has two points, and the
triple-branch scheme is empty. -/
theorem card_distinctFiberPower_coordAxes_two (k : Type u) [Field k] :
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
    Fintype.card_embedding_eq, Fintype.card_fin]; rfl

end AlgebraicGeometry.Scheme.SNCData
