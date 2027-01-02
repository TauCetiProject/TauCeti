/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.TotalCycle
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic

/-!
# The original loop class of an actual finite subdivision

The original path concatenation and homotopy boundary formulas identify the sum of actual
subpaths with the original path modulo singular boundaries. No homology-cardinality argument
or replacement loop class is used.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

namespace TauCeti.TopCat

variable {M : Type} [TopologicalSpace M]

/-- Two consecutive actual subpaths sum to the long subpath modulo native singular boundaries. -/
theorem pathChain_subpath_relation {x y : M} (γ : Path x y)
    (a b c : unitInterval) :
    TauCeti.pathChain ℤ (γ.subpath a b).toContinuousMap +
      TauCeti.pathChain ℤ (γ.subpath b c).toContinuousMap -
        TauCeti.pathChain ℤ (γ.subpath a c).toContinuousMap ∈
          TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M) := by
  have hh : Path.Homotopic ((γ.subpath a b).trans (γ.subpath b c)) (γ.subpath a c) :=
    Path.Homotopic.Quotient.eq.mp (by simp)
  obtain ⟨F⟩ := hh
  have h₁ := TauCeti.HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁
    (R := ℤ) (X := _root_.TopCat.of M) (γ.subpath a b) (γ.subpath b c)
  have h₂ := TauCeti.HurewiczOne.pathChain_sub_mem_boundaries₁_of_homotopy
    ℤ (X := _root_.TopCat.of M) F
  convert (TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M)).add_mem h₁ h₂ using 1
  abel

/-- The sum of a finite sequence of actual consecutive subpaths represents its long subpath. -/
theorem pathChain_sum_subpaths_mem_boundaries {x y : M} (γ : Path x y) (n : ℕ)
    (t : Fin (n + 1) → unitInterval) :
    (∑ i : Fin n, TauCeti.pathChain ℤ (γ.subpath (t i.castSucc) (t i.succ)).toContinuousMap) -
      TauCeti.pathChain ℤ (γ.subpath (t 0) (t (Fin.last n))).toContinuousMap ∈
        TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M) := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero, zero_sub]
    change -TauCeti.pathChain ℤ (X := _root_.TopCat.of M)
      (γ.subpath (t 0) (t 0)).toContinuousMap ∈
        TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M)
    rw [Path.subpath_self]
    exact (TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M)).neg_mem
      (TauCeti.HurewiczOne.pathChain_const_mem_boundaries₁ ℤ (X := _root_.TopCat.of M) (γ (t 0)))
  | succ n ih =>
    have h₁ := ih (fun j ↦ t j.castSucc)
    have h₂ := pathChain_subpath_relation γ (t 0) (t (Fin.last n).castSucc)
      (t (Fin.last (n + 1)))
    convert (TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M)).add_mem h₁ h₂ using 1
    rw [Fin.sum_univ_castSucc]
    have hf (i : Fin n) : i.castSucc.succ = i.succ.castSucc := by
      apply Fin.ext
      rfl
    simp only [Fin.castSucc_zero, Fin.succ_last]
    have hs : (∑ i : Fin n, TauCeti.pathChain ℤ (X := _root_.TopCat.of M)
        (γ.subpath (t i.castSucc.castSucc) (t i.castSucc.succ)).toContinuousMap) =
      ∑ i : Fin n, TauCeti.pathChain ℤ (X := _root_.TopCat.of M)
        (γ.subpath (t i.castSucc.castSucc) (t i.succ.castSucc)).toContinuousMap :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (fun j : Fin (n + 2) ↦
        TauCeti.pathChain ℤ (X := _root_.TopCat.of M)
          (γ.subpath (t i.castSucc.castSucc) (t j)).toContinuousMap) (hf i)
    erw [hs]
    abel_nf

namespace OpenCoverLoopSubdivision

variable {ι : Type} {U : ι → Opens (_root_.TopCat.of M)} {x : M} {γ : Path x x}
  (s : OpenCoverLoopSubdivision U γ)

/-- The finite sum of original subpaths differs from the original loop chain by a boundary. -/
theorem sum_subpaths_sub_loop_mem_boundaries :
    (∑ i : Fin s.n, TauCeti.pathChain ℤ
      (γ.subpath (s.t i.castSucc) (s.t i.succ)).toContinuousMap) -
        TauCeti.pathChain ℤ γ.toContinuousMap ∈
          TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M) := by
  have h := pathChain_sum_subpaths_mem_boundaries γ s.n s.t
  rw [s.initial, s.final] at h
  have hγ : (γ.subpath 0 1).toContinuousMap = γ.toContinuousMap := by
    ext t
    simp [Path.subpath_zero_one]
  rw [hγ] at h
  exact h

/-- The actual singular augmentation differs from the original loop chain by a boundary. -/
theorem singularAugmentation_sub_loop_mem_boundaries :
    (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 s.totalChain -
      TauCeti.pathChain ℤ γ.toContinuousMap ∈
        TauCeti.HurewiczOne.boundaries₁ ℤ (_root_.TopCat.of M) := by
  rw [s.singularAugmentation_totalChain]
  exact s.sum_subpaths_sub_loop_mem_boundaries

/-- The original total cycle pushed through the actual singular augmentation. -/
@[expose] def singularCycle : ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).cycles 1 :=
  HomologicalComplex.cyclesMap (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ))
    1 s.totalCycle

/-- Inclusion of the singular cycle reads the actual original augmentation chain. -/
theorem iCycles_singularCycle :
    ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).iCycles 1 s.singularCycle =
      (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 s.totalChain := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1)
      s.totalCycle
  simp only [ConcreteCategory.comp_apply] at h
  erw [s.iCycles_totalCycle] at h
  exact h

/-- The actual original loop chain, in the native singular cycle object. -/
@[expose] def loopCycle (γ : Path x x) :
    ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).cycles 1 :=
  HomologicalComplex.moduleCatCyclesMk _ (TauCeti.pathChain ℤ γ.toContinuousMap) 0
    ((ComplexShape.down ℕ).next_eq' rfl) (by
      rw [TauCeti.singularChains_d_pathChain]
      change TauCeti.pointChain ℤ (X := _root_.TopCat.of M) (γ 1) -
        TauCeti.pointChain ℤ (X := _root_.TopCat.of M) (γ 0) = 0
      rw [γ.target, γ.source, sub_self])

/-- The original loop cycle reads the original unsubdivided loop chain. -/
theorem iCycles_loopCycle :
    ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).iCycles 1 (loopCycle γ) =
      TauCeti.pathChain ℤ γ.toContinuousMap := by
  rw [loopCycle, HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- The actual singular augmentation represents the original unsubdivided loop homology class. -/
theorem singularCycle_homologyClass_eq_loop :
    ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1 s.singularCycle =
      ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1 (loopCycle γ) := by
  apply (HomologicalComplex.moduleCat_homologyπ_eq_iff
    ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M))
      ((ComplexShape.down ℕ).prev_eq' rfl) _ _).2
  obtain ⟨z, hz⟩ := s.singularAugmentation_sub_loop_mem_boundaries
  refine ⟨z, ?_⟩
  rw [s.iCycles_singularCycle, iCycles_loopCycle]
  exact hz

/-- The original total cycle pushed through the actual nerve augmentation. -/
@[expose] def nerveCycle : ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).cycles 1 :=
  HomologicalComplex.cyclesMap (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ))
    1 s.totalCycle

/-- Inclusion of the actual nerve cycle is the finite ordered edge chain. -/
theorem iCycles_nerveCycle :
    ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).iCycles 1 s.nerveCycle =
      ∑ i : Fin s.n, (openCoverNerve U).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (openCoverNerveTuple U (s.cechEdge i)) 1 := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1)
      s.totalCycle
  simp only [ConcreteCategory.comp_apply] at h
  erw [s.iCycles_totalCycle] at h
  exact h.trans s.nerveAugmentation_totalChain

/-- Both actual augmentations identify the actual nerve cycle with the original loop class. -/
theorem nerveCycle_homologyClass_eq_loop (hX : ⋃ i, (U i : Set M) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) :
    (singularHomologyIsoOpenCoverNerveHomology (X := _root_.TopCat.of M)
        U (ModuleCat.of ℤ ℤ) hX hU 1).inv
      (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 1 s.nerveCycle) =
        ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1 (loopCycle γ) := by
  let H := singularHomologyIsoOpenCoverNerveHomology (X := _root_.TopCat.of M)
    U (ModuleCat.of ℤ ℤ) hX hU 1
  let z := (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).homologyπ 1 s.totalCycle
  have hs : HomologicalComplex.homologyMap
      (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1 z =
        ((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1 s.singularCycle := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1) s.totalCycle
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  have hn : HomologicalComplex.homologyMap
      (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1 z =
        ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 1 s.nerveCycle := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1) s.totalCycle
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  have h := ConcreteCategory.congr_hom
    (homologyMap_comp_singularHomologyIsoOpenCoverNerveHomology_hom
      U (ModuleCat.of ℤ ℤ) hX hU 1) z
  change H.hom (HomologicalComplex.homologyMap
    (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1 z) =
      HomologicalComplex.homologyMap
        (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)) 1 z at h
  rw [hs, hn] at h
  change H.inv _ = _
  rw [← h]
  erw [Iso.hom_inv_id_apply]
  exact s.singularCycle_homologyClass_eq_loop

end OpenCoverLoopSubdivision

end TauCeti.TopCat
