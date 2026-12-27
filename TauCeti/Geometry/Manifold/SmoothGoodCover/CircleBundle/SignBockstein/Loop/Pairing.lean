/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Loop.Homology

/-!
# The original marked class on the original loop

The actual finite subdivision cycle is read by both native augmentations. Its singular image
is the original unsubdivided loop class, and its nerve image is the actual finite edge chain.
The original marked class therefore evaluates to its original ordered local deck bits.
-/

public noncomputable section

open CategoryTheory TopologicalSpace
open scoped Simplicial

namespace TauCeti.TopCat

variable {M : Type} [TopologicalSpace M] {ι : Type}
  {U : ι → Opens (_root_.TopCat.of M)} {x : M} {γ : Path x x}

/-- The ordered indices of an actual overlap edge are the original subdivision indices. -/
theorem OpenCoverLoopSubdivision.nerveTuple_cechEdge_val
    (s : OpenCoverLoopSubdivision U γ) (i : Fin s.n) :
    (openCoverNerveTuple U (s.cechEdge i)).val = ![s.index i.castSucc, s.index i.succ] := by
  change (openCoverNerveTuple U
    ((openCoverCechTupleInclusion U ![s.index i.castSucc, s.index i.succ]).hom _)).val = _
  erw [openCoverNerveTuple_openCoverCechTupleInclusion]

end TauCeti.TopCat

namespace TauCeti.SignLine

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  (C : SmoothGoodCover IM (M := M)) (f : C.Index → E)
  (hf : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (f i)).source)
  {x : M} (γ : Path x x) (s : TopCat.OpenCoverLoopSubdivision C.openSet γ)

/-- The original marked singular class on the original loop reads its actual finite nerve chain. -/
theorem goodCoverDeckClass_kronecker_loop_chain :
    (_root_.TopCat.of M).singularKronecker ℤ 1 (goodCoverDeckClass IM hq C f hf)
      (((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1
        (TopCat.OpenCoverLoopSubdivision.loopCycle γ)) =
      deckNerveOne hq C.openSet f hf (fun _ a ↦ C.isPreconnected_pi_openSet a)
        (∑ i : Fin s.n, (TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).ιChainComplex
          (R := ModuleCat.of ℤ ℤ)
          (TopCat.openCoverNerveTuple (X := _root_.TopCat.of M) C.openSet (s.cechEdge i)) 1) := by
  have h := goodCoverDeckClass_kronecker_nerve_cycle
    (hq := hq) (IM := IM) (C := C) (f := f) (hf := hf) (z := s.nerveCycle)
  rw [s.nerveCycle_homologyClass_eq_loop C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a)] at h
  rw [s.iCycles_nerveCycle] at h
  exact h

/-- The actual marked cochain reads the original deck bit at each subdivision junction. -/
theorem deckNerveOne_subdivision_edge (i : Fin s.n) :
    deckNerveOne hq C.openSet f hf (fun _ a ↦ C.isPreconnected_pi_openSet a)
      ((TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).ιChainComplex
        (R := ModuleCat.of ℤ ℤ)
        (TopCat.openCoverNerveTuple (X := _root_.TopCat.of M) C.openSet (s.cechEdge i)) 1) =
      ULift.up (deckBit hq (f (s.index i.castSucc)) (f (s.index i.succ)) (γ (s.t i.succ))) := by
  let σ := TopCat.openCoverNerveTuple (X := _root_.TopCat.of M) C.openSet (s.cechEdge i)
  have h₀ : σ.val 0 = s.index i.castSucc := by
    dsimp only [σ]
    rw [s.nerveTuple_cechEdge_val]
    rfl
  have h₁ : σ.val 1 = s.index i.succ := by
    dsimp only [σ]
    rw [s.nerveTuple_cechEdge_val]
    rfl
  have hx : γ (s.t i.succ) ∈
      (∏ᶜ fun j ↦ C.openSet (σ.val j) : Opens (_root_.TopCat.of M)) := by
    apply (congrArg (fun A : Set M ↦ γ (s.t i.succ) ∈ A)
      (TopCat.coe_piObj_eq_openCoverTupleIntersection
        (X := _root_.TopCat.of M) C.openSet σ.val)).mpr
    apply (TopCat.mem_openCoverTupleIntersection
      (X := _root_.TopCat.of M) C.openSet σ.val (γ (s.t i.succ))).2
    intro j
    fin_cases j
    · exact h₀.symm ▸ s.subordinate i (Set.mem_range.mpr
        ⟨1, (γ.subpath (s.t i.castSucc) (s.t i.succ)).target⟩)
    · exact h₁.symm ▸ s.vertex i.succ
  have h := deckNerveOne_unit_edge hq C.openSet f hf
    (fun _ a ↦ C.isPreconnected_pi_openSet a) σ ⟨γ (s.t i.succ), hx⟩
  rw [h₀, h₁] at h
  exact h

/-- The original marked class on the original loop is the sum of its original local deck bits. -/
theorem goodCoverDeckClass_kronecker_loop_bits :
    (_root_.TopCat.of M).singularKronecker ℤ 1 (goodCoverDeckClass IM hq C f hf)
      (((TauCeti.singularChains ℤ).obj (_root_.TopCat.of M)).homologyπ 1
        (TopCat.OpenCoverLoopSubdivision.loopCycle γ)) =
      ∑ i : Fin s.n,
        ULift.up (deckBit hq (f (s.index i.castSucc)) (f (s.index i.succ)) (γ (s.t i.succ))) := by
  rw [goodCoverDeckClass_kronecker_loop_chain (hq := hq) (IM := IM) (C := C)
    (f := f) (hf := hf) (γ := γ) (s := s), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    deckNerveOne_subdivision_edge (hq := hq) (IM := IM) (C := C)
      (f := f) (hf := hf) (γ := γ) (s := s) i

end TauCeti.SignLine
