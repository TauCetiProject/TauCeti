/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic

/-!
# Loop classes in the singular resolution

For a quotient covering with contractible total space, the chain comparison
`IsQuotientCoveringMap.singularChainsRepCoinvariantsTensorIso` identifies the
Hurewicz class of a loop with the class of any lifted chain in coinvariants.
-/

public section

open CategoryTheory TauCeti TauCeti.HurewiczOne

universe u

/-- For a quotient cover with contractible total space, any chain projecting to the chain
of a loop represents its image in group homology after passage to coinvariants. -/
theorem IsQuotientCoveringMap.singularHomologyIsoGroupHomology_loopClass
    {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
    [ContractibleSpace E] (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k]
    {x : B} (γ : Path x x) (c : ((singularChains k).obj E).X 1)
    (hc : ((singularChains k).map p).f 1 c = pathChain k γ.toContinuousMap) :
    haveI := hG.toContinuousConstSMul
    haveI := hG.isCancelSMul
    let P := singularChainsResolution k E G
    let A := Rep.trivial k G k
    ∃ z : (P.complex.coinvariantsTensorObj A).cycles 1,
      (P.complex.coinvariantsTensorObj A).iCycles 1 z =
        Rep.coinvariantsTensorMk A (Rep.of (singularChainsRepresentation k E G 1)) 1 c ∧
      (hG.singularHomologyIsoGroupHomology k 1).hom
          (H₁AddEquivHomology k B (loopClass k γ)) =
        (groupHomologyIso A 1 P).inv ((P.complex.coinvariantsTensorObj A).homologyπ 1 z) := by
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  let e := hG.singularChainsRepCoinvariantsTensorIso k
  let K := (singularChains k).obj B
  let y := K.cyclesMk (pathChain k γ.toContinuousMap) 0 (ChainComplex.next_nat_succ 0)
    (pathChain_mem_cycles₁ k γ)
  have hy : (K.iCycles 1).hom y = pathChain k γ.toContinuousMap :=
    K.i_cyclesMk _ _ (ChainComplex.next_nat_succ 0) (pathChain_mem_cycles₁ k γ)
  refine ⟨HomologicalComplex.cyclesMap e.inv 1 y, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e.inv 1) y
    simp only [ModuleCat.comp_apply] at h
    refine h.trans ?_
    rw [hy, ← hc]
    have hm := hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk k 1 1 c
    rw [one_smul] at hm
    rw [← hm]
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.hom_inv_id 1) _
  · rw [H₁AddEquivHomology_loopClass γ y hy, hG.singularHomologyIsoGroupHomology_hom_eq]
    exact congrArg (fun t ↦ (groupHomologyIso (Rep.trivial k G k) 1
      (singularChainsResolution k E G)).inv t) (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality e.inv 1) y)
