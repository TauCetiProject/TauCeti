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
If the lifted chain has boundary `h • e - e`, the class of the loop goes to the class of the
`1`-cycle `h` (`IsQuotientCoveringMap.singularHomologyIsoGroupHomology_loopClass_eq_H1π`).

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section II.4, Proposition 4.1.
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

/-- **The comparison of a loop through a lifted chain.** Let `p : E ⟶ B` be the quotient covering
map of an action of `G`, with `E` contractible, and let `c` be a singular `1`-chain of `E` that
projects to the chain of a loop `γ` and has boundary `h • e - e`, for a point `e` of `E` and
`h : G`. Then the comparison of the homology of `B` with the group homology of `G` sends the class
of `γ` to the class of the `1`-cycle `h` with coefficient `1`. -/
theorem IsQuotientCoveringMap.singularHomologyIsoGroupHomology_loopClass_eq_H1π
    {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
    [ContractibleSpace E] (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k]
    {x : B} (γ : Path x x) {c : ((singularChains k).obj E).X 1}
    (hc : ((singularChains k).map p).f 1 c = pathChain k γ.toContinuousMap) {h : G} {e : E}
    (hd : ((singularChains k).obj E).d 1 0 c = pointChain k (h • e) - pointChain k e) :
    (hG.singularHomologyIsoGroupHomology k 1).hom (H₁AddEquivHomology k B (loopClass k γ)) =
      groupHomology.H1π (Rep.trivial k G k)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv (Finsupp.single h 1)) := by
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  obtain ⟨z, hz, hγ⟩ := hG.singularHomologyIsoGroupHomology_loopClass k γ c hc
  let P := singularChainsResolution k E G
  let e₀ : P.complex.X 0 := pointChain k e
  have he : (P.π.f 0).hom e₀ = (1 : k) := by
    rw [singularChainsResolution_π, singularChainsRepAugmentation_f_zero]
    exact singularAugmentRep_hom_pointChain k E G _
  -- `P.complex` is `singularChainsRep k E G` by definition (`singularChainsResolution_complex`).
  -- The type of `c` depends on it, so the lemmas on `singularChainsRep` are applied as terms.
  have hd₀ : (P.complex.d 1 0).hom c = (P.complex.X 0).ρ h e₀ - e₀ :=
    ((singularChainsRep_d_hom_apply k E G 1 0 c).trans hd).trans
      (congrArg (· - e₀) (singularChainsRepresentation_pointChain h _).symm)
  rw [hγ, TauCeti.groupHomology.cycles₁IsoOfIsTrivial_inv_single,
    ← Rep.groupHomologyIso_hom_H1π_single (Rep.trivial k G k) P (Rep.trivial_ρ_apply _ _) he hd₀ hz]
  exact (groupHomologyIso (Rep.trivial k G k) 1 P).hom_inv_id_apply _
