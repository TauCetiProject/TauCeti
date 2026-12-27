/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.SignChern

/-!
# A global section makes the actual marked deck class zero

The actual global section gives a locally constant gauge from each marked local section.
The negative of this gauge has the original ordered deck cocycle as its Čech coboundary.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SignLine

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {ι : Type} (U : ι → Opens (_root_.TopCat.of M)) (e : ι → E)
  (he : ∀ i, (U i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)
  (s : C(M, E)) (hs : ∀ x, q (s x) = x)

/-- The negative local deck change from a marked section to the actual global section. -/
def globalSectionGaugeComponent (a : Fin 1 → ι) :
    LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens (_root_.TopCat.of M))
      (ULift.{0} (ZMod 2)) where
  toFun x := ULift.up (-deckBit hq (e (a 0)) (s x) x)
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hx := (leOfHom (Pi.π (fun j ↦ U (a j)) 0)) x.property
    have hm : q (s x) ∈ (hq.isLocalHomeomorph.localInverseAt (e (a 0))).source := by
      rw [hs]
      exact he _ hx
    have h := Filter.Tendsto.eventually
      (s.continuous.comp continuous_subtypeVal).continuousAt
      (hq.eventually_deckChange_apply_eq (e := e (a 0)) hm)
    simp only [Function.comp_apply, hs] at h
    exact h.mono fun _ h ↦ congrArg
      (fun g : ℤˣ ↦ ULift.up (-additiveIntUnitsAddEquiv (Additive.ofMul g))) h

/-- The actual zero-cochain of the global-section gauge. -/
def globalSectionGaugeZero :
    ((cechComplexFunctor U).obj
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).X 0 :=
  (TauCeti.CategoryTheory.cechXIso U
      ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj 0).inv
    ((Concrete.productEquiv _).symm (globalSectionGaugeComponent hq U e he s hs))

/-- The product coordinates retain the same local gauge. -/
theorem globalSectionGaugeZero_component (a : Fin 1 → ι) :
    TopCat.cechLocallyConstantComponent U (ULift.{0} (ZMod 2)) a
        (globalSectionGaugeZero hq U e he s hs) =
      globalSectionGaugeComponent hq U e he s hs a := by
  erw [TopCat.cechLocallyConstantComponent_apply, globalSectionGaugeZero,
    Iso.inv_hom_id_apply, Concrete.productEquiv_symm_apply_π]

/-- The actual global-section gauge bounds the original ordered deck cocycle. -/
theorem d_globalSectionGaugeZero :
    ((cechComplexFunctor U).obj
        ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj).d 0 1
        (globalSectionGaugeZero hq U e he s hs) = deckCechOne hq U e he := by
  apply TopCat.cechLocallyConstantComponent_ext (R := ULift.{0} (ZMod 2))
  intro a
  rw [TopCat.cechLocallyConstantComponent_d, Fin.sum_univ_two]
  apply LocallyConstant.ext
  intro x
  erw [add_apply]
  simp only [smul_apply, LocallyConstant.coe_comap_apply]
  erw [globalSectionGaugeZero_component, globalSectionGaugeZero_component,
    deckCechOne_component]
  apply ULift.down_injective
  have hx (j : Fin 2) := (leOfHom (Pi.π (fun j ↦ U (a j)) j)) x.property
  have hm : (x : M) ∈ (hq.isLocalHomeomorph.localInverseAt (s x)).source := by
    simpa only [hs] using
      hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := s x)
  have h := deckBit_add_deckBit hq (e (a 0)) (e (a 1)) (s x)
    ⟨⟨he _ (hx 0), he _ (hx 1)⟩, hm⟩
  have hh : -deckBit hq (e (a 1)) (s x) x - -deckBit hq (e (a 0)) (s x) x =
      deckBit hq (e (a 0)) (e (a 1)) x := by
    rw [neg_sub_neg]
    exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))
  convert hh using 1 <;>
    first | rfl | (simp [globalSectionGaugeComponent, sub_eq_add_neg]; rfl)

/-- A global continuous section makes the actual marked Čech class zero. -/
theorem deckCechClass_eq_zero_of_section (s : C(M, E)) (hs : ∀ x, q (s x) = x) :
    deckCechClass hq U e he = 0 := by
  let K := (cechComplexFunctor U).obj
    ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj
  have h0 : K.d 1 2 0 = 0 := map_zero _
  have hc : cycle K 0 h0 = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    rw [i_cycle, map_zero]
  have h := class_eq_of_boundary K (deckCechOne hq U e he) 0
    (deckCechOne_d hq U e he) h0 (globalSectionGaugeZero hq U e he s hs)
    (by simpa only [sub_zero] using (d_globalSectionGaugeZero hq U e he s hs).symm)
  change K.homologyπ 1 (cycle K (deckCechOne hq U e he) (deckCechOne_d hq U e he)) = 0
  simpa only [hc, map_zero] using h

section GoodCover

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  (C : SmoothGoodCover IM (M := M)) (e : C.Index → E)
  (he : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)

/-- The same marked singular class is zero for a cover with a global continuous section. -/
theorem goodCoverDeckClass_eq_zero_of_section (s : C(M, E)) (hs : ∀ x, q (s x) = x) :
    goodCoverDeckClass IM hq C e he = 0 := by
  rw [goodCoverDeckClass_eq_comparison IM hq C e he,
    deckCechClass_eq_zero_of_section hq C.openSet e he s hs, map_zero]

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [CompactSpace M]

/-- The native sign-character line of a cover with a global continuous section has zero
integral first Chern class, by the actual marked deck class and its Bockstein. -/
theorem lineFirstChernClass_signCharacter_eq_zero_of_section
    (C : SmoothGoodCover IM (M := M)) (e : C.Index → E)
    (he : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)
    (s : C(M, E)) (hs : ∀ x, q (s x) = x) :
    lineFirstChernClass ℂ (hq.characterCore signCharacter).Fiber (Module.finrank_self ℂ) = 0 := by
  rw [lineFirstChernClass_signCharacter_eq_bockstein_goodCoverDeckClass IM hq C e he,
    goodCoverDeckClass_eq_zero_of_section hq IM C e he s hs, map_zero, map_zero]

end GoodCover

end TauCeti.SignLine
