/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Basic
public import TauCeti.Geometry.Lie.TestFunction.Topology
import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Continuity

/-!
# Test functions are Schwartz functions

Let `G` be a finite-dimensional real Lie group with a height `H`. A test function on `G` has
compact support, on which `H` is bounded, so it is a Schwartz function relative to `H`. This file
bundles the inclusion as a continuous linear map from the test functions with their LF topology
(`TauCeti.LieSchwartzFunction.ofTestFunction`). On a compact group every smooth function is a
Schwartz function, and the inclusion is an isomorphism of topological vector spaces
(`TauCeti.LieSchwartzFunction.testFunctionEquiv`).

Continuity is checked on the fixed-support space of a compact set `C`. There the topology is that
of the seminorms `sup |L_w a|` in left derivatives only, and the Schwartz seminorm with `L_w R_v` is
bounded because `R_v` is continuous on the fixed-support space.

## Main definitions

* `TauCeti.LieSchwartzFunction.ofFixedSupport`: the inclusion of the test functions supported in a
  compact set.
* `TauCeti.LieSchwartzFunction.ofTestFunction`: the inclusion of the test functions.
* `TauCeti.LieSchwartzFunction.testFunctionEquiv`: on a compact group, test functions and Schwartz
  functions agree as topological vector spaces.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G}

open LieTestFunction

namespace LieSchwartzFunction

variable [FiniteDimensional ℝ E]

variable (H) in
/-- The inclusion of the test functions supported in a compact set into the Schwartz functions, a
continuous linear map. -/
def ofFixedSupport {C : Set G} (hC : IsCompact C) :
    FixedSupport I G C →L[ℂ] LieSchwartzFunction I H :=
  mkCLM (toContMDiffMapₗ ∘ₗ FixedSupport.inclusion I G C) fun r w v ↦ by
      obtain ⟨B, hB⟩ := (hC.image H.continuous).bddAbove
      obtain ⟨T, hT⟩ := FixedSupport.exists_clm_frameDerivWord_mulInvariantVectorField hC v
      let p : Seminorm ℂ (FixedSupport I G C) :=
        (FixedSupport.seminormFamily I G C w).comp T.toLinearMap
      have hp : Continuous p :=
        ((FixedSupport.withSeminorms I G C).continuous_seminorm w).comp T.continuous
      refine ⟨(B ^ r).toNNReal • p, hp.const_smul _, fun a g ↦ ?_⟩
      have hD : invariantDeriv w v (FixedSupport.inclusion I G C a) =
          leftDerivWord w (FixedSupport.inclusion I G C (T a)) := by
        rw [coe_leftDerivWord, hT, invariantDeriv_def]
      have h0 : 0 ≤ ((B ^ r).toNNReal • p) a := apply_nonneg _ _
      rw [LinearMap.comp_apply, toContMDiffMapₗ_apply, LieTestFunction.coe_toContMDiffMap]
      by_cases hg : g ∈ C
      · have hH : H g ^ r ≤ B ^ r :=
          pow_le_pow_left₀ (H.nonneg g) (hB (mem_image_of_mem H hg)) r
        calc H g ^ r * ‖invariantDeriv w v (FixedSupport.inclusion I G C a) g‖
            ≤ B ^ r * p a := by
              rw [hD, Seminorm.comp_apply, FixedSupport.seminormFamily_apply]
              exact mul_le_mul hH (norm_leftDerivWord_le w _ g) (norm_nonneg _)
                ((pow_nonneg (H.nonneg g) r).trans hH)
          _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (apply_nonneg _ _)
      · have h : invariantDeriv w v (FixedSupport.inclusion I G C a) g = 0 :=
          image_eq_zero_of_notMem_tsupport fun hg' ↦ hg <|
            FixedSupport.tsupport_inclusion_subset a (tsupport_invariantDeriv_subset w v _ hg')
        simpa [h] using h0

@[simp]
theorem ofFixedSupport_apply {C : Set G} (hC : IsCompact C) (a : FixedSupport I G C) (g : G) :
    ofFixedSupport H hC a g = FixedSupport.inclusion I G C a g := by
  rw [ofFixedSupport, coe_mkCLM, LinearMap.comp_apply, toContMDiffMapₗ_apply,
    LieTestFunction.coe_toContMDiffMap]

variable (H) in
private theorem toContMDiffMapₗ_mem (a : LieTestFunction I G) :
    toContMDiffMapₗ a ∈ schwartzSubmodule I H := by
  have h := toContMDiffMap_mem
    (ofFixedSupport H a.hasCompactSupport.isCompact (FixedSupport.mk a subset_rfl))
  rwa [ofFixedSupport, toContMDiffMap_mkCLM, LinearMap.comp_apply, FixedSupport.inclusion_mk] at h

variable (I H) in
/-- The linear map underlying `ofTestFunction`. -/
private def ofTestFunctionₗ : LieTestFunction I G →ₗ[ℂ] LieSchwartzFunction I H where
  toFun a := ofContMDiffMap (toContMDiffMapₗ a) (toContMDiffMapₗ_mem H a)
  map_add' a b := toContMDiffMap_injective <| by simp only [map_add, toContMDiffMap_ofContMDiffMap]
  map_smul' c a := toContMDiffMap_injective <| by
    simp only [map_smul, toContMDiffMap_ofContMDiffMap, RingHom.id_apply]

private theorem ofTestFunctionₗ_apply (a : LieTestFunction I G) (g : G) :
    ofTestFunctionₗ I H a g = a g := by
  rw [ofTestFunctionₗ, LinearMap.coe_mk, AddHom.coe_mk, coe_ofContMDiffMap, toContMDiffMapₗ_apply,
    LieTestFunction.coe_toContMDiffMap]

variable (I H) in
/-- **Test functions are Schwartz functions**: the inclusion of the test functions, with their LF
topology, into the Schwartz functions is a continuous linear map. -/
def ofTestFunction : LieTestFunction I G →L[ℂ] LieSchwartzFunction I H where
  toLinearMap := ofTestFunctionₗ I H
  cont := (LieTestFunction.continuous_iff_continuous_comp _).2 fun C ↦
    (ofFixedSupport H C.isCompact).continuous.congr fun a ↦ ext fun g ↦
      (ofFixedSupport_apply _ a g).trans (ofTestFunctionₗ_apply _ g).symm

@[simp]
theorem ofTestFunction_apply (a : LieTestFunction I G) (g : G) : ofTestFunction I H a g = a g :=
  ofTestFunctionₗ_apply a g

theorem ofTestFunction_injective : Injective (ofTestFunction I H) := fun a b h ↦
  LieTestFunction.ext fun g ↦ by simpa using congrArg (fun f : LieSchwartzFunction I H ↦ f g) h

/-! ### Compact groups -/

variable [CompactSpace G]

omit [FiniteDimensional ℝ E] in
variable (I H) in
/-- On a compact group, Schwartz functions are test functions; this is the inverse of
`TauCeti.LieSchwartzFunction.ofTestFunction`. -/
private def toFixedSupportUniv : LieSchwartzFunction I H →ₗ[ℂ] FixedSupport I G (univ : Set G) where
  toFun f := FixedSupport.mk ⟨f, f.contMDiff, .of_compactSpace f⟩ (subset_univ _)
  map_add' f f' := FixedSupport.ext <| LieTestFunction.ext fun g ↦ by
    simp only [map_add, FixedSupport.inclusion_mk, LieTestFunction.coe_mk, add_apply]
  map_smul' c f := FixedSupport.ext <| LieTestFunction.ext fun g ↦ by
    simp only [map_smul, FixedSupport.inclusion_mk, LieTestFunction.coe_mk, smul_apply,
      RingHom.id_apply]

omit [FiniteDimensional ℝ E] in
private theorem coe_inclusion_toFixedSupportUniv (f : LieSchwartzFunction I H) :
    ⇑(FixedSupport.inclusion I G univ (toFixedSupportUniv I H f)) = f := by
  have h : FixedSupport.inclusion I G univ (toFixedSupportUniv I H f) =
      ⟨f, f.contMDiff, .of_compactSpace f⟩ := FixedSupport.inclusion_mk _ _
  rw [h, LieTestFunction.coe_mk]

omit [FiniteDimensional ℝ E] in
private theorem continuous_toFixedSupportUniv : Continuous (toFixedSupportUniv I H) := by
  refine (FixedSupport.withSeminorms I G univ).continuous_of_continuous_comp _ fun w ↦
    Seminorm.continuous_of_le (continuous_seminorm (H := H) 0 w []) fun f ↦ ?_
  rw [Seminorm.comp_apply, FixedSupport.seminormFamily_apply]
  refine (fixedSupportSeminorm_le_iff w _ (apply_nonneg _ _)).2 fun g ↦ ?_
  rw [coe_leftDerivWord, coe_inclusion_toFixedSupportUniv]
  simpa [invariantDeriv_def] using le_seminorm 0 w [] f g

variable (I H) in
/-- **On a compact group, test functions and Schwartz functions are the same topological vector
space**, for every height. -/
def testFunctionEquiv : LieTestFunction I G ≃L[ℂ] LieSchwartzFunction I H :=
  .ofContinuousLinearMap (ofTestFunction I H)
    { toLinearMap := FixedSupport.inclusion I G univ ∘ₗ toFixedSupportUniv I H
      cont := (FixedSupport.continuous_inclusion ⊤).comp continuous_toFixedSupportUniv }
    (ContinuousLinearMap.ext fun f ↦ ext fun g ↦ (ofTestFunction_apply _ g).trans <|
      congrFun (coe_inclusion_toFixedSupportUniv f) g)
    (ContinuousLinearMap.ext fun a ↦ LieTestFunction.ext fun g ↦
      (congrFun (coe_inclusion_toFixedSupportUniv (ofTestFunction I H a)) g).trans
        (ofTestFunction_apply a g))

@[simp]
theorem testFunctionEquiv_apply (a : LieTestFunction I G) (g : G) :
    testFunctionEquiv I H a g = a g :=
  ofTestFunction_apply a g

@[simp]
theorem testFunctionEquiv_symm_apply (f : LieSchwartzFunction I H) (g : G) :
    (testFunctionEquiv I H).symm f g = f g :=
  congrFun (coe_inclusion_toFixedSupportUniv f) g

end LieSchwartzFunction

end TauCeti
