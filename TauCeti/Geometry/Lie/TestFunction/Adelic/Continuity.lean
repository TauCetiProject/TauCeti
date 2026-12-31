/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Stage
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Translate
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.TestFunction.Convolution.Continuity
import TauCeti.Geometry.Lie.TestFunction.LeftTranslate
import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Continuity

/-!
# Continuity of the operations on adelic test functions

Let `G` be a real Lie group and `Gf` a Hausdorff topological group. The operations of the algebra
`C_c^∞(G) ⊗ C_c^∞(Gf)` are continuous for the topology of
`TauCeti.Geometry.Lie.TestFunction.Adelic.Topology`. A linear map out of the tensor product is
continuous as soon as its restrictions to the subspaces `C_c^∞(G) ⊗ f` are, so each statement
reduces to the corresponding one for the LF topology on `C_c^∞(G)`. As for `C_c^∞(G)` itself,
convolution is shown to be continuous in each variable separately.

On the stages, where support and level are bounded, convolution is jointly continuous. The
convolution of functions of supports `C × Ω`, `C' × Ω'` and levels `J`, `J'` has the support
`C C' × Ω Ω'` and the level `J ∩ J'`, and convolution is continuous as a map to the stage of that
support and level.

## Main definitions

* `TauCeti.AdelicTestFunction.stage.convolution μ ν C C' Ω Ω' J J'`: the convolution of two stages,
  a bilinear map to the stage of the product supports and the common level.

## Main results

* `TauCeti.AdelicTestFunction.continuous_finiteConvolutionLeft`,
  `TauCeti.AdelicTestFunction.continuous_finiteConvolutionRight`: convolution with a fixed test
  function on `Gf` in the finite variable is continuous.
* `TauCeti.AdelicTestFunction.continuous_convolution_left`,
  `TauCeti.AdelicTestFunction.continuous_convolution_right`: convolution is separately continuous
  if the measure on `G` is left invariant.
* `TauCeti.AdelicTestFunction.convolution_mem_range_ofStage`: the support and the level of a
  convolution.
* `TauCeti.AdelicTestFunction.stage.continuous_convolution`: convolution is jointly continuous on
  the stages if the measure on `G` is left invariant.
* `TauCeti.AdelicTestFunction.continuous_leftTranslate`,
  `TauCeti.AdelicTestFunction.continuous_rightTranslate`: translation by a fixed element of
  `G × Gf` is continuous.
* `TauCeti.AdelicTestFunction.continuous_involution`: the involution `F^* p = conj (F p⁻¹)` is
  continuous.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open LocallyConstant MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf]

section Convolution

variable [IsTopologicalGroup Gf] [T2Space Gf] (ν : HaarMeasureWithValues ℂ Gf)

/-- Left convolution `F ↦ k * F` by a test function `k` on `Gf` is continuous. -/
@[fun_prop]
theorem continuous_finiteConvolutionLeft (k : compactlySupported ℂ Gf ℂ) :
    Continuous (finiteConvolutionLeft (I := I) (G := G) ν k) := by
  have h : finiteConvolutionLeft (I := I) (G := G) ν k = TensorProduct.map .id (ν.convolution k) :=
    TensorProduct.ext' fun a f ↦ by simp
  rw [h]
  exact continuous_map (by simpa using continuous_id) _

/-- Right convolution `F ↦ F * k` by a test function `k` on `Gf` is continuous. -/
@[fun_prop]
theorem continuous_finiteConvolutionRight (k : compactlySupported ℂ Gf ℂ) :
    Continuous (finiteConvolutionRight (I := I) (G := G) ν k) := by
  have h : finiteConvolutionRight (I := I) (G := G) ν k =
      TensorProduct.map .id (ν.convolution.flip k) := TensorProduct.ext' fun a f ↦ by simp
  rw [h]
  exact continuous_map (by simpa using continuous_id) _

variable [I.Boundaryless] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- With the second factor fixed, convolution of adelic test functions is continuous. -/
theorem continuous_convolution_left (F' : AdelicTestFunction I G Gf) :
    Continuous fun F ↦ convolution μ ν F F' := by
  obtain _ | _ := LieTestFunction.subsingleton_or_finiteDimensional I G
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  induction F' using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using h₁.fun_add h₂
  | tmul b k =>
    refine (continuous_iff_continuous_tmul ((convolution μ ν).flip (b ⊗ₜ k))).2 fun f ↦ ?_
    simpa [Function.comp_def] using (continuous_tmul_const (ν.convolution f k)).comp
      (LieTestFunction.continuous_convolution_left μ b)

/-- With the first factor fixed, convolution of adelic test functions is continuous. -/
theorem continuous_convolution_right (F : AdelicTestFunction I G Gf) :
    Continuous (convolution μ ν F) := by
  obtain _ | _ := LieTestFunction.subsingleton_or_finiteDimensional I G
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  refine (continuous_iff_continuous_tmul _).2 fun k ↦ ?_
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using h₁.fun_add h₂
  | tmul a f =>
    simpa [Function.comp_def] using (continuous_tmul_const (ν.convolution f k)).comp
      (LieTestFunction.continuous_convolution_right μ a)

end Convolution

/-! ### Convolution on the stages -/

section Stage

variable [IsTopologicalGroup Gf] [T2Space Gf] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ν : HaarMeasureWithValues ℂ Gf)

/-- **Support and level of a convolution.** If `F` has support in `C × Ω` and level `J`, and `F'`
has support in `C' × Ω'` and level `J'`, then `F * F'` has support in `C C' × Ω Ω'` and level
`J ∩ J'`. -/
theorem convolution_mem_range_ofStage {C C' : Compacts G} {Ω Ω' : Compacts Gf}
    {J J' : OpenSubgroup Gf} {F F' : AdelicTestFunction I G Gf}
    (hF : F ∈ LinearMap.range (ofStage C Ω J)) (hF' : F' ∈ LinearMap.range (ofStage C' Ω' J')) :
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    convolution μ ν F F' ∈ LinearMap.range
      (ofStage ⟨_, C.isCompact.mul C'.isCompact⟩ ⟨_, Ω.isCompact.mul Ω'.isCompact⟩ (J ⊓ J')) := by
  intro
  rw [mem_range_ofStage_iff] at hF hF' ⊢
  refine ⟨(tsupport_convolution_subset μ ν F F').trans <|
    (mul_subset_mul hF.1 hF'.1).trans (prod_mul_prod_comm _ _ _ _).subset, fun g ↦ ?_⟩
  have h₁ (x : G) :
      (J : Subgroup Gf).BiInvariant (finiteSlice I Gf x F : LocallyConstant Gf ℂ) := by
    simpa only [← finiteSlice_apply] using hF.2 x
  have h₂ (x : G) :
      (J' : Subgroup Gf).BiInvariant (finiteSlice I Gf x F' : LocallyConstant Gf ℂ) := by
    simpa only [← finiteSlice_apply] using hF'.2 x
  exact Subgroup.biInvariant_iff.2 fun a b y ↦ by
    simp only [toFunction_convolution]
    exact integral_congr_ae (.of_forall fun x ↦
      Subgroup.biInvariant_iff.1 (ν.biInvariant_convolution (h₁ x) (h₂ (x⁻¹ * g))) a b y)

namespace stage

variable (C C' : Compacts G) (Ω Ω' : Compacts Gf) (J J' : OpenSubgroup Gf)

/-- The **convolution of two stages**, a bilinear map to the stage of support `C C' × Ω Ω'` and
level `J ∩ J'`. -/
def convolution : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf) →ₗ[ℂ]
    stage I (C' : Set G) (Ω' : Set Gf) (J' : Subgroup Gf) →ₗ[ℂ]
      stage I (C * C' : Set G) (Ω * Ω' : Set Gf) (J ⊓ J' : Subgroup Gf) :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  ((AdelicTestFunction.convolution μ ν).compl₁₂ (ofStage C Ω J) (ofStage C' Ω' J')).codRestrict₂
    (ofStage ⟨_, C.isCompact.mul C'.isCompact⟩ ⟨_, Ω.isCompact.mul Ω'.isCompact⟩ (J ⊓ J'))
    ofStage_injective fun _ _ ↦ convolution_mem_range_ofStage μ ν
      (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

variable {C C' Ω Ω' J J'}

/-- The convolution of two stages is the restriction of the convolution of adelic test
functions. This is not a `simp` lemma: `simp` rewrites the supports and the level in the type of its
left-hand side. -/
theorem ofStage_convolution (φ : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf))
    (ψ : stage I (C' : Set G) (Ω' : Set Gf) (J' : Subgroup Gf)) :
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    ofStage ⟨_, C.isCompact.mul C'.isCompact⟩ ⟨_, Ω.isCompact.mul Ω'.isCompact⟩ (J ⊓ J')
        (convolution μ ν C C' Ω Ω' J J' φ ψ) =
      AdelicTestFunction.convolution μ ν (ofStage C Ω J φ) (ofStage C' Ω' J' ψ) :=
  LinearMap.codRestrict₂_apply _ _ _ _ φ ψ

/-- The values of the convolution of two stages are the slices of the convolution of adelic test
functions. -/
@[simp]
theorem inclusion_convolution_apply (φ : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf))
    (ψ : stage I (C' : Set G) (Ω' : Set Gf) (J' : Subgroup Gf)) (h : Gf) :
    LieTestFunction.FixedSupport.inclusion I G (C * C' : Set G)
        ((convolution μ ν C C' Ω Ω' J J' φ ψ).val h) =
      archimedeanSlice I G h
        (AdelicTestFunction.convolution μ ν (ofStage C Ω J φ) (ofStage C' Ω' J' ψ)) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  rw [← ofStage_convolution]
  exact (archimedeanSlice_ofStage (C := ⟨_, C.isCompact.mul C'.isCompact⟩)
    (Ω := ⟨_, Ω.isCompact.mul Ω'.isCompact⟩) (J := J ⊓ J') _ h).symm

variable (C C' Ω Ω' J J')

/-- **Convolution is jointly continuous on the stages**, for a left-invariant measure on `G`. -/
@[fun_prop]
theorem continuous_convolution [I.Boundaryless] [MeasurableMul G] [μ.IsMulLeftInvariant] :
    Continuous fun p : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf) ×
      stage I (C' : Set G) (Ω' : Set Gf) (J' : Subgroup Gf) ↦
        convolution μ ν C C' Ω Ω' J J' p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun h ↦ ?_)
  obtain _ | _ := LieTestFunction.subsingleton_or_finiteDimensional I G
  · exact continuous_of_const fun _ _ ↦
      LieTestFunction.FixedSupport.inclusion_injective (Subsingleton.elim _ _)
  -- The value at `h` is a fixed combination of convolutions of finitely many values.
  obtain ⟨t, e, ht⟩ := exists_finset_forall_ofStage_eq_sum (I := I) C Ω J
  obtain ⟨t', e', ht'⟩ := exists_finset_forall_ofStage_eq_sum (I := I) C' Ω' J'
  have hsum (p : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf) ×
      stage I (C' : Set G) (Ω' : Set Gf) (J' : Subgroup Gf)) :
      (convolution μ ν C C' Ω Ω' J J' p.1 p.2).val h =
        ∑ s' ∈ t', ∑ s ∈ t, (ν.convolution (e s) (e' s') : LocallyConstant Gf ℂ) h •
          LieTestFunction.FixedSupport.convolution μ (p.1.val s) (p.2.val s') :=
    LieTestFunction.FixedSupport.inclusion_injective <| by
      simp only [inclusion_convolution_apply, ht, ht', map_sum, LinearMap.sum_apply, map_smul,
        convolution_tmul, archimedeanSlice_tmul,
        LieTestFunction.FixedSupport.inclusion_convolution]
  refine Continuous.congr ?_ fun p ↦ (hsum p).symm
  refine continuous_finsetSum _ fun s' _ ↦ continuous_finsetSum _ fun s _ ↦ .fun_const_smul ?_ _
  have hv : Continuous fun p : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf) ×
      stage I (C' : Set G) (Ω' : Set Gf) (J' : Subgroup Gf) ↦ (p.1.val s, p.2.val s') :=
    (((continuous_apply s).comp continuous_subtypeVal).comp continuous_fst).prodMk
      (((continuous_apply s').comp continuous_subtypeVal).comp continuous_snd)
  exact (LieTestFunction.FixedSupport.continuous_convolution μ C.isCompact.measure_lt_top).comp hv

end stage

end Stage

/-! ### Translations and the involution -/

section Translate

variable [SeparatelyContinuousMul Gf]

/-- **Left translation of adelic test functions is continuous.** -/
@[fun_prop]
theorem continuous_leftTranslate (y : G × Gf) :
    Continuous (leftTranslate (I := I) y) :=
  (continuous_iff_continuous_tmul _).2 fun f ↦ by
    simpa [Function.comp_def] using
      (continuous_tmul_const (compactlySupportedRep ℂ Gf Gf ℂ y.2 f)).comp
        (LieTestFunction.continuous_leftTranslate (I := I) y.1)

/-- **Right translation of adelic test functions is continuous.** -/
@[fun_prop]
theorem continuous_rightTranslate (y : G × Gf) :
    Continuous (rightTranslate (I := I) y) :=
  (continuous_iff_continuous_tmul _).2 fun f ↦ by
    simpa [Function.comp_def] using
      (continuous_tmul_const (compactlySupportedRightRep ℂ Gf ℂ y.2 f)).comp
        (LieTestFunction.continuous_rightTranslate (I := I) y.1)

end Translate

/-- **The involution of adelic test functions is continuous.** -/
@[fun_prop]
theorem continuous_involution [ContinuousInv Gf] : Continuous (involution I G Gf) := by
  -- The involution is only real linear, so it is viewed as a real linear map.
  let T : AdelicTestFunction I G Gf →ₗ[ℝ] AdelicTestFunction I G Gf :=
    (involution I G Gf).restrictScalarsₛₗ Complex.conj_ofReal
  have hT : ⇑T = involution I G Gf := LinearMap.coe_restrictScalarsₛₗ _ _
  rw [← hT]
  refine (continuous_iff_continuous_tmul T).2 fun f ↦ ?_
  simpa [T, Function.comp_def] using
    (continuous_tmul_const (compactlySupported.involution ℂ Gf f)).comp
      LieTestFunction.continuous_involution

end TauCeti.AdelicTestFunction
