/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Archimedean convolution on bounded automorphic functions

Average right translations in the archimedean factor against an integrable kernel. The
average preserves rational left invariance and commutes with finite right translation, so
it preserves each finite level. The fixed subspace of this operator is the space of forms
of the corresponding archimedean type.

The convention `R(k)F(g) = ∫ k(z) F(gz) dz` and the associated spaces follow
`New.realConv`, `New.Space.IsForm` and `New.Space.formRep` in
`grh/src/Lib/Adelic/AutomorphicForms/Basic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open BoundedContinuousFunction MeasureTheory NumberField

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The included archimedean and finite elements commute in the full adelic unitary group. -/
theorem adelicUnitaryGroup.commute_ofInfinite_ofFinite (z : infiniteAdelicUnitaryGroup E s)
    (k : finiteAdelicUnitaryGroup E ι) :
    Commute (adelicUnitaryGroup.ofInfinite E s z) (adelicUnitaryGroup.ofFinite E s k) := by
  apply Subtype.ext
  simp [adelicUnitaryGroup.coe_ofInfinite, adelicUnitaryGroup.coe_ofFinite]

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s)
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}

private theorem norm_archimedeanIntegral_le (hk : Integrable k μ)
    (f : adelicUnitaryGroup E s →ᵇ ℂ) (g : adelicUnitaryGroup E s) :
    ‖∫ z, k z * f (g * adelicUnitaryGroup.ofInfinite E s z) ∂μ‖ ≤ (∫ z, ‖k z‖ ∂μ) * ‖f‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const _) (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

/-- Archimedean convolution by an integrable kernel on bounded automorphic functions. -/
noncomputable def archimedeanConvolution (hk : Integrable k μ) :
    V.BoundedAutomorphicFunction →L[ℂ] V.BoundedAutomorphicFunction := by
  haveI : FirstCountableTopology (adelicUnitaryGroup E s) :=
    Topology.IsEmbedding.subtypeVal.firstCountableTopology
  let a : C(adelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s, adelicUnitaryGroup E s) :=
    ⟨fun p ↦ p.1 * adelicUnitaryGroup.ofInfinite E s p.2,
      continuous_fst.mul ((adelicUnitaryGroup.continuous_ofInfinite s).comp continuous_snd)⟩
  let avg (f : adelicUnitaryGroup E s →ᵇ ℂ) : adelicUnitaryGroup E s →ᵇ ℂ :=
    ofNormedAddCommGroup (fun g ↦ ∫ z, k z * f (g * adelicUnitaryGroup.ofInfinite E s z) ∂μ)
      (f.continuous_integral_smul_comp a hk) _ (norm_archimedeanIntegral_le hk f)
  have hint (f : adelicUnitaryGroup E s →ᵇ ℂ) (g : adelicUnitaryGroup E s) :
      Integrable (fun z ↦ k z * f (g * adelicUnitaryGroup.ofInfinite E s z)) μ :=
    (f.compContinuous ⟨fun z ↦ g * adelicUnitaryGroup.ofInfinite E s z,
      continuous_const.mul (adelicUnitaryGroup.continuous_ofInfinite s)⟩).integrable_smul hk
  let L : (adelicUnitaryGroup E s →ᵇ ℂ) →ₗ[ℂ] (adelicUnitaryGroup E s →ᵇ ℂ) :=
    { toFun := avg
      map_add' f₁ f₂ := by
        ext g
        simp only [avg, coe_ofNormedAddCommGroup, add_apply, mul_add]
        exact integral_add (hint f₁ g) (hint f₂ g)
      map_smul' c f := by
        ext g
        simp only [avg, coe_ofNormedAddCommGroup, smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (k _) c, integral_const_mul] }
  refine (L.mkContinuous (∫ z, ‖k z‖ ∂μ) ?_).restrict fun f hf ↦ ?_
  · intro f
    have h : 0 ≤ ∫ z, ‖k z‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    refine (norm_le (mul_nonneg h (norm_nonneg _))).2 fun g ↦ ?_
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, avg, coe_ofNormedAddCommGroup] using
      norm_archimedeanIntegral_le hk f g
  · let F : V.BoundedAutomorphicFunction := ⟨f, hf⟩
    rw [Subrepresentation.mem_toSubmodule, V.mem_boundedAutomorphicFunctions_iff]
    refine ⟨fun γ hγ g ↦ ?_, ?_⟩
    · simp only [LinearMap.mkContinuous_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
        avg, coe_ofNormedAddCommGroup, mul_assoc]
      exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg (k z * ·)
        (F.rationalPoint_mul hγ (g * adelicUnitaryGroup.ofInfinite E s z)))
    · obtain ⟨K, hK⟩ := F.exists_openSubgroup
      refine ⟨K, fun t ht g ↦ ?_⟩
      simp only [LinearMap.mkContinuous_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
        avg, coe_ofNormedAddCommGroup]
      refine integral_congr_ae (ae_of_all _ fun z ↦ congrArg (k z * ·) ?_)
      rw [mul_assoc, ← (adelicUnitaryGroup.commute_ofInfinite_ofFinite z t).eq, ← mul_assoc]
      exact hK t ht _

/-- Evaluation of archimedean convolution is integration over the archimedean factor. -/
@[simp] theorem archimedeanConvolution_apply (hk : Integrable k μ)
    (F : V.BoundedAutomorphicFunction) (g : adelicUnitaryGroup E s) :
    V.archimedeanConvolution hk F g =
      ∫ z, k z * F (g * adelicUnitaryGroup.ofInfinite E s z) ∂μ := by
  simp [archimedeanConvolution, ContinuousLinearMap.restrict_apply]

/-- Convolution on bounded automorphic functions has operator norm bounded by the `L¹` norm of
its archimedean kernel. -/
theorem norm_archimedeanConvolution_le (hk : Integrable k μ) :
    ‖V.archimedeanConvolution hk‖ ≤ ∫ z, ‖k z‖ ∂μ := by
  have h : 0 ≤ ∫ z, ‖k z‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ h fun F ↦ ?_
  rw [← Submodule.norm_coe F, ← Submodule.norm_coe]
  refine (norm_le (mul_nonneg h (norm_nonneg _))).2 fun g ↦ ?_
  rw [archimedeanConvolution_apply V hk F g]
  exact norm_archimedeanIntegral_le hk F.val g

/-- Archimedean convolution commutes with finite right translation. -/
theorem archimedeanConvolution_commute (hk : Integrable k μ) (t : finiteAdelicUnitaryGroup E ι)
    (F : V.BoundedAutomorphicFunction) :
    V.archimedeanConvolution hk (V.boundedAutomorphicRepresentation t F) =
      V.boundedAutomorphicRepresentation t (V.archimedeanConvolution hk F) := by
  ext g
  simp only [archimedeanConvolution_apply, coe_boundedAutomorphicRepresentation_apply,
    rightRegular_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ congrArg (k z * ·) ?_)
  rw [mul_assoc, (adelicUnitaryGroup.commute_ofInfinite_ofFinite z t).eq, ← mul_assoc]

/-- Convolution in the archimedean factor preserves right invariance at every finite level. -/
theorem archimedeanConvolution_mem_ofLevel (hk : Integrable k μ)
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) :
    V.archimedeanConvolution hk F ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  rw [V.mem_boundedAutomorphicFunctionsOfLevel_iff] at hF ⊢
  intro t ht g
  have h : V.boundedAutomorphicRepresentation t F = F := by
    ext x
    simpa only [coe_boundedAutomorphicRepresentation_apply, rightRegular_apply] using hF t ht x
  simpa only [coe_boundedAutomorphicRepresentation_apply, rightRegular_apply] using
    congrArg (fun f : V.BoundedAutomorphicFunction ↦ f g)
      ((V.archimedeanConvolution_commute hk t F).symm.trans
        (congrArg (V.archimedeanConvolution hk) h))

/-- Forms of archimedean type `k` are the fixed vectors of convolution by `k`, with the
finite translation action. -/
noncomputable def formsOfType (hk : Integrable k μ) :
    Subrepresentation V.boundedAutomorphicRepresentation where
  toSubmodule := ((V.archimedeanConvolution hk).toLinearMap - LinearMap.id).ker
  apply_mem_toSubmodule t := by
    intro F hF
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      ContinuousLinearMap.coe_coe] at hF ⊢
    rw [V.archimedeanConvolution_commute, hF]

/-- A bounded automorphic function has type `k` exactly when convolution by `k` fixes it. -/
@[simp] theorem mem_formsOfType_iff (hk : Integrable k μ) (F : V.BoundedAutomorphicFunction) :
    F ∈ V.formsOfType hk ↔ V.archimedeanConvolution hk F = F := by
  rw [← Subrepresentation.mem_toSubmodule]
  simp [formsOfType, sub_eq_zero]

/-- Forms at a finite level are the intersection of the type space and the level space. -/
noncomputable def formsOfTypeOfLevel (hk : Integrable k μ)
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Submodule ℂ V.BoundedAutomorphicFunction :=
  (V.formsOfType hk).toSubmodule ⊓ V.boundedAutomorphicFunctionsOfLevel K

/-- A form of a given type and level satisfies the convolution equation and the pointwise
right invariance equation. -/
@[simp] theorem mem_formsOfTypeOfLevel_iff (hk : Integrable k μ)
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (F : V.BoundedAutomorphicFunction) :
    F ∈ V.formsOfTypeOfLevel hk K ↔ V.archimedeanConvolution hk F = F ∧
      ∀ t ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s t) = F g := by
  simp [formsOfTypeOfLevel, Subrepresentation.mem_toSubmodule]

end FramedHermitianSpace
end TauCeti
