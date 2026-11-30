/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.ExtendByZero
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Topology.Algebra.Support

/-!
# Transporting test functions through a partial diffeomorphism

Dividing a compactly supported smooth function by the Riemannian Jacobian and
extending by zero yields a test function on the target. Its integral against any
test integrand is the integral in the original coordinates.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176,
  2018, Chapter 2 (Riemannian volume and integration).
-/

public section

open Bundle MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem injective_mfderiv_on_source
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞) {x : F} (hx : x ∈ Φ.source) :
    Function.Injective (mfderiv 𝓘(ℝ, F) I Φ x) := by
  let e := (Φ.isLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ hx).mfderivToContinuousLinearEquiv
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  intro u v huv
  apply e.injective
  exact huv

variable [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

private theorem exists_lieTestFunction_eq_smul_riemannianJacobian [DecidableEq ι]
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞) (b : Module.Basis ι ℝ F)
    {a : F → ℂ} (ha : ContDiffOn ℝ ∞ a Φ.source) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Φ.source) :
    ∃ f : LieTestFunction I M, tsupport f ⊆ Φ '' tsupport a ∧
      ∀ x ∈ Φ.source, riemannianJacobian (I := I) b Φ x • f (Φ x) = a x := by
  classical
  let J := riemannianJacobian (I := I) b Φ
  have hJ x (hx : x ∈ Φ.source) : 0 < J x :=
    riemannianJacobian_pos b (injective_mfderiv_on_source Φ hx)
  have hJs : ContDiffOn ℝ ∞ J Φ.source :=
    contDiffOn_riemannianJacobian b Φ.contMDiffOn (by simp) Φ.open_source
      fun _ hx ↦ injective_mfderiv_on_source Φ hx
  let g (x : F) : ℂ := (J x)⁻¹ • a x
  let ψ : M → ℂ := Φ.target.indicator (g ∘ Φ.symm)
  have hcomp : IsCompact (Φ '' tsupport a) := hc.image_of_continuousOn
    (Φ.contMDiffOn.continuousOn.mono hs)
  have hψsupport : tsupport ψ ⊆ Φ '' tsupport a := by
    refine tsupport_subset_of_forall_notMem_eq_zero ?_ hcomp.isClosed
    intro y hy
    by_cases hyt : y ∈ Φ.target
    · have hzero : a (Φ.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hy ⟨_, h, Φ.right_inv hyt⟩)
      simp only [ψ, indicator_of_mem hyt, Function.comp_apply, g, hzero, smul_zero]
    · exact indicator_of_notMem hyt _
  have hg : ContDiffOn ℝ ∞ g Φ.source :=
    (hJs.inv fun x hx ↦ (hJ x hx).ne').smul ha
  have hψOn : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ ψ Φ.target :=
    (hg.contMDiffOn.comp Φ.symm.contMDiffOn Φ.symm.mapsTo).congr fun y hy ↦
      indicator_of_mem hy _
  let U : Opens M := ⟨Φ.target, Φ.open_target⟩
  have hψcompact : HasCompactSupport ψ :=
    hcomp.of_isClosed_subset (isClosed_tsupport _) hψsupport
  have hψtarget : tsupport ψ ⊆ U :=
    hψsupport.trans (image_subset_iff.2 fun _ hx ↦ Φ.map_source (hs hx))
  let fU : LieTestFunction I U := ⟨ψ ∘ Subtype.val,
    hψOn.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property,
    hψcompact.comp_subtypeVal hψtarget⟩
  let f := LieTestFunction.extendByZero U fU
  have hfeq : (f : M → ℂ) = ψ := by
    funext y
    by_cases hy : y ∈ U
    · exact LieTestFunction.extendByZero_apply_coe U fU ⟨y, hy⟩
    · rw [LieTestFunction.extendByZero_apply_of_notMem U fU hy]
      exact (indicator_of_notMem hy _).symm
  refine ⟨f, hfeq ▸ hψsupport, fun x hx ↦ ?_⟩
  rw [hfeq]
  have hEq : ψ (Φ x) = g x := by
    simp only [ψ, indicator_of_mem (Φ.map_source hx), Function.comp_apply]
    exact congrArg g (Φ.left_inv hx)
  rw [hEq]
  change J x • ((J x)⁻¹ • a x) = _
  rw [smul_smul, mul_inv_cancel₀ (hJ x hx).ne', one_smul]

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Transport a smooth compactly supported coordinate kernel along a smooth partial
diffeomorphism using the Riemannian Jacobian. -/
theorem exists_lieTestFunction_integral_eq
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞) (b : Module.Basis ι ℝ F)
    {a : F → ℂ} (ha : ContDiffOn ℝ ∞ a Φ.source) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Φ.source) :
    ∃ f : LieTestFunction I M, tsupport f ⊆ Φ '' tsupport a ∧
      ∀ w : M → V,
        ∫ y, f y • w y ∂riemannianVolume I M =
          ∫ x, a x • w (Φ x) ∂b.addHaar := by
  classical
  obtain ⟨f, hf, hpoint⟩ := exists_lieTestFunction_eq_smul_riemannianJacobian Φ b ha hc hs
  refine ⟨f, hf, fun w ↦ ?_⟩
  let J := riemannianJacobian (I := I) b Φ
  have hftarget : tsupport f ⊆ Φ.target :=
    hf.trans (image_subset_iff.2 fun _ hx ↦ Φ.map_source (hs hx))
  have hzeroTarget (y : M) (hy : y ∉ Φ.target) : f y • w y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := (f : M → ℂ)) fun hz ↦
      hy (hftarget hz), zero_smul]
  have hzeroSource (x : F) (hx : x ∉ Φ.source) : a x • w (Φ x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := a) (fun h ↦ hx (hs h)), zero_smul]
  calc
    _ = ∫ y in Φ.target, f y • w y ∂riemannianVolume I M :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroTarget).symm
    _ = ∫ x in Φ.source, J x • (f (Φ x) • w (Φ x)) ∂b.addHaar :=
      Φ.setIntegral_riemannianVolume_eq (by simp) b _
    _ = ∫ x in Φ.source, a x • w (Φ x) ∂b.addHaar :=
      setIntegral_congr_fun Φ.open_source.measurableSet fun x hx ↦ by
        rw [← smul_assoc, hpoint x hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hzeroSource

end PartialDiffeomorph
