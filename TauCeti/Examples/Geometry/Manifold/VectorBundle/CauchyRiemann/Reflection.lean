/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Reflection
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Complex conjugation of the scalar Cauchy–Riemann operator

Conjugation acts both on the base and on the scalar coefficient. The reflected constant
form `v ↦ conj v` has the value `-i` in the direction `i`, and the average of the scalar
Cauchy–Riemann operator and its reflection commutes with the two actions.
-/

noncomputable section

open Bundle Function Set TauCeti
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.Examples.CauchyRiemannReflection

private abbrev stdJ := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ

private theorem stdJ_apply (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (stdJ.toEndomorphism z v : ℂ) = (fun w : ℂ ↦ Complex.I * w) v :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v

private theorem conjReflectionMap_apply (z : TotalSpace ℂ (Bundle.Trivial ℂ ℂ)) :
    bundleReflectionMap ℂ (starRingEnd ℂ) star_involutive
        (fun _ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z =
      ⟨starRingEnd ℂ z.proj, starRingEnd ℂ z.snd⟩ := by
  rw [bundleReflectionMap_apply]
  have hcast : (cast (congrArg (Bundle.Trivial ℂ ℂ) (star_involutive z.proj)).symm z.snd : ℂ) =
      (z.snd : ℂ) := cast_eq _ _
  rw [hcast]
  exact congrArg (fun v : ℂ ↦ (⟨starRingEnd ℂ z.proj, v⟩ : TotalSpace ℂ (Trivial ℂ ℂ)))
    (Complex.conjCLE_apply z.snd)

/-- The reflection on the trivial complex line over `ℂ` given by conjugation. -/
public def conjReflection :
    CauchyRiemannReflection (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ)
      ℂ (Bundle.Trivial ℂ ℂ) where
  base := starRingEnd ℂ
  base_involutive := star_involutive
  contMDiff_base := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff
  mfderiv_apply_j z v := by
    let L := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) z
    let mulI : ℂ → ℂ := fun w ↦ Complex.I * w
    -- These equalities read the source and target tangent vectors in the model fibre.
    have hL (w : TangentSpace 𝓘(ℝ, ℂ) z) : (L w : ℂ) = starRingEnd ℂ w :=
      Complex.mfderiv_conj_apply z w
    have hI (w : ℂ) : starRingEnd ℂ (mulI w) = -mulI (starRingEnd ℂ w) := by
      simp only [mulI, map_mul, Complex.conj_I, neg_mul]
    have h₁ := (hL (stdJ.toEndomorphism z v)).trans
      (congrArg (fun w : ℂ ↦ starRingEnd ℂ w) (stdJ_apply z v))
    have h₂ := (hI v).trans (congrArg (fun w : ℂ ↦ -mulI w) (hL v).symm)
    have h₃ := congrArg (fun w : ℂ ↦ -w) (stdJ_apply (starRingEnd ℂ z) (L v)).symm
    exact h₁.trans (h₂.trans h₃)
  fiberMap _ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  fiberMap_smul _ a v := map_mul (starRingEnd ℂ) a v
  lift_involutive z := by
    rw [conjReflectionMap_apply, conjReflectionMap_apply]
    obtain ⟨x, v⟩ := z
    exact TotalSpace.ext (star_involutive x) (heq_of_eq (star_involutive (v : ℂ)))
  contMDiff_lift := by
    have hproj : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace ℂ (Bundle.Trivial ℂ ℂ) ↦ z.proj) :=
      Bundle.contMDiff_proj (IB := 𝓘(ℝ, ℂ)) (Bundle.Trivial ℂ ℂ)
    have hsnd : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace ℂ (Bundle.Trivial ℂ ℂ) ↦ z.snd) :=
      (Bundle.Trivial.contMDiff_mk_iff.1 (contMDiff_id :
        ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
          (fun z : TotalSpace ℂ (Bundle.Trivial ℂ ℂ) ↦
            TotalSpace.mk' ℂ (E := Bundle.Trivial ℂ ℂ) z.proj z.snd))).2
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : TotalSpace ℂ (Bundle.Trivial ℂ ℂ) ↦
          TotalSpace.mk' ℂ (E := Bundle.Trivial ℂ ℂ) (starRingEnd ℂ z.proj)
            (starRingEnd ℂ z.snd)) :=
      Bundle.Trivial.contMDiff_mk_iff.2
        ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hproj,
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hsnd⟩
    exact h.congr fun z ↦ conjReflectionMap_apply z

example :
    conjReflection.reflectForm (fun _ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 Complex.I =
      -Complex.I := by
  calc
    _ = starRingEnd ℂ (starRingEnd ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) 0 Complex.I : ℂ)) :=
      conjReflection.reflectForm_apply _ _ _
    _ = conj (conj (conj Complex.I)) :=
      congrArg (fun w : ℂ ↦ starRingEnd ℂ (starRingEnd ℂ w))
        (Complex.mfderiv_conj_apply 0 Complex.I)
    _ = -Complex.I := by rw [Complex.conj_conj, Complex.conj_I]

example :
    IsRealCauchyRiemannOperator ℂ stdJ (conjReflection.averageOperator stdJ.dbarFunction) ∧
    IsComplexLinearOperator ℂ (conjReflection.averageOperator stdJ.dbarFunction) ∧
    Nonempty (ContMDiffCovariantDerivativeOn ℂ ∞
      (conjReflection.averageOperator stdJ.dbarFunction) univ) ∧
    ∀ σ, conjReflection.reflectForm (conjReflection.averageOperator stdJ.dbarFunction σ) =
      conjReflection.averageOperator stdJ.dbarFunction (conjReflection.reflectSection σ) :=
  ⟨conjReflection.isRealCauchyRiemannOperator_averageOperator
      stdJ.isRealCauchyRiemannOperator_dbarFunction,
    conjReflection.isComplexLinearOperator_averageOperator
      stdJ.isRealCauchyRiemannOperator_dbarFunction stdJ.isComplexLinearOperator_dbarFunction,
    ⟨conjReflection.contMDiffCovariantDerivativeOn_averageOperator (by simp)
      (stdJ.contMDiffCovariantDerivativeOn_dbarFunction le_rfl)⟩,
    conjReflection.reflectForm_averageOperator⟩

end TauCeti.Examples.CauchyRiemannReflection
