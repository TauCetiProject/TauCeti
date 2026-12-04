/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Jacobians at isometries and on subspaces

The derivative of the norm determinant at a linear isometry is the trace of the variation
composed with the adjoint isometry. On a subspace, a Gram determinant on the full domain
expresses the norm determinant of the restricted map.
-/

public section

noncomputable section

open scoped ContDiff Real

namespace ContinuousLinearMap

/-- Express the Jacobian on a plane by the ambient determinant after adjoining the identity
on its orthogonal complement. -/
theorem normDet_domRestrict_eq_sqrt_det
    {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : F →L[ℝ] V) (S : Submodule ℝ F) :
    (A.toLinearMap.domRestrict S).normDet =
      √(LinearMap.det ((1 : F →L[ℝ] F) +
        S.starProjection * (A.adjoint.comp A - 1)).toLinearMap) := by
  let i : S →L[ℝ] F := S.subtypeL
  let p : F →L[ℝ] S := S.orthogonalProjectionOnto
  let Q : F →L[ℝ] F := A.adjoint.comp A - 1
  have hpi : p.comp i = 1 := by
    ext v : 1
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hA : A.adjoint.comp A = 1 + Q := by
    change A.adjoint.comp A = 1 + (A.adjoint.comp A - 1)
    abel
  have hGram : (A.comp i).adjoint.comp (A.comp i) = 1 + (p.comp Q).comp i := by
    have hi : i.adjoint = p := S.adjoint_subtypeL
    rw [ContinuousLinearMap.adjoint_comp, hi, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc A.adjoint A i, hA, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_add,
      hpi, ← ContinuousLinearMap.comp_assoc]
  have hdet := LinearMap.det_one_add_comp_comm i.toLinearMap (p.comp Q).toLinearMap
  have hGramDet : LinearMap.det ((1 : F →L[ℝ] F) + S.starProjection * Q).toLinearMap =
      ((A.comp i).adjoint.comp (A.comp i)).det := by
    rw [hGram]
    exact hdet
  rw [hGramDet, ← (A.comp i).normDet_sq]
  exact (Real.sqrt_sq (A.toLinearMap.domRestrict S).normDet_nonneg).symm

/-- At a linear isometry, the derivative of the geometric Jacobian is the trace of the
derivative composed with the adjoint of the isometry. -/
theorem hasDerivAt_normDet_of_isometry
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : ℝ → U →L[ℝ] V} {A' : U →L[ℝ] V} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hA₀ : Isometry (A t₀)) :
    HasDerivAt (fun t ↦ (A t).toLinearMap.normDet)
      (LinearMap.trace ℝ U ((A t₀).adjoint.comp A').toLinearMap) t₀ := by
  have hAdj : HasDerivAt (fun t ↦ (A t).adjoint) A'.adjoint t₀ := by
    simpa only [Function.comp_def, ContinuousLinearMap.adjointRealCLM_apply] using
      (ContinuousLinearMap.adjointRealCLM (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hA
  let B := (A t₀).adjoint.comp A'
  let Q : ℝ → U →L[ℝ] U := fun t ↦ (A t).adjoint.comp (A t)
  have hQ : HasDerivAt Q (B.adjoint + B) t₀ := by
    simpa only [Q, B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      using hAdj.clm_comp hA
  have hQ₀ : Q t₀ = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self (A t₀)).mp hA₀
  have hdet := ContinuousLinearMap.hasFDerivAt_det_one.comp_hasDerivAt_of_eq t₀ hQ hQ₀.symm
  simp only [Function.comp_def] at hdet
  have hdet₀ : LinearMap.det (Q t₀).toLinearMap = 1 := by
    rw [hQ₀, ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.det_id]
  have hJ : (fun t ↦ √(LinearMap.det (Q t).toLinearMap)) = fun t ↦ (A t).toLinearMap.normDet := by
    funext t
    change √((A t).adjoint.comp (A t)).det = _
    rw [← (A t).normDet_sq]
    exact Real.sqrt_sq (A t).toLinearMap.normDet_nonneg
  have hd := hdet.sqrt (hdet₀.trans_ne one_ne_zero)
  rw [hJ] at hd
  refine hd.congr_deriv ?_
  simp only [hdet₀, Real.sqrt_one, mul_one, map_add, TauCeti.traceCLM_apply,
    ContinuousLinearMap.trace_adjoint, RCLike.conj_to_real]
  ring

/-- At the identity, the derivative of the area Jacobian on a plane is the trace of the
derivative after orthogonal projection onto that plane. -/
theorem hasDerivAt_normDet_domRestrict_of_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hA₀ : A t₀ = 1) :
    HasDerivAt (fun t ↦ ((A t).toLinearMap.domRestrict S).normDet)
      (LinearMap.trace ℝ E (S.starProjection.comp A').toLinearMap) t₀ := by
  let D (t : ℝ) := (A t).comp S.subtypeL
  have hD : HasDerivAt D (A'.comp S.subtypeL) t₀ := by
    simpa only [D, ContinuousLinearMap.comp_zero, add_zero] using
      hA.clm_comp (hasDerivAt_const t₀ S.subtypeL)
  have hD₀ : D t₀ = S.subtypeL := by
    change (A t₀).comp S.subtypeL = _
    rw [hA₀]
    rfl
  have hIso : Isometry (D t₀) := by
    rw [hD₀]
    exact isometry_subtypeVal
  have hd := hasDerivAt_normDet_of_isometry hD hIso
  refine hd.congr_deriv ?_
  rw [hD₀, Submodule.adjoint_subtypeL]
  change LinearMap.trace ℝ S
    ((S.orthogonalProjectionOnto : E →ₗ[ℝ] S) ∘ₗ A'.toLinearMap ∘ₗ S.subtype) = _
  rw [← LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' _ A'.toLinearMap]
  rfl

private theorem abs_pow_sub_one_le {u d : ℝ} (hd : |u - 1| ≤ d) (hu : |u| ≤ 2) (k : ℕ) :
    |u ^ k - 1| ≤ d * k * 2 ^ (k - 1) := by
  have h := abs_pow_sub_pow_le (a := u) (b := (1 : ℝ)) (n := k)
  simp only [one_pow, abs_one] at h
  have hm : max |u| 1 ≤ (2 : ℝ) := max_le hu (by norm_num)
  have hd0 := (abs_nonneg _).trans hd
  exact h.trans (by gcongr)

/-- Uniform first-order control of the Jacobian on a plane under a perturbation of the
identity of operator norm at most one. -/
theorem abs_normDet_domRestrict_one_add_sub_one_le
    {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (B : F →L[𝕜] F) (S : Submodule 𝕜 F) [FiniteDimensional 𝕜 S] (hB : ‖B‖ ≤ 1) :
    |(((1 : F →L[𝕜] F) + B).toLinearMap.domRestrict S).normDet - 1| ≤
      ‖B‖ * Module.finrank 𝕜 S * 2 ^ (Module.finrank 𝕜 S - 1) := by
  let f := ((1 : F →L[𝕜] F) + B).toLinearMap.domRestrict S
  have hl := f.pow_finrank_le_normDet_of_mul_norm_le (sub_nonneg.mpr hB) fun u ↦ by
    change (1 - ‖B‖) * ‖(u : F)‖ ≤ ‖(u : F) + B u‖
    have hu := norm_le_add_norm_add (u : F) (B u)
    linarith [B.le_opNorm (u : F)]
  have hu := f.normDet_le_pow_finrank_of_norm_le (c := 1 + ‖B‖) fun u ↦ by
    change ‖(u : F) + B u‖ ≤ (1 + ‖B‖) * ‖(u : F)‖
    rw [add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add_right (B.le_opNorm _) _)
  have hlo := abs_pow_sub_one_le (u := 1 - ‖B‖) (d := ‖B‖) (by simp)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hB)]; linarith [norm_nonneg B]) (Module.finrank 𝕜 S)
  have hup := abs_pow_sub_one_le (u := 1 + ‖B‖) (d := ‖B‖) (by simp)
    (by rw [abs_of_nonneg (by positivity)]; linarith) (Module.finrank 𝕜 S)
  apply abs_le.mpr
  exact ⟨(abs_le.mp hlo).1.trans (sub_le_sub_right hl _),
    (sub_le_sub_right hu _).trans (abs_le.mp hup).2⟩

end ContinuousLinearMap
