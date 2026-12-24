/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Jacobians at isometries and on subspaces

The derivative of the norm determinant at a linear isometry is the trace of the variation
composed with the adjoint isometry. On a subspace, a Gram determinant on the full domain
expresses the norm determinant of the restricted map. A uniform first-order bound controls
the plane Jacobian of `1 + B` when `‖B‖ ≤ 1`.

At an injective map `A` the norm determinant is smooth (`ContinuousLinearMap.contDiffAt_normDet`),
and its derivative is `H ↦ normDet A * trace (L ∘ H)` with `L` the Moore–Penrose inverse of `A`
(`ContinuousLinearMap.hasFDerivAt_normDet`).

Adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
formalization, commits
`2decfffcae50e5accd553d9ae986520ab2437a1a`,
`c796522d2e5923ab88447ab34cccab03995f048e`, and
`c6842a2473492459cd0b601de59a96c63c76f998`.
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
  have hGram : (A.comp i).adjoint.comp (A.comp i) = 1 + (p.comp Q).comp i := by
    rw [ContinuousLinearMap.adjoint_comp, S.adjoint_subtypeL]
    ext u
    simp [Q, i, p]
  have hdet := LinearMap.det_one_add_comp_comm i.toLinearMap (p.comp Q).toLinearMap
  have hGramDet : LinearMap.det ((1 : F →L[ℝ] F) + S.starProjection * Q).toLinearMap =
      ((A.comp i).adjoint.comp (A.comp i)).det := by
    rw [hGram]
    exact hdet
  rw [hGramDet, ← (A.comp i).normDet_sq]
  exact (Real.sqrt_sq (A.toLinearMap.domRestrict S).normDet_nonneg).symm

/-- A linear map `A` that is injective on a finite-dimensional space has a left inverse `L` for
which `A ∘ L` is the orthogonal projection onto the range of `A`: the Moore–Penrose inverse
of `A`. -/
theorem exists_comp_eq_one_and_comp_eq_starProjection_range
    {𝕜 U V : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U] [FiniteDimensional 𝕜 U]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {A : U →L[𝕜] V} (hA : Function.Injective A) :
    ∃ L : V →L[𝕜] U, L ∘L A = 1 ∧ A ∘L L = A.range.starProjection := by
  let e : U ≃L[𝕜] A.range := (LinearEquiv.ofInjective A.toLinearMap hA).toContinuousLinearEquiv
  have he (u : U) : (e u : V) = A u := rfl
  refine ⟨(e.symm : A.range →L[𝕜] U) ∘L A.range.orthogonalProjectionOnto, ?_, ?_⟩
  · ext u
    simp [← he]
  · ext v
    simp [← he]

section NormDet

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The norm determinant is the square root of the Gram determinant `det (B† B)`. -/
theorem normDet_eq_sqrt_det_adjoint_comp_self (B : U →L[ℝ] V) :
    B.toLinearMap.normDet = √(B.adjoint ∘L B).det := by
  rw [← B.normDet_sq]
  exact (Real.sqrt_sq B.toLinearMap.normDet_nonneg).symm

/-- **The norm determinant is smooth at injective maps.** -/
theorem contDiffAt_normDet {n : ℕ∞ω} {A : U →L[ℝ] V} (hA : Function.Injective A) :
    ContDiffAt ℝ n (fun B : U →L[ℝ] V ↦ B.toLinearMap.normDet) A := by
  have hd : ContDiff ℝ n fun B : U →L[ℝ] V ↦ (B.adjoint ∘L B).det :=
    (contDiff_det (𝕜 := ℝ) (E := U)).comp (contDiff_id.clm_adjoint.clm_comp contDiff_id)
  have hne : A.toLinearMap.normDet ≠ 0 := (A.toLinearMap.normDet_ne_zero_tfae.out 1 5).2 hA
  simp only [normDet_eq_sqrt_det_adjoint_comp_self]
  refine hd.contDiffAt.sqrt ?_
  rw [← A.normDet_sq]
  exact pow_ne_zero 2 hne

/-- **Jacobi's formula for the norm determinant.** Let `L` be a left inverse of `A : U → V` for
which `A ∘ L` is self-adjoint, that is, the Moore–Penrose inverse of an injective `A`. Then the
derivative of `B ↦ normDet B` at `A` is `H ↦ normDet A * trace (L ∘ H)`. -/
theorem hasFDerivAt_normDet {A : U →L[ℝ] V} {L : V →L[ℝ] U} (hL : L ∘L A = 1)
    (hAL : IsSelfAdjoint (A ∘L L)) :
    HasFDerivAt (fun B : U →L[ℝ] V ↦ B.toLinearMap.normDet)
      (A.toLinearMap.normDet • (TauCeti.traceCLM ℝ U).comp (compL ℝ U V U L)) A := by
  have hinj : Function.Injective A := Function.LeftInverse.injective (g := L) fun u ↦ congr($hL u)
  have hne : A.toLinearMap.normDet ≠ 0 := (A.toLinearMap.normDet_ne_zero_tfae.out 1 5).2 hinj
  have hAL' : L.adjoint ∘L A.adjoint = A ∘L L := by
    rw [← adjoint_comp]
    exact hAL.adjoint_eq
  -- `L L†` is the inverse of `A† A`.
  have hLLA : (L ∘L L.adjoint) ∘L A.adjoint = L := by
    rw [comp_assoc, hAL', ← comp_assoc, hL, one_def, id_comp]
  have hinv : (A.adjoint ∘L A) ∘L (L ∘L L.adjoint) = 1 :=
    comp_eq_one_comm.1 (by rw [← comp_assoc, hLLA, hL])
  have hQ : HasFDerivAt (fun B : U →L[ℝ] V ↦ B.adjoint ∘L B) _ A :=
    (hasFDerivAt_id A).clm_adjoint.clm_comp (hasFDerivAt_id A)
  have hdet := HasFDerivAt.comp (f := fun B : U →L[ℝ] V ↦ B.adjoint ∘L B) A
    (hasFDerivAt_det_of_comp_eq_one hinv) hQ
  have hsq : LinearMap.det (A.adjoint ∘L A).toLinearMap = A.toLinearMap.normDet ^ 2 :=
    A.normDet_sq.symm
  have hd := hdet.sqrt (by
    rw [Function.comp_apply, hsq]
    exact pow_ne_zero 2 hne)
  simp only [normDet_eq_sqrt_det_adjoint_comp_self]
  refine hd.congr_fderiv ?_
  ext H
  have h₁ : TauCeti.traceCLM ℝ U ((L ∘L L.adjoint) ∘L A.adjoint ∘L H) =
      TauCeti.traceCLM ℝ U (L ∘L H) := by
    rw [← comp_assoc, hLLA]
  have h₂ : TauCeti.traceCLM ℝ U ((L ∘L L.adjoint) ∘L H.adjoint ∘L A) =
      TauCeti.traceCLM ℝ U (L ∘L H) := by
    have hadj : (L ∘L L.adjoint) ∘L H.adjoint ∘L A =
        ((A.adjoint ∘L H) ∘L (L ∘L L.adjoint)).adjoint := by
      simp only [adjoint_comp, adjoint_adjoint, comp_assoc]
    rw [hadj, TauCeti.traceCLM_apply, trace_adjoint, RCLike.conj_to_real, ← TauCeti.traceCLM_apply,
      traceCLM_comp_comm, h₁]
  simp only [id_eq] at h₁ h₂ ⊢
  simp only [_root_.smul_apply, comp_apply, _root_.add_apply, compL_apply, flip_apply,
    adjointRealCLM_apply, map_add, smul_eq_mul, Function.comp_apply, hsq,
    Real.sqrt_sq A.toLinearMap.normDet_nonneg, h₁, h₂, id_apply]
  field_simp
  ring

end NormDet

/-- At a linear isometry, the derivative of the geometric Jacobian is the trace of the
derivative composed with the adjoint of the isometry. -/
theorem hasDerivAt_normDet_of_isometry
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : ℝ → U →L[ℝ] V} {A' : U →L[ℝ] V} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hA₀ : Isometry (A t₀)) :
    HasDerivAt (fun t ↦ (A t).toLinearMap.normDet)
      (LinearMap.trace ℝ U ((A t₀).adjoint.comp A').toLinearMap) t₀ := by
  have hL : (A t₀).adjoint ∘L A t₀ = 1 := (isometry_iff_adjoint_comp_self (A t₀)).1 hA₀
  have hdet : (A t₀).toLinearMap.normDet = 1 :=
    (⟨(A t₀).toLinearMap, (AddMonoidHomClass.isometry_iff_norm _).1 hA₀⟩ :
      U →ₗᵢ[ℝ] V).normDet_eq_one
  have hself : IsSelfAdjoint (A t₀ ∘L (A t₀).adjoint) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
  refine ((hasFDerivAt_normDet hL hself).comp_hasDerivAt t₀ hA).congr_deriv ?_
  simp [hdet]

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
    simp only [D, hA₀, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hIso : Isometry (D t₀) := by
    rw [hD₀]
    exact isometry_subtypeVal
  have hd := hasDerivAt_normDet_of_isometry hD hIso
  refine hd.congr_deriv ?_
  rw [hD₀, Submodule.adjoint_subtypeL]
  simp only [Submodule.starProjection, ContinuousLinearMap.toLinearMap_comp]
  rw [← LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' _ A'.toLinearMap]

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
    simp only [f, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      add_apply, one_apply_eq_self, ← Submodule.norm_coe]
    have hu := norm_le_add_norm_add (u : F) (B u)
    linarith [B.le_opNorm (u : F)]
  have hu := f.normDet_le_pow_finrank_of_norm_le (c := 1 + ‖B‖) fun u ↦ by
    simp only [f, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      add_apply, one_apply_eq_self, ← Submodule.norm_coe]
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
