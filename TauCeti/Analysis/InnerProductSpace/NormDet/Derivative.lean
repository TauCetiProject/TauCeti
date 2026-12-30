/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix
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

Let `D s : U → V` be a curve of linear maps with `D' = B ∘ D` at a time `t`. Then `normDet (D s)`
has derivative `tr (P ∘ B) · normDet (D t)` at `t`, where `P` is the orthogonal projection onto the
range of `D t` (`ContinuousLinearMap.hasDerivAt_normDet_of_hasDerivAt_comp`). If `U = V` and `D t`
is invertible, then `P = 1` and this is Liouville's formula for `|det (D s)|`. The map `D t` need
not be injective: if it is not, `D s` shrinks some unit vector to size `o(s - t)`, and both sides
vanish.

Adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
formalization, commits
`2decfffcae50e5accd553d9ae986520ab2437a1a`,
`c796522d2e5923ab88447ab34cccab03995f048e`, and
`c6842a2473492459cd0b601de59a96c63c76f998`.
-/

public section

noncomputable section

open Asymptotics Filter Topology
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
  rw [hGramDet]
  exact normDet_eq_sqrt_det_adjoint_comp_self (A.comp i)

section NormDet

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- **The norm determinant is smooth at injective maps.** -/
theorem contDiffAt_normDet {n : ℕ∞ω} {A : U →L[ℝ] V} (hA : Function.Injective A) :
    ContDiffAt ℝ n (fun B : U →L[ℝ] V ↦ B.toLinearMap.normDet) A := by
  let b := stdOrthonormalBasis ℝ U
  have hd : ContDiff ℝ n fun B : U →L[ℝ] V ↦ (Matrix.gram ℝ fun i ↦ B (b i)).det :=
    .matrix_det fun i j ↦ by
      simp only [Matrix.gram_apply]
      exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)
  have hne : A.toLinearMap.normDet ≠ 0 := (A.toLinearMap.normDet_ne_zero_tfae.out 1 5).2 hA
  have h (B : U →L[ℝ] V) := B.toLinearMap.normDet_eq_sqrt_det_gram b
  rw [h, Real.sqrt_ne_zero'] at hne
  simp only [h]
  exact hd.contDiffAt.sqrt hne.ne'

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
  have hsq : LinearMap.det (A.adjoint ∘L A).toLinearMap = A.toLinearMap.normDet ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, _root_.id] using A.normDet_sq.symm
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

section LinearODE

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℝ → U →L[ℝ] V} {B : V →L[ℝ] V} {t : ℝ}

/-- If `D' = B ∘ D` at `t` and `D t` is not injective, the norm determinant of `D s` has derivative
`0` at `t`. -/
private theorem hasDerivAt_normDet_zero (hD : HasDerivAt D (B ∘L D t) t)
    (h : ¬ Function.Injective (D t)) : HasDerivAt (fun s ↦ (D s).toLinearMap.normDet) 0 t := by
  have h0 : (D t).toLinearMap.normDet = 0 := by
    by_contra h0
    exact h (((D t).toLinearMap.normDet_ne_zero_tfae.out 1 5).1 h0)
  -- A unit vector in the kernel of `D t`.
  obtain ⟨v, hv, hDv⟩ : ∃ v, ‖v‖ = 1 ∧ D t v = 0 := by
    obtain ⟨u, hu, hu0⟩ : ∃ u, D t u = 0 ∧ u ≠ 0 := by
      simpa [injective_iff_map_eq_zero] using h
    exact ⟨‖u‖⁻¹ • u, norm_smul_inv_norm (𝕜 := ℝ) hu0, by rw [map_smul, hu, smul_zero]⟩
  have : Nontrivial U := ⟨v, 0, by rintro rfl; simp at hv⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := U)).ne'
  have hlittle : (fun s ↦ D s v) =o[𝓝 t] fun s ↦ s - t := by
    simpa [hDv] using (hD.clm_apply (hasDerivAt_const t v)).isLittleO
  have hbound : ∀ᶠ s in 𝓝 t, ‖D s‖ < ‖D t‖ + 1 :=
    hD.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have hbig : (fun s ↦ (D s).toLinearMap.normDet) =O[𝓝 t] fun s ↦ D s v := by
    refine .of_bound ((‖D t‖ + 1) ^ n) (hbound.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (LinearMap.normDet_nonneg _), mul_comm]
    exact (D s).toLinearMap.normDet_le_norm_apply_mul_of_norm_eq_one hn hv fun w hw ↦
      ((D s).le_opNorm w).trans (by rw [hw, mul_one]; exact hs.le)
  rw [hasDerivAt_iff_isLittleO]
  simpa [h0] using hbig.trans_isLittleO hlittle

variable [FiniteDimensional ℝ V]

/-- **The derivative of the norm determinant along a linear differential equation.** If `D` has
derivative `B ∘ D t` at `t`, then `s ↦ normDet (D s)` has derivative `tr (P ∘ B) · normDet (D t)` at
`t`, where `P` is the orthogonal projection onto the range of `D t`. -/
theorem hasDerivAt_normDet_of_hasDerivAt_comp (hD : HasDerivAt D (B ∘L D t) t) :
    HasDerivAt (fun s ↦ (D s).toLinearMap.normDet)
      (LinearMap.trace ℝ V (((D t).range.starProjection ∘L B : V →L[ℝ] V) : V →ₗ[ℝ] V) *
        (D t).toLinearMap.normDet) t := by
  by_cases hinj : Function.Injective (D t)
  swap
  · refine (hasDerivAt_normDet_zero hD hinj).congr_deriv ?_
    have h0 : (D t).toLinearMap.normDet = 0 := by
      by_contra h0
      exact hinj (((D t).toLinearMap.normDet_ne_zero_tfae.out 1 5).1 h0)
    rw [h0, mul_zero]
  -- `L` is the Moore–Penrose inverse of `D t`: project onto the range, then invert `D t`.
  obtain ⟨e, he⟩ : ∃ e : U ≃ₗ[ℝ] (D t).range, ∀ u, ((e u : (D t).range) : V) = D t u :=
    ⟨LinearEquiv.ofInjective (D t).toLinearMap hinj, fun u ↦ LinearEquiv.ofInjective_apply _ u⟩
  let L : V →L[ℝ] U :=
    LinearMap.toContinuousLinearMap e.symm.toLinearMap ∘L (D t).range.orthogonalProjectionOnto
  have hLapp (y : V) : L y = e.symm ((D t).range.orthogonalProjectionOnto y) := rfl
  have hL : L ∘L D t = 1 := ContinuousLinearMap.ext fun u ↦ by
    have hu : (D t).range.orthogonalProjectionOnto (D t u) = e u := by
      rw [← he]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e u)
    exact (hLapp _).trans ((congrArg e.symm hu).trans (e.symm_apply_apply u))
  have hDL : D t ∘L L = (D t).range.starProjection := ContinuousLinearMap.ext fun y ↦
    (he (L y)).symm.trans (by rw [hLapp, e.apply_symm_apply, Submodule.starProjection_apply])
  have hself : IsSelfAdjoint (D t ∘L L) := by
    rw [hDL]
    exact isSelfAdjoint_starProjection _
  have htrace : LinearMap.trace ℝ U ((L ∘L B ∘L D t : U →L[ℝ] U) : U →ₗ[ℝ] U) =
      LinearMap.trace ℝ V (((D t ∘L L) ∘L B : V →L[ℝ] V) : V →ₗ[ℝ] V) :=
    -- Composition is associative by definition, which identifies the two middle terms.
    (LinearMap.trace_comp_comm' ((B : V →ₗ[ℝ] V) ∘ₗ (D t : U →ₗ[ℝ] V)) (L : V →ₗ[ℝ] U)).trans
      (LinearMap.trace_comp_comm' ((D t : U →ₗ[ℝ] V) ∘ₗ (L : V →ₗ[ℝ] U)) (B : V →ₗ[ℝ] V))
  rw [← hDL]
  refine ((hasFDerivAt_normDet hL hself).comp_hasDerivAt t hD).congr_deriv ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    TauCeti.traceCLM_apply, smul_eq_mul]
  exact (congrArg (_ * ·) htrace).trans (mul_comm _ _)

end LinearODE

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
  have hD : HasDerivAt (fun t ↦ (A t).comp S.subtypeL) (A' ∘L (A t₀).comp S.subtypeL) t₀ := by
    simpa only [hA₀, one_def, id_comp, comp_zero, add_zero] using
      hA.clm_comp (hasDerivAt_const t₀ S.subtypeL)
  have hd := hasDerivAt_normDet_of_hasDerivAt_comp hD
  have hnorm : (S.subtypeL : S →L[ℝ] E).toLinearMap.normDet = 1 := S.subtypeₗᵢ.normDet_eq_one
  have hrange : (S.subtypeL : S →L[ℝ] E).range = S := Submodule.range_subtype S
  simp only [hA₀, one_def, id_comp, hnorm, hrange, mul_one] at hd
  exact hd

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
