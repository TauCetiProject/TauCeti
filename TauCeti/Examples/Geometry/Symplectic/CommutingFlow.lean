/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# Defined composites of commuting flows on a cover of the punctured plane

Two Poisson-commuting Hamiltonians have commuting flows on rectangles of times: if `{g, f} = 0`
and `ψ_u(x)` and `φ_s(ψ_u(x))` are defined for every `u` between `0` and `t`, then
`ψ_t(φ_s(x))` is defined and equals `φ_s(ψ_t(x))`
(`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm`). This file shows, by an explicit
example, that the hypothesis along the segment of times cannot be weakened to the definedness of
the two composites `ψ_t(φ_s(x))` and `φ_s(ψ_t(x))`.

The example is the cotangent bundle of the universal cover of the punctured plane
`ℝ² ∖ {0} = ℂ ∖ {0}`. The exponential `exp : ℂ → ℂ ∖ {0}` is a universal covering
(`Complex.isCoveringMap_exp`), and its cotangent lift identifies the cotangent bundle of its
source with `ℂ × ℂ`, with coordinates `(w, p)`, carrying the pullback `Φ^* ω₀`
(`TauCeti.Examples.CommutingFlow.coverForm`) of the standard symplectic form
`ω₀ = dq₁ ∧ dp₁ + dq₂ ∧ dp₂` of `T^* ℝ² = ℂ × ℂ` along the covering map
`Φ(w, p) = (exp w, p)` (`TauCeti.Examples.CommutingFlow.coverMap`), symplectic by
`TauCeti.Examples.CommutingFlow.isSymplectic_coverForm`. Here `q = q₁ + i q₂` and
`p = p₁ + i p₂`.

* **The lifted momenta.** The momentum `p ↦ ⟪a, p⟫` in the direction `a ∈ ℂ` lifts to
  `(w, p) ↦ ⟪a, p⟫`, whose Hamiltonian vector field is `a e^{-w} ∂_w`
  (`TauCeti.Examples.CommutingFlow.hamiltonianVectorField_coverForm_inner`), the lift of the
  constant field `a` on the plane. Any two of them Poisson-commute
  (`TauCeti.Examples.CommutingFlow.isFirstIntegral_coverForm_inner`); in particular the lifts of
  `p₁ = Re p` and `p₂ = Im p` do.
* **Their flows.** Wherever it is defined, the flow of the lift of `⟪a, p⟫` lies over the
  translation `q ↦ q + t a` (`TauCeti.Examples.CommutingFlow.coverMap_flowOf_coverForm_inner`).
  So it is not defined beyond a time at which `exp w + t a` hits the puncture
  (`TauCeti.Examples.CommutingFlow.notMem_flowDomain_coverForm_inner`). When the line
  `exp w + t a` misses the origin, the flow is defined for all times and equals
  `t ↦ (w + log (1 + t a e^{-w}), p)` (`TauCeti.Examples.CommutingFlow.flowOf_coverForm_inner`).
* **Two routes around the puncture.** Start at `x = (log (-1 - I), 0)`, over `q = (-1, -1)`.
  Moving by `2` in `q₁` and then by `2` in `q₂` follows two sides of the square `[-1, 1]²`, and
  ends at `(log (-1 - I) + π * I, 0)` (`TauCeti.Examples.CommutingFlow.flowOf_im_flowOf_re`). The
  other order follows the other two sides and ends at `(log (-1 - I) - π * I, 0)`
  (`TauCeti.Examples.CommutingFlow.flowOf_re_flowOf_im`). Both composites are defined, both lie
  over `q = (1, 1)`, but they differ by `2π I`, since the two routes enclose the puncture
  (`TauCeti.Examples.CommutingFlow.exists_flowOf_flowOf_ne`). The hypothesis of
  `TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm` fails for this square: after moving by
  `1` in `q₂` the flow in `q₁` for time `2` would pass through the puncture, so it is undefined
  (`TauCeti.Examples.CommutingFlow.notMem_flowDomain_re_flowOf_im`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.44 (commuting flows, on the times where the composites are defined).
-/

public section

noncomputable section

open Complex Set
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Examples.CommutingFlow

/-! ### The phase space -/

/-- The covering map `Φ(w, p) = (exp w, p)` from `ℂ × ℂ` onto the cotangent bundle
`(ℂ ∖ {0}) × ℂ` of the punctured plane. -/
def coverMap (x : ℂ × ℂ) : ℂ × ℂ :=
  (exp x.1, x.2)

/-- The covering map `Φ` evaluates as `(w, p) ↦ (exp w, p)`. -/
@[simp]
theorem coverMap_apply (x : ℂ × ℂ) : coverMap x = (exp x.1, x.2) :=
  (rfl)

/-- The covering map `Φ` is smooth. -/
theorem contMDiff_coverMap : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ coverMap :=
  (contDiff_exp.comp contDiff_fst).prodMk contDiff_snd |>.contMDiff

/-- The derivative of `Φ` at `(w, p)` is `(a, b) ↦ (exp w * a, b)`. -/
theorem hasFDerivAt_coverMap (x : ℂ × ℂ) :
    HasFDerivAt coverMap
      ((exp x.1 • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
  (hasFDerivAt_fst.cexp).prodMk hasFDerivAt_snd

/-- The differential of `Φ` at `(w, p)` is `(a, b) ↦ (exp w * a, b)`, as a tangent vector. -/
theorem mvfderiv_coverMap_apply (x : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) coverMap x v = (exp x.1 * v.1, v.2) := by
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_coverMap x).fderiv, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  rw [NormedSpace.fromTangentSpace_apply]

/-- The symplectic form `Φ^* ω₀` on `ℂ × ℂ`, the pullback of the standard symplectic form
`ω₀ = dq₁ ∧ dp₁ + dq₂ ∧ dp₂` of `ℂ × ℂ = T^* ℝ²` along `Φ(w, p) = (exp w, p)`. -/
def coverForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback coverMap contMDiff_coverMap (stdSymplecticForm (V := ℂ)).constSmooth

/-- The form `Φ^* ω₀` evaluates as
`((a, b), (a', b')) ↦ ⟪exp w * a, b'⟫ - ⟪b, exp w * a'⟫` at `(w, p)`. -/
theorem eval₂_coverForm (x : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    coverForm.eval₂ x v w = ⟪exp x.1 * v.1, w.2⟫_ℝ - ⟪v.2, exp x.1 * w.1⟫_ℝ := by
  rw [coverForm, SmoothForm.eval₂_mpullback, SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    mvfderiv_coverMap_apply, mvfderiv_coverMap_apply, stdSymplecticForm_apply]

/-- The form `Φ^* ω₀` is symplectic. -/
theorem isSymplectic_coverForm : coverForm.IsSymplectic := by
  refine ⟨(SymplecticForm.isClosed_constSmooth _).mpullback _ contMDiff_coverMap,
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x v hv ↦ ?_⟩
  -- Pair `v` with `(0, exp w * v₁)` and with `(-(exp w)⁻¹ * v₂, 0)`.
  have h1 := (eval₂_coverForm x v (0, exp x.1 * v.1)).symm.trans (hv _)
  have h2 := (eval₂_coverForm x v (-(exp x.1)⁻¹ * v.2, 0)).symm.trans (hv _)
  have hv1 : v.1 = 0 := by
    simpa [exp_ne_zero] using h1
  have hv2 : v.2 = 0 := by
    simpa [exp_ne_zero] using h2
  exact Prod.ext hv1 hv2

/-! ### The lifted momenta and their Hamiltonian vector fields -/

/-- The differential of the lifted momentum `(w, p) ↦ ⟪a, p⟫` is `(v₁, v₂) ↦ ⟪a, v₂⟫`. -/
private theorem mvfderiv_inner_snd_apply (a : ℂ) (x : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun y : ℂ × ℂ ↦ ⟪a, y.2⟫_ℝ) x v = ⟪a, v.2⟫_ℝ := by
  have h : HasFDerivAt (fun y : ℂ × ℂ ↦ ⟪a, y.2⟫_ℝ)
      ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
    ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  rw [mvfderiv_eq_fderiv_apply, h.fderiv]
  exact innerSL_apply_apply ℝ a _

/-- The lifted momentum `(w, p) ↦ ⟪a, p⟫` is smooth. -/
private theorem contMDiff_inner_snd (a : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (fun y : ℂ × ℂ ↦ ⟪a, y.2⟫_ℝ) :=
  (ContDiff.inner ℝ contDiff_const contDiff_snd).contMDiff

/-- **The lifted momentum `⟪a, p⟫` generates `a e^{-w} ∂_w`.** For the form `Φ^* ω₀`, the
Hamiltonian vector field of `(w, p) ↦ ⟪a, p⟫` is `(w, p) ↦ (a * exp (-w), 0)`. -/
theorem hamiltonianVectorField_coverForm_inner (a : ℂ) :
    coverForm.hamiltonianVectorField (fun y ↦ ⟪a, y.2⟫_ℝ) =
      fun y ↦ ((a * exp (-y.1), 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ) y) := by
  refine (isSymplectic_coverForm.isNondegenerate.isHamiltonianVectorField_iff_eq.1
    (SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_)).symm
  refine (eval₂_coverForm x _ v).trans ((mvfderiv_inner_snd_apply a x v).trans ?_).symm
  simp [mul_left_comm (exp x.1), ← exp_add]

/-- Any two lifted momenta `⟪a, p⟫` and `⟪b, p⟫` Poisson-commute for `Φ^* ω₀`. -/
theorem isFirstIntegral_coverForm_inner (a b : ℂ) :
    coverForm.IsFirstIntegral (fun y ↦ ⟪a, y.2⟫_ℝ) (fun y ↦ ⟪b, y.2⟫_ℝ) := by
  rw [SmoothTwoForm.isFirstIntegral_iff_mvfderiv]
  intro x
  rw [mvfderiv_inner_snd_apply, hamiltonianVectorField_coverForm_inner]
  simp

/-! ### The flows of the lifted momenta -/

/-- The Hamiltonian vector field of a lifted momentum is a `C¹` section of the tangent bundle. -/
private theorem contMDiff_hamiltonianVectorField_coverForm_inner (a : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent 1 fun y ↦
      (⟨y, coverForm.hamiltonianVectorField (fun y ↦ ⟪a, y.2⟫_ℝ) y⟩ :
        TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
  isSymplectic_coverForm.isNondegenerate.contMDiff_hamiltonianVectorField (by simp)
    ((contMDiff_inner_snd a).of_le (by simp))

/-- `1 + t c` lies in the slit plane for every real `t` when `c` is not real. -/
private theorem one_add_mul_mem_slitPlane {c : ℂ} (hc : c.im ≠ 0) (t : ℝ) :
    1 + t * c ∈ slitPlane := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact mem_slitPlane_iff.2 (Or.inr (by simpa [ht] using hc))

/-- The explicit integral curve `t ↦ (w + log (1 + t a e^{-w}), p)` of the Hamiltonian vector
field of `⟪a, p⟫` through `(w, p)`, when `a e^{-w}` is not real. -/
theorem isMIntegralCurve_coverForm_inner (a : ℂ) {x : ℂ × ℂ} (hx : (a * exp (-x.1)).im ≠ 0) :
    IsMIntegralCurve (fun t : ℝ ↦ ((x.1 + log (1 + t * (a * exp (-x.1))), x.2) : ℂ × ℂ))
      (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ) := by
  rw [hamiltonianVectorField_coverForm_inner]
  refine isMIntegralCurve_iff_isMIntegralCurveOn.2
    (isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t _ ↦ ?_)
  set c := a * exp (-x.1)
  have hmem := one_add_mul_mem_slitPlane hx t
  have hne : (1 + t * c : ℂ) ≠ 0 := slitPlane_ne_zero hmem
  have hlog : HasDerivAt (fun s : ℝ ↦ x.1 + log (1 + s * c)) (c / (1 + t * c)) t := by
    simpa using ((((hasDerivAt_id t).ofReal_comp).mul_const c).const_add 1).clog_real
      hmem |>.const_add x.1
  refine (HasDerivAt.prodMk hlog (hasDerivAt_const t x.2)).hasDerivWithinAt.congr_deriv ?_
  simp only [Prod.mk.injEq, and_true]
  rw [neg_add, exp_add, exp_neg (log _), exp_log hne, div_eq_mul_inv, mul_assoc]

/-- **The flow of the lifted momentum `⟪a, p⟫`.** If `a e^{-w}` is not real, that is, if the line
`exp w + t a` misses the origin, the Hamiltonian flow of `⟪a, p⟫` for `Φ^* ω₀` through `(w, p)` is
defined for all times, and at time `t` it is `(w + log (1 + t a e^{-w}), p)`. -/
theorem flowOf_coverForm_inner (a : ℂ) {x : ℂ × ℂ} (hx : (a * exp (-x.1)).im ≠ 0) (t : ℝ) :
    (t, x) ∈ flowDomain (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ) ∧
      flowOf (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ) t x =
        (x.1 + log (1 + t * (a * exp (-x.1))), x.2) := by
  have hγ := (isMIntegralCurve_coverForm_inner a hx).isMIntegralCurveOn (Ioo (-|t| - 1) (|t| + 1))
  have h0 : (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) := ⟨by linarith [abs_nonneg t], by
    linarith [abs_nonneg t]⟩
  have ht : t ∈ Ioo (-|t| - 1) (|t| + 1) := ⟨by linarith [neg_abs_le t], by
    linarith [le_abs_self t]⟩
  have hx0 : ((x.1 + log (1 + ((0 : ℝ) : ℂ) * (a * exp (-x.1))), x.2) : ℂ × ℂ) = x := by simp
  have hv := contMDiff_hamiltonianVectorField_coverForm_inner a
  refine ⟨mem_flowDomain.2 (hγ.subset_maximalIntegralCurveInterval h0 hx0 ht), ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve hv h0 hx0 ht

/-- **The flow of `⟪a, p⟫` covers the translation by `a`.** Wherever it is defined, the
Hamiltonian flow of `⟪a, p⟫` for `Φ^* ω₀` lies over the translation `(q, p) ↦ (q + t a, p)` of
`T^* ℝ²`: `Φ (φ_t x) = Φ x + (t a, 0)`. -/
theorem coverMap_flowOf_coverForm_inner (a : ℂ) {t : ℝ} {x : ℂ × ℂ}
    (ht : (t, x) ∈ flowDomain (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ)) :
    coverMap (flowOf (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ) t x) =
      coverMap x + (t * a, 0) := by
  set X := coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ
  set S := {s : ℝ | (s, x) ∈ flowDomain X}
  have hS : S = maximalIntegralCurveInterval X x := Set.ext fun _ ↦ mem_flowDomain
  have hSo : IsOpen S := hS ▸ isOpen_maximalIntegralCurveInterval
  have hSc : IsPreconnected S := hS ▸ ordConnected_maximalIntegralCurveInterval.isPreconnected
  have hv := contMDiff_hamiltonianVectorField_coverForm_inner a
  have hγ := isMIntegralCurveOn_iff_isIntegralCurveOn.1 (isMIntegralCurveOn_flowOf hv x)
  -- Along the flow, `Φ` moves with the constant velocity `(a, 0)`.
  have hderiv (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun s ↦ coverMap (flowOf X s x)) ((a, 0) : ℂ × ℂ) s := by
    have h := (hasFDerivAt_coverMap _).comp_hasDerivAt s ((hγ s hs).hasDerivAt (hSo.mem_nhds hs))
    refine h.congr_deriv ?_
    simp only [hamiltonianVectorField_coverForm_inner]
    simp [mul_left_comm _ a, ← exp_add]
  have hlin (s : ℝ) : HasDerivAt (fun s : ℝ ↦ coverMap x + ((s * a : ℂ), (0 : ℂ)))
      ((a, 0) : ℂ × ℂ) s := by
    simpa using (HasDerivAt.prodMk (((hasDerivAt_id s).ofReal_comp).mul_const a)
      (hasDerivAt_const s (0 : ℂ))).const_add (coverMap x)
  have h0 : (0 : ℝ) ∈ S := hS ▸ zero_mem_maximalIntegralCurveInterval_of_mem (mem_flowDomain.1 ht)
  refine hSo.eqOn_of_deriv_eq hSc (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (hlin s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv.trans (hlin s).deriv.symm) h0 ?_ ht
  simp

/-- **The flow of `⟪a, p⟫` cannot cross the puncture.** If the line `exp w + s a` passes through
the origin at a time `s` between `0` and `t`, then the Hamiltonian flow of `⟪a, p⟫` for
`Φ^* ω₀` through `(w, p)` is not defined at time `t`. -/
theorem notMem_flowDomain_coverForm_inner (a : ℂ) {s t : ℝ} {x : ℂ × ℂ} (hs : s ∈ uIcc 0 t)
    (hx : exp x.1 + s * a = 0) :
    (t, x) ∉ flowDomain (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ) := by
  intro ht
  have h0 := zero_mem_maximalIntegralCurveInterval_of_mem (mem_flowDomain.1 ht)
  have hs' : (s, x) ∈ flowDomain (coverForm.hamiltonianVectorField fun y ↦ ⟪a, y.2⟫_ℝ) :=
    mem_flowDomain.2 (ordConnected_maximalIntegralCurveInterval.uIcc_subset h0
      (mem_flowDomain.1 ht) hs)
  have h := congrArg Prod.fst (coverMap_flowOf_coverForm_inner a hs')
  simp only [coverMap_apply, Prod.fst_add, hx] at h
  exact exp_ne_zero _ h

/-! ### The coordinate momenta `p₁` and `p₂` -/

private theorem re_eq_inner : (fun y : ℂ × ℂ ↦ y.2.re) = fun y ↦ ⟪(1 : ℂ), y.2⟫_ℝ :=
  funext fun y ↦ by simp [Complex.inner]

private theorem im_eq_inner : (fun y : ℂ × ℂ ↦ y.2.im) = fun y ↦ ⟪I, y.2⟫_ℝ :=
  funext fun y ↦ by simp [Complex.inner]

/-- The lift of `p₁` generates `e^{-w} ∂_w`, the lift of `∂_{q₁}`. -/
theorem hamiltonianVectorField_coverForm_re :
    coverForm.hamiltonianVectorField (fun y ↦ y.2.re) =
      fun y ↦ ((exp (-y.1), 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ) y) := by
  rw [re_eq_inner, hamiltonianVectorField_coverForm_inner]
  simp only [one_mul]
  -- The two sides differ only in the types `ℂ × ℂ` and `TangentSpace 𝓘(ℝ, ℂ × ℂ) y` of the pair.
  rfl

/-- The lift of `p₂` generates `i e^{-w} ∂_w`, the lift of `∂_{q₂}`. -/
theorem hamiltonianVectorField_coverForm_im :
    coverForm.hamiltonianVectorField (fun y ↦ y.2.im) =
      fun y ↦ ((I * exp (-y.1), 0) : TangentSpace 𝓘(ℝ, ℂ × ℂ) y) := by
  rw [im_eq_inner, hamiltonianVectorField_coverForm_inner]

/-- The lifts of `p₁` and `p₂` Poisson-commute, so they satisfy the hypotheses of
`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm`. -/
theorem isFirstIntegral_coverForm_re_im :
    coverForm.IsFirstIntegral (fun y ↦ y.2.re) (fun y ↦ y.2.im) := by
  rw [re_eq_inner, im_eq_inner]
  exact isFirstIntegral_coverForm_inner 1 I

/-! ### Two routes around the puncture -/

private theorem neg_one_sub_I_ne_zero : (-1 - I : ℂ) ≠ 0 := by
  simp [Complex.ext_iff]

private theorem exp_neg_log_neg_one_sub_I : exp (-log (-1 - I)) = (-1 + I) / 2 := by
  rw [exp_neg, exp_log neg_one_sub_I_ne_zero]
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (-1 / 2 : ℂ) * I_sq

/-- **Moving by `2` in `q₁` and then by `2` in `q₂`.** From the point `(log (-1 - I), 0)`, which
lies over `(q, p) = ((-1, -1), 0)`, the flow of the lift of `p₁` is defined at time `2`, the flow
of the lift of `p₂` is then defined at time `2`, and the composite ends at
`(log (-1 - I) + π * I, 0)`. -/
theorem flowOf_im_flowOf_re :
    (2, ((log (-1 - I), 0) : ℂ × ℂ)) ∈
        flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.re) ∧
      (2, flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) 2 (log (-1 - I), 0)) ∈
        flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.im) ∧
      flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) 2
          (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) 2 (log (-1 - I), 0)) =
        (log (-1 - I) + π * I, 0) := by
  rw [re_eq_inner, im_eq_inner]
  obtain ⟨h₁, e₁⟩ := flowOf_coverForm_inner 1 (x := (log (-1 - I), 0))
    (by rw [exp_neg_log_neg_one_sub_I]; norm_num) 2
  have hA : (1 : ℂ) + ((2 : ℝ) : ℂ) * (1 * exp (-log (-1 - I))) = I := by
    rw [exp_neg_log_neg_one_sub_I]
    push_cast
    ring
  rw [e₁]
  simp only [hA, log_I]
  have hB : exp (-(log (-1 - I) + π / 2 * I)) = (-1 + I) / 2 * -I := by
    rw [neg_add, exp_add, exp_neg_log_neg_one_sub_I, exp_neg, exp_pi_div_two_mul_I, inv_I]
  obtain ⟨h₂, e₂⟩ := flowOf_coverForm_inner I (x := (log (-1 - I) + π / 2 * I, 0))
    (by rw [hB]; norm_num) 2
  have hC : (1 : ℂ) + ((2 : ℝ) : ℂ) * (I * exp (-(log (-1 - I) + π / 2 * I))) = I := by
    rw [hB]
    push_cast
    linear_combination (1 - I) * I_sq
  refine ⟨h₁, h₂, ?_⟩
  rw [e₂]
  simp only [hC, log_I]
  ext <;> simp
  ring

/-- **Moving by `2` in `q₂` and then by `2` in `q₁`.** From the point `(log (-1 - I), 0)`, the
flow of the lift of `p₂` is defined at time `2`, the flow of the lift of `p₁` is then defined at
time `2`, and the composite ends at `(log (-1 - I) - π * I, 0)`. -/
theorem flowOf_re_flowOf_im :
    (2, ((log (-1 - I), 0) : ℂ × ℂ)) ∈
        flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.im) ∧
      (2, flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) 2 (log (-1 - I), 0)) ∈
        flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.re) ∧
      flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) 2
          (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) 2 (log (-1 - I), 0)) =
        (log (-1 - I) - π * I, 0) := by
  rw [re_eq_inner, im_eq_inner]
  obtain ⟨h₁, e₁⟩ := flowOf_coverForm_inner I (x := (log (-1 - I), 0))
    (by rw [exp_neg_log_neg_one_sub_I]; norm_num) 2
  have hA : (1 : ℂ) + ((2 : ℝ) : ℂ) * (I * exp (-log (-1 - I))) = -I := by
    rw [exp_neg_log_neg_one_sub_I]
    push_cast
    linear_combination I_sq
  rw [e₁]
  simp only [hA, log_neg_I]
  have hB : exp (-(log (-1 - I) + -(π / 2) * I)) = (-1 + I) / 2 * I := by
    rw [neg_add, exp_add, exp_neg_log_neg_one_sub_I, neg_mul, neg_neg, exp_pi_div_two_mul_I]
  obtain ⟨h₂, e₂⟩ := flowOf_coverForm_inner 1 (x := (log (-1 - I) + -(π / 2) * I, 0))
    (by rw [hB]; norm_num) 2
  have hC : (1 : ℂ) + ((2 : ℝ) : ℂ) * (1 * exp (-(log (-1 - I) + -(π / 2) * I))) = -I := by
    rw [hB]
    push_cast
    linear_combination I_sq
  refine ⟨h₁, h₂, ?_⟩
  rw [e₂]
  simp only [hC, log_neg_I]
  ext <;> simp
  ring

/-- **Defined composites of Poisson-commuting flows need not agree.** There are a point `x` and
times `s`, `t` for which both composites of the flows of the lifts of `p₁` and `p₂` are defined,
lie over the same point of `T^* ℝ²`, and are different. So
`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm` fails if its hypothesis along the segment
of times is replaced by the definedness of the two composites. -/
theorem exists_flowOf_flowOf_ne :
    ∃ (x : ℂ × ℂ) (s t : ℝ),
      (s, x) ∈ flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.re) ∧
      (t, flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) s x) ∈
        flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.im) ∧
      (t, x) ∈ flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.im) ∧
      (s, flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) t x) ∈
        flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.re) ∧
      coverMap (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) t
          (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) s x)) =
        coverMap (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) s
          (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) t x)) ∧
      flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) t
          (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) s x) ≠
        flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.re) s
          (flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) t x) := by
  obtain ⟨h₁, h₂, e⟩ := flowOf_im_flowOf_re
  obtain ⟨h₃, h₄, e'⟩ := flowOf_re_flowOf_im
  refine ⟨(log (-1 - I), 0), 2, 2, h₁, h₂, h₃, h₄, ?_, ?_⟩ <;> rw [e, e']
  · simp [sub_eq_add_neg, exp_add, exp_neg, exp_pi_mul_I]
  · intro h
    have him := congrArg (fun z : ℂ × ℂ ↦ z.1.im) h
    simp only [add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at him
    linarith [Real.pi_pos]

/-- **The hypothesis of `flowOf_flowOf_comm` fails along the square.** From
`(log (-1 - I), 0)`, the flow of the lift of `p₂` for time `1` reaches a point over
`(q, p) = ((-1, 0), 0)`. From there the flow of the lift of `p₁` is not defined at time `2`: it
would cross the cotangent fibre over the puncture `q = 0` at time `1`. -/
theorem notMem_flowDomain_re_flowOf_im :
    (2, flowOf (coverForm.hamiltonianVectorField fun y ↦ y.2.im) 1 (log (-1 - I), 0)) ∉
      flowDomain (coverForm.hamiltonianVectorField fun y ↦ y.2.re) := by
  rw [re_eq_inner, im_eq_inner]
  obtain ⟨h₁, -⟩ := flowOf_coverForm_inner I (x := (log (-1 - I), 0))
    (by rw [exp_neg_log_neg_one_sub_I]; norm_num) 1
  have hc := congrArg Prod.fst (coverMap_flowOf_coverForm_inner I h₁)
  simp only [coverMap_apply, Prod.fst_add, exp_log neg_one_sub_I_ne_zero] at hc
  refine notMem_flowDomain_coverForm_inner 1 (s := 1) (mem_uIcc.2 (Or.inl ⟨zero_le_one,
    one_le_two⟩)) ?_
  rw [hc]
  push_cast
  ring

end TauCeti.Examples.CommutingFlow
