/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.StandardCompatible
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Topology.Order.Interval.Basic

/-!
# Example: Poisson-commuting flows that do not commute around a puncture

Poisson-commuting Hamiltonian flows commute on rectangles of times: if `φ` and `ψ` are the
maximal flows of `f` and `g` with `{g, f} = 0` and `φ_s (ψ_u x)` is defined for every `u` between
`0` and `t`, then `ψ_t (φ_s x)` is defined and equals `φ_s (ψ_t x)`
(`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm`). This file shows that the hypothesis on
the whole segment of times cannot be replaced by the definedness of the two composites: on the
cotangent bundle of the universal cover of the punctured plane, the lifts of the two momenta
`p₁` and `p₂` Poisson-commute, both composites are defined, and they differ.

**The phase space.** The exponential `ζ ↦ exp ζ` is the universal covering of the punctured plane
`ℂ ∖ {0} = ℝ² ∖ {0}`. Its cotangent bundle is identified with `ℂ × ℂ`, a point `(ζ, p)` being the
covector at `ζ` that is the pullback of the momentum `p ∈ ℝ²` at `exp ζ`. In these coordinates
the canonical symplectic form is the pullback of the standard symplectic form
`ω₀ = dq₁ ∧ dp₁ + dq₂ ∧ dp₂` of `T*ℝ² = ℂ × ℂ` along the covering map
`(ζ, p) ↦ (exp ζ, p)` (`TauCeti.Examples.CommutingFlow.expCover`). We take this pulled-back form
`TauCeti.Examples.CommutingFlow.expCoverForm` as the definition; it is symplectic
(`TauCeti.Examples.CommutingFlow.isSymplectic_expCoverForm`), since the differential of the
covering map is invertible everywhere.

**The momenta and their flows.** For `c ∈ ℂ`, the momentum `⟪c, p⟫` (so `p₁` for `c = 1` and
`p₂` for `c = I`) has the Hamiltonian vector field `(c exp(-ζ), 0)`
(`TauCeti.Examples.CommutingFlow.hamiltonianVectorField_expCoverForm_inner_snd`), the lift of the
constant field `c ∂_q` downstairs, and any two momenta Poisson-commute
(`TauCeti.Examples.CommutingFlow.isFirstIntegral_expCoverForm_inner_snd`). Along its flow the
momentum is constant and the base point `exp ζ` moves on the straight line `exp ζ + t c`
(`TauCeti.Examples.CommutingFlow.expCover_flowOf`), so the flow is undefined at every time at which
this line has passed through the origin
(`TauCeti.Examples.CommutingFlow.notMem_flowDomain_of_exp_add_mul_eq_zero`). Conversely, when
multiplying by some `a` moves the segment of this line up to time `t` into the slit plane, a branch
of `log` lifts the segment, and the flow is defined up to time `t`
(`TauCeti.Examples.CommutingFlow.flowOf_expCoverForm_inner_snd`).

**The square around the puncture.** Start at `(ζ, p)` over the corner `-1 - I`. Moving by `2` in
`q₁` and then by `2` in `q₂` runs along the lower and right sides of the square `[-1, 1]²`, and
ends at `(ζ + π I, p)`; the other order runs along the left and upper sides and ends at
`(ζ - π I, p)` (`TauCeti.Examples.CommutingFlow.flowOf_I_flowOf_one`,
`TauCeti.Examples.CommutingFlow.flowOf_one_flowOf_I`). Both lie over the opposite corner `1 + I`,
but they are different lifts, differing by the deck transformation `ζ ↦ ζ + 2π I`, because the two
routes enclose the puncture. The rectangle hypothesis fails: moving by `1` in `q₂` leads over `-1`,
from where moving by `2` in `q₁` runs through the origin
(`TauCeti.Examples.CommutingFlow.notMem_flowDomain_one_flowOf_I`). Hence the commutation of
Poisson-commuting flows quantified only over the points where both composites are defined is false
(`TauCeti.Examples.CommutingFlow.not_forall_flowOf_flowOf_comm`).

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (commuting flows of involutive integrals).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.44 (commuting flows of commuting vector fields).
-/

public section

noncomputable section

open Complex Set
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Examples.CommutingFlow

/-! ### The covering map and the symplectic form -/

/-- The covering map `(ζ, p) ↦ (exp ζ, p)` of the punctured cotangent bundle
`(ℂ ∖ {0}) × ℂ ⊆ T*ℝ²` by `ℂ × ℂ`, the exponential on positions and the identity on momenta. -/
def expCover (x : ℂ × ℂ) : ℂ × ℂ :=
  (exp x.1, x.2)

@[simp]
theorem expCover_apply (x : ℂ × ℂ) : expCover x = (exp x.1, x.2) :=
  (rfl)

/-- The covering map is smooth. -/
theorem contMDiff_expCover : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ expCover :=
  ((contDiff_exp.comp contDiff_fst).prodMk contDiff_snd).contMDiff

/-- The differential of the covering map multiplies the position component by `exp ζ`. -/
theorem hasFDerivAt_expCover (x : ℂ × ℂ) :
    HasFDerivAt expCover
      (((exp x.1 • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) x := by
  refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
  refine (((hasDerivAt_exp x.1).hasFDerivAt.restrictScalars ℝ).comp x
    hasFDerivAt_fst).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]

/-- The differential of the covering map multiplies the position component of a tangent vector by
`exp ζ`. -/
@[simp]
theorem mfderiv_expCover_apply (x : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) expCover x v = ((exp x.1 * v.1, v.2) : ℂ × ℂ) := by
  rw [(hasFDerivAt_expCover x).mfderiv_apply]
  -- The model-space tangent identifications are the identity.
  rfl

/-- The covering map is a local diffeomorphism: its differential is bijective everywhere. -/
theorem bijective_mfderiv_expCover (x : ℂ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) expCover x) := by
  refine ⟨fun v w h ↦ ?_, fun w ↦ ⟨((exp (-x.1) * w.1, w.2) : ℂ × ℂ), ?_⟩⟩
  · rw [mfderiv_expCover_apply, mfderiv_expCover_apply] at h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ (exp_ne_zero _) (congrArg Prod.fst h)) h₂
  · refine (mfderiv_expCover_apply x _).trans (Prod.ext ?_ rfl)
    simp [← mul_assoc, ← exp_add]

/-- The canonical symplectic form of the cotangent bundle of the universal cover of the punctured
plane, in the coordinates `(ζ, p)`: the pullback of the standard symplectic form of `ℂ × ℂ` along
the covering map `(ζ, p) ↦ (exp ζ, p)`. -/
def expCoverForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback expCover contMDiff_expCover (stdSymplecticForm (V := ℂ)).constSmooth

/-- The pulled-back form evaluates as the standard symplectic form on the images of the vectors. -/
theorem eval₂_expCoverForm (x : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    SmoothBundleForm.eval₂ expCoverForm x v w =
      stdSymplecticForm ((exp x.1 * v.1, v.2) : ℂ × ℂ) (exp x.1 * w.1, w.2) := by
  rw [expCoverForm, SmoothForm.eval₂_mpullback, mfderiv_expCover_apply, mfderiv_expCover_apply,
    SymplecticForm.constSmooth_apply]

/-- The canonical form of the cotangent bundle of the universal cover is symplectic. -/
theorem isSymplectic_expCoverForm : expCoverForm.IsSymplectic := by
  have h₀ := SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℂ))
  refine ⟨h₀.isClosed.mpullback _ _,
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x v hv ↦ ?_⟩
  -- The invertible differential of the covering map carries a vector annihilating the pulled-back
  -- form to a vector annihilating `ω₀`, which is zero.
  refine (bijective_mfderiv_expCover x).1 ((SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
    h₀.isNondegenerate (expCover x) _ fun u ↦ ?_).trans (map_zero _).symm)
  obtain ⟨w, rfl⟩ := (bijective_mfderiv_expCover x).2 u
  rw [← SmoothForm.eval₂_mpullback]
  exact hv w

/-! ### The momenta -/

/-- **The Hamiltonian vector field of a momentum.** The momentum `⟪c, p⟫` has the Hamiltonian
vector field `(c exp(-ζ), 0)`, the lift along the covering map of the constant field `c ∂_q`. -/
theorem hamiltonianVectorField_expCoverForm_inner_snd (c : ℂ) (x : ℂ × ℂ) :
    expCoverForm.hamiltonianVectorField (fun y ↦ ⟪c, y.2⟫_ℝ) x =
      ((c * exp (-x.1), 0) : ℂ × ℂ) := by
  -- The covering map carries `X_⟪c, p⟫` to the constant field `(c, 0)` downstairs, and so does it
  -- carry `(c exp(-ζ), 0)`; its differential is injective.
  have h := isSymplectic_expCoverForm.isNondegenerate.mfderiv_hamiltonianVectorField_comp
    (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℂ))).isNondegenerate
    contMDiff_expCover rfl (bijective_mfderiv_expCover x).2
    (g := fun y : ℂ × ℂ ↦ ⟪c, y.2⟫_ℝ)
    ((ContDiff.inner ℝ contDiff_const contDiff_snd).contMDiff.mdifferentiableAt
      (n := 1) one_ne_zero)
  rw [SymplecticForm.hamiltonianVectorField_constSmooth,
    stdSymplecticForm_hamiltonianVectorField_inner_snd] at h
  refine (bijective_mfderiv_expCover x).1 (h.trans ?_)
  symm
  refine (mfderiv_expCover_apply x _).trans (Prod.ext ?_ rfl)
  dsimp only
  rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **Momenta Poisson-commute.** Any two momenta `⟪c, p⟫` and `⟪d, p⟫` Poisson-commute. -/
theorem isFirstIntegral_expCoverForm_inner_snd (c d : ℂ) :
    expCoverForm.IsFirstIntegral (fun y ↦ ⟪c, y.2⟫_ℝ) fun y ↦ ⟪d, y.2⟫_ℝ :=
  SmoothTwoForm.isFirstIntegral_iff.2 fun x ↦ by
  rw [SmoothTwoForm.poissonBracket_def, eval₂_expCoverForm,
    hamiltonianVectorField_expCoverForm_inner_snd, hamiltonianVectorField_expCoverForm_inner_snd]
  simp

/-- The Hamiltonian vector field of a momentum is smooth, so its flow is the maximal flow of a
smooth vector field. -/
theorem contMDiff_hamiltonianVectorField_expCoverForm_inner_snd (c : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent 1 fun y ↦
      (⟨y, expCoverForm.hamiltonianVectorField (fun y ↦ ⟪c, y.2⟫_ℝ) y⟩ :
        TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
  isSymplectic_expCoverForm.isNondegenerate.contMDiff_hamiltonianVectorField (by simp)
    (ContDiff.inner ℝ contDiff_const contDiff_snd).contMDiff

/-! ### The flows of the momenta -/

/-- **The flow of a momentum covers a translation.** Along the flow of `⟪c, p⟫` the momentum is
constant and the base point `exp ζ` moves on the straight line `exp ζ + t c`, at every time at
which the flow is defined. -/
theorem expCover_flowOf (c : ℂ) {t : ℝ} {x : ℂ × ℂ}
    (ht : (t, x) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ)) :
    expCover (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) t x) =
      (exp x.1 + t * c, x.2) := by
  set X := expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ
  set J : Set ℝ := {s | (s, x) ∈ flowDomain X}
  have hJ : J = maximalIntegralCurveInterval X x := Set.ext fun _ ↦ mem_flowDomain
  have hJo : IsOpen J := hJ ▸ isOpen_maximalIntegralCurveInterval
  have hJc : IsPreconnected J := hJ ▸ isPreconnected_maximalIntegralCurveInterval
  -- The flow line solves `γ' = X(γ)`, so its image `expCover ∘ γ` has velocity `(c, 0)`.
  have hγ := TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.1
    (isMIntegralCurveOn_flowOf (contMDiff_hamiltonianVectorField_expCoverForm_inner_snd c) x)
  have hderiv (s : ℝ) (hs : s ∈ J) :
      HasDerivAt (fun r ↦ expCover (flowOf X r x)) ((c, 0) : ℂ × ℂ) s := by
    refine ((hasFDerivAt_expCover _).comp_hasDerivAt s
      ((hγ s hs).hasDerivAt (hJo.mem_nhds hs))).congr_deriv ?_
    simp only [hamiltonianVectorField_expCoverForm_inner_snd]
    simp [mul_left_comm (exp _), ← exp_add]
  have hline (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ ((exp x.1 + r * c, x.2) : ℂ × ℂ)) ((c, 0) : ℂ × ℂ) s :=
    ((((hasDerivAt_id s).ofReal_comp.mul_const c).const_add _).prodMk
      (hasDerivAt_const _ _)).congr_deriv (by simp)
  have h0 : (0 : ℝ) ∈ J := mem_flowDomain_zero_of_mem ht
  refine hJo.eqOn_of_deriv_eq hJc (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (hline s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv.trans (hline s).deriv.symm) h0 ?_ ht
  simp

/-- Along the flow of `⟪c, p⟫` the base point `exp ζ` moves on the line `exp ζ + t c`. -/
theorem exp_fst_flowOf (c : ℂ) {t : ℝ} {x : ℂ × ℂ}
    (ht : (t, x) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ)) :
    exp (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) t x).1 =
      exp x.1 + t * c :=
  congrArg Prod.fst (expCover_flowOf c ht)

/-- Along the flow of `⟪c, p⟫` the momentum is constant. -/
theorem snd_flowOf (c : ℂ) {t : ℝ} {x : ℂ × ℂ}
    (ht : (t, x) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ)) :
    (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) t x).2 = x.2 := by
  simpa using congrArg Prod.snd (expCover_flowOf c ht)

/-- **The flow of a momentum stops at the puncture.** If the line `exp ζ + s c` downstairs passes
through the origin at a time `s` between `0` and `t`, then the flow of `⟪c, p⟫` through `(ζ, p)` is
not defined at time `t`. -/
theorem notMem_flowDomain_of_exp_add_mul_eq_zero (c : ℂ) {s t : ℝ} {x : ℂ × ℂ}
    (hs : s ∈ uIcc 0 t) (hzero : exp x.1 + s * c = 0) :
    (t, x) ∉ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) := by
  intro ht
  have hs' : (s, x) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) := by
    rw [mem_flowDomain] at ht ⊢
    exact ordConnected_maximalIntegralCurveInterval.uIcc_subset
      (zero_mem_maximalIntegralCurveInterval_of_mem ht) ht hs
  exact exp_ne_zero _ ((exp_fst_flowOf c hs').trans hzero)

/-- **An explicit flow line of a momentum.** If multiplying by `a` moves the segment `z + s c`,
`s` between `0` and `t`, into the slit plane, where `log` is holomorphic, then the flow of `⟪c, p⟫`
through a point `(ζ, p)` over `z = exp ζ` is defined at time `t`, and lifts that segment by the
corresponding branch of `log`: at time `t` it is `(ζ + log (a (z + t c)) - log (a z), p)`. -/
theorem flowOf_expCoverForm_inner_snd {a c z ζ : ℂ} (hζ : exp ζ = z) (p : ℂ) (t : ℝ)
    (ha : ∀ s ∈ uIcc 0 t, a * (z + s * c) ∈ slitPlane) :
    (t, (ζ, p)) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) ∧
      flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ) t (ζ, p) =
        (ζ + (log (a * (z + t * c)) - log (a * z)), p) := by
  set γ : ℝ → ℂ × ℂ := fun s ↦ (ζ + (log (a * (z + s * c)) - log (a * z)), p)
  have hγ0 : γ 0 = (ζ, p) := by simp [γ]
  -- The times at which the line stays in the slit plane form an open set containing `[[0, t]]`.
  have hS : IsOpen {s : ℝ | a * (z + s * c) ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  obtain ⟨u, v, huv, huvS⟩ := hS.exists_Ioo_subset_of_uIcc_subset ha
  have h0 : (0 : ℝ) ∈ Ioo u v := huv left_mem_uIcc
  have hza : a * z ≠ 0 := by simpa using slitPlane_ne_zero (ha 0 left_mem_uIcc)
  -- `γ` solves `γ' = (c exp(-γ₁), 0)` there, since `exp (γ₁ s) = z + s c`.
  have hγ : IsMIntegralCurveOn γ (expCoverForm.hamiltonianVectorField fun y ↦ ⟪c, y.2⟫_ℝ)
      (Ioo u v) := by
    rw [TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn]
    intro s hs
    have hsS : a * (z + s * c) ∈ slitPlane := huvS hs
    have hw : HasDerivAt (fun r : ℝ ↦ a * (z + r * c)) (a * c) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp.mul_const c).const_add z).const_mul a
    have hlog := ((hw.clog_real hsS).const_add ζ).sub_const (log (a * z))
    refine (HasDerivAt.prodMk (by simpa only [add_sub_assoc] using hlog)
      (hasDerivAt_const s p)).hasDerivWithinAt.congr_deriv ?_
    have hne : a * (z + s * c) ≠ 0 := slitPlane_ne_zero hsS
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
    have hs0 : z + s * c ≠ 0 := right_ne_zero_of_mul hne
    have hexp : exp (-(ζ + (log (a * (z + s * c)) - log (a * z)))) = (z + s * c)⁻¹ := by
      have hz0 : z ≠ 0 := right_ne_zero_of_mul hza
      rw [exp_neg, exp_add, exp_sub, exp_log hne, exp_log hza, hζ]
      field_simp
    simp only [γ, hamiltonianVectorField_expCoverForm_inner_snd, hexp, Prod.mk.injEq, and_true]
    field_simp
  have ht : t ∈ Ioo u v := huv right_mem_uIcc
  refine ⟨mem_flowDomain.2 (hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht), ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve (contMDiff_hamiltonianVectorField_expCoverForm_inner_snd c)
    h0 hγ0 ht

/-! ### The square around the puncture -/

/-- `log (-1 - I) = log (1 + I) - π I`: the arguments of opposite points of the upper and lower
half-planes differ by `π`. -/
private theorem log_neg_one_sub_I : log (-1 - I) = log (1 + I) - π * I := by
  have h : (-1 - I : ℂ) = -(1 + I) := by ring
  rw [h, Complex.ext_iff, log_re, log_im, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos (by simp)]
  simp [log_re, log_im]

/-- **Moving by `2` in `q₁`, then by `2` in `q₂`.** From a point `(ζ, p)` over the corner `-1 - I`,
the flow of `p₁ = ⟪1, p⟫` for time `2` and then the flow of `p₂ = ⟪I, p⟫` for time `2` are defined,
run along the lower and right sides of the square `[-1, 1]²`, and end at `(ζ + π I, p)`. -/
theorem flowOf_I_flowOf_one {ζ : ℂ} (hζ : exp ζ = -1 - I) (p : ℂ) :
    (2, (ζ, p)) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) ∧
      (2, flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) 2 (ζ, p)) ∈
        flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) ∧
      flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) 2
          (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) 2 (ζ, p)) =
        (ζ + π * I, p) := by
  -- Both sides lie in the slit plane: the lower side has `im = -1`, the right side `re = 1`.
  obtain ⟨h₁, h₁'⟩ := flowOf_expCoverForm_inner_snd (a := 1) (c := 1) hζ p 2
    fun s _ ↦ by simp [mem_slitPlane_iff]
  have hζ₁ : exp (ζ + (log (1 * (-1 - I + (2 : ℝ) * 1)) - log (1 * (-1 - I)))) = 1 - I := by
    have := exp_fst_flowOf 1 h₁
    rw [h₁', hζ] at this
    rw [this]
    push_cast
    ring
  obtain ⟨h₂, h₂'⟩ := flowOf_expCoverForm_inner_snd (a := 1) (c := I) hζ₁ p 2
    fun s _ ↦ by simp [mem_slitPlane_iff]
  refine ⟨h₁, h₁' ▸ h₂, ?_⟩
  rw [h₁', h₂']
  have e₁ : (1 : ℂ) * (-1 - I + (2 : ℝ) * 1) = 1 - I := by push_cast; ring
  have e₂ : (1 : ℂ) * (1 - I + (2 : ℝ) * I) = 1 + I := by push_cast; ring
  rw [e₁, e₂, one_mul, one_mul, log_neg_one_sub_I, Prod.mk.injEq]
  exact ⟨by ring, rfl⟩

/-- **Moving by `2` in `q₂`, then by `2` in `q₁`.** From a point `(ζ, p)` over the corner `-1 - I`,
the flow of `p₂ = ⟪I, p⟫` for time `2` and then the flow of `p₁ = ⟪1, p⟫` for time `2` are defined,
run along the left and upper sides of the square `[-1, 1]²`, and end at `(ζ - π I, p)`. -/
theorem flowOf_one_flowOf_I {ζ : ℂ} (hζ : exp ζ = -1 - I) (p : ℂ) :
    (2, (ζ, p)) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) ∧
      (2, flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) 2 (ζ, p)) ∈
        flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) ∧
      flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) 2
          (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) 2 (ζ, p)) =
        (ζ - π * I, p) := by
  -- Rotated by `-1`, both sides lie in the slit plane: the left side has `re = -1` and the upper
  -- side `im = 1`.
  obtain ⟨h₁, h₁'⟩ := flowOf_expCoverForm_inner_snd (a := -1) (c := I) hζ p 2
    fun s _ ↦ by simp [mem_slitPlane_iff]
  have hζ₁ : exp (ζ + (log (-1 * (-1 - I + (2 : ℝ) * I)) - log (-1 * (-1 - I)))) = -1 + I := by
    have := exp_fst_flowOf I h₁
    rw [h₁', hζ] at this
    rw [this]
    push_cast
    ring
  obtain ⟨h₂, h₂'⟩ := flowOf_expCoverForm_inner_snd (a := -1) (c := 1) hζ₁ p 2
    fun s _ ↦ by simp [mem_slitPlane_iff]
  refine ⟨h₁, h₁' ▸ h₂, ?_⟩
  rw [h₁', h₂']
  have e₀ : (-1 : ℂ) * (-1 - I) = 1 + I := by ring
  have e₁ : (-1 : ℂ) * (-1 - I + (2 : ℝ) * I) = 1 - I := by push_cast; ring
  have e₂ : (-1 : ℂ) * (-1 + I) = 1 - I := by ring
  have e₃ : (-1 : ℂ) * (-1 + I + (2 : ℝ) * 1) = -1 - I := by push_cast; ring
  rw [e₀, e₁, e₂, e₃, log_neg_one_sub_I, Prod.mk.injEq]
  exact ⟨by ring, rfl⟩

/-- **The two composites differ.** From a point over `-1 - I`, flowing by `2` in `q₁` and then in
`q₂`, and flowing in the opposite order, are both defined and end at two different lifts of
`1 + I`, which differ by `2π I`. -/
theorem fst_flowOf_I_flowOf_one_sub_fst_flowOf_one_flowOf_I {ζ : ℂ} (hζ : exp ζ = -1 - I) (p : ℂ) :
    (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) 2
          (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) 2 (ζ, p))).1 -
      (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) 2
          (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) 2 (ζ, p))).1 =
      2 * π * I := by
  rw [(flowOf_I_flowOf_one hζ p).2.2, (flowOf_one_flowOf_I hζ p).2.2]
  ring

/-- **The rectangle hypothesis fails.** From a point over `-1 - I`, moving by `1` in `q₂` leads over
`-1`, and from there the flow of `p₁` is not defined at time `2`: it would run through the
puncture at time `1`. -/
theorem notMem_flowDomain_one_flowOf_I {ζ : ℂ} (hζ : exp ζ = -1 - I) (p : ℂ) :
    (2, flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) 1 (ζ, p)) ∉
      flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) := by
  obtain ⟨h₁, -⟩ := flowOf_expCoverForm_inner_snd (a := -1) (c := I) hζ p 1
    fun s _ ↦ by simp [mem_slitPlane_iff]
  refine notMem_flowDomain_of_exp_add_mul_eq_zero 1 (s := 1) (by simp) ?_
  rw [exp_fst_flowOf I h₁, hζ]
  push_cast
  ring

/-- **Commutation where both composites are defined is false.** For the symplectic form
`expCoverForm` and the Poisson-commuting momenta `p₁` and `p₂`, it is not true that the flows
commute at every point and pair of times at which both composites are defined. So the hypothesis
of `TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm` on the whole segment of times cannot be
weakened to the definedness of the two composites. -/
theorem not_forall_flowOf_flowOf_comm :
    ¬ ∀ (x : ℂ × ℂ) (s t : ℝ),
      (s, x) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) →
      (t, flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) s x) ∈
        flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) →
      (t, x) ∈ flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) →
      (s, flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) t x) ∈
        flowDomain (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) →
      flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) t
          (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) s x) =
        flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪1, y.2⟫_ℝ) s
          (flowOf (expCoverForm.hamiltonianVectorField fun y ↦ ⟪I, y.2⟫_ℝ) t x) := by
  intro h
  have hζ : exp (log (-1 - I)) = -1 - I := exp_log (by simp [Complex.ext_iff])
  obtain ⟨hA₁, hA₂, -⟩ := flowOf_I_flowOf_one hζ 0
  obtain ⟨hB₁, hB₂, -⟩ := flowOf_one_flowOf_I hζ 0
  have := fst_flowOf_I_flowOf_one_sub_fst_flowOf_one_flowOf_I hζ 0
  rw [h _ 2 2 hA₁ hA₂ hB₁ hB₂, sub_self] at this
  simp [Real.pi_ne_zero, I_ne_zero] at this

end TauCeti.Examples.CommutingFlow
