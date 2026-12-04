/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# `Hˢ` solutions of the Euler equations and conservation of energy

Let `E` be a finite-dimensional real inner product space of dimension `d` and let
`s > d / 2 + 1`. An **`Hˢ` solution of the Euler equations** on a time interval `[a, b]` is a
velocity field `u` with a pressure `p` such that `u ∈ C([a, b]; Hˢ) ∩ C¹([a, b]; H^{s-1})`, every
`u t` is divergence-free, and

`∂ₜu + (u·∇)u + ∇p = 0`.

The `Hˢ` norm of a real field is that of its complexification, with values in
`WithLp 2 (Complexification E)`, as in `TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate`.
Since `s - 1 > d / 2`, every element of `Hˢ` and of `H^{s-1}` has a continuous representative
(`BesselPotentialSpace.toZeroAtInfty`), and the definition asks that the velocity and the
momentum equation be given by these representatives at every point.

This is the setting of the local well-posedness theory of Kato and of the conservation laws of
smooth inviscid flows. Each `u t` is `C¹` in space (`TauCeti.IsEulerHsSolution.contDiff`), and
the momentum equation holds pointwise (`TauCeti.IsEulerHsSolution.hasDerivWithinAt`), in the
form taken as a hypothesis by Cauchy's vorticity formula and Kelvin's circulation theorem.

The `L²` norm of the velocity is conserved (`TauCeti.IsEulerHsSolution.eLpNorm_eq`):
`d/dt ‖u‖₂² = -2 ∫ ⟪(u·∇)u + ∇p, u⟫`. The convective term vanishes because `u` is bounded and
divergence-free. The pressure term vanishes because `∇p` is a square integrable gradient, hence
orthogonal to the solenoidal fields
(`TauCeti.IsSolenoidalOn.integral_inner_eq_zero_of_hasWeakFDerivOn`). No decay of `p` is
assumed: the momentum equation itself puts `∇p` in `L²`.

## Main declarations

* `TauCeti.IsEulerHsSolution`: `Hˢ` solutions of the Euler equations.
* `TauCeti.IsEulerHsSolution.mono`: restriction to a smaller time interval.
* `TauCeti.IsEulerHsSolution.contDiff`: `u t` is `Cᵏ` in space for `k < s - d / 2`.
* `TauCeti.IsEulerHsSolution.hasDerivWithinAt`: the momentum equation holds pointwise.
* `TauCeti.IsEulerHsSolution.memLp_two`: `u t` is square integrable.
* `TauCeti.IsEulerHsSolution.eLpNorm_eq`: **conservation of energy**, `‖u t‖₂ = ‖u a‖₂`.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. 9 (1972),
  296–305.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 3 (energy methods and conservation of energy).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations: An Introduction*, American Mathematical Society, 2022, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Module Set WithLp
open scoped BesselPotentialSpace Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- An **`Hˢ` solution of the Euler equations** on the time interval `[a, b]`, for
`s > d / 2 + 1` where `d` is the dimension of `E`: a velocity field `u` and a differentiable
pressure `p` with `u ∈ C([a, b]; Hˢ) ∩ C¹([a, b]; H^{s-1})`, `div u = 0` and
`∂ₜu + (u·∇)u + ∇p = 0`. The `Hˢ` norm of a real field is that of its complexification.

Concretely, there are a path `w` in `Hˢ`, continuous on `[a, b]`, and a path `w'` in `H^{s-1}`,
continuous on `[a, b]`, such that `w'` is the derivative of `w` in `H^{s-1}`, the continuous
representative of `w t` is the complexification of `u t`, and the continuous representative of
`w' t` is the complexification of `-((u t · ∇) u t + ∇ p t)`. -/
structure IsEulerHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (a b : ℝ) (u : ℝ → E → E)
    (p : ℝ → E → ℝ) : Prop where
  /-- The velocity is a `C¹` path in `H^{s-1}` and a continuous path in `Hˢ`, and the momentum
  equation holds between the continuous representatives. -/
  exists_hasDerivWithinAt : ∃ (w : ℝ → H^{s}(E, WithLp 2 (Complexification E)))
      (w' : ℝ → H^{s - 1}(E, WithLp 2 (Complexification E))),
    ContinuousOn w (Icc a b) ∧ ContinuousOn w' (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt
      (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (w τ)) (w' t)
      (Icc a b) t) ∧
    (∀ t ∈ Icc a b, ∀ x,
      BesselPotentialSpace.toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) ∧
    ∀ t ∈ Icc a b, ∀ x,
      BesselPotentialSpace.toZeroAtInfty (by linarith) (w' t) x =
        complexificationOfRealₗᵢ E (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x))
  /-- The velocity is divergence-free. -/
  trace_fderiv_eq_zero : ∀ t ∈ Icc a b, ∀ x, LinearMap.trace ℝ E (fderiv ℝ (u t) x) = 0
  /-- The pressure is differentiable in space. -/
  differentiable : ∀ t ∈ Icc a b, Differentiable ℝ (p t)

/-! ### Fields with a continuous `Hˢ` representative -/

section Representative

variable {w : H^{s}(E, WithLp 2 (Complexification E))} {U : E → E}

/-- A real field whose complexification is the continuous representative of an element of `Hˢ`
is `Cᵏ` for `k < s - d / 2`. -/
private theorem contDiff_of_toZeroAtInfty_eq (hs : (finrank ℝ E : ℝ) < 2 * s) {k : ℕ}
    (hk : finrank ℝ E + 2 * k < 2 * s)
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty hs w x = complexificationOfRealₗᵢ E (U x)) :
    ContDiff ℝ k U := by
  have hU : U = complexificationReL E ∘ BesselPotentialSpace.toZeroAtInfty hs w := by
    ext1 x
    rw [Function.comp_apply, hw, complexificationReL_complexificationOfRealₗᵢ]
  rw [hU]
  exact_mod_cast (complexificationReL E).contDiff.comp
    (BesselPotentialSpace.contDiff_toZeroAtInfty hk w)

/-- A real field whose complexification is the continuous representative of `w ∈ Hˢ` represents
the `L²` function of `w`. -/
private theorem coeFn_inclusionLp_ae_eq (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty hs w x = complexificationOfRealₗᵢ E (U x)) :
    BesselPotentialSpace.inclusionLp (nonneg_of_finrank_lt_two_mul hs) w =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ E (U x) := by
  filter_upwards [BesselPotentialSpace.coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs)
    (nonneg_of_finrank_lt_two_mul hs) w] with x hx
  rw [hx, hw]

/-- A continuous real field whose complexification is the continuous representative of `w ∈ Hˢ`
is square integrable. -/
private theorem memLp_two_of_toZeroAtInfty_eq (hs : (finrank ℝ E : ℝ) < 2 * s) (hUc : Continuous U)
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty hs w x = complexificationOfRealₗᵢ E (U x)) :
    MemLp U 2 volume :=
  (Lp.memLp (BesselPotentialSpace.inclusionLp (nonneg_of_finrank_lt_two_mul hs) w)).congr_norm
    hUc.aestronglyMeasurable <| (coeFn_inclusionLp_ae_eq hs hw).mono fun x hx ↦ by
      rw [hx, LinearIsometry.norm_map]

end Representative

/-! ### The energy identity at one time -/

/-- **The convective term at one time.** If a divergence-free `C¹` field `U` is represented by
`w ∈ Hˢ`, `s > d / 2 + 1`, then `(U·∇)U` is square integrable and orthogonal to `U` in `L²`. -/
private theorem memLp_and_integral_inner_fderiv_apply_self_eq_zero
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {w : H^{s}(E, WithLp 2 (Complexification E))} {U : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hU1 : ContDiff ℝ 1 U) (hsol : IsSolenoidalOn volume ⊤ U) :
    MemLp (fun x ↦ fderiv ℝ U x (U x)) 2 volume ∧ ∫ x, ⟪U x, fderiv ℝ U x (U x)⟫_ℝ = 0 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  -- `U` is bounded and square integrable.
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq hs₀ hU1.continuous hw
  set M := ‖BesselPotentialSpace.toZeroAtInfty hs₀ w‖
  have hUM (x : E) : ‖U x‖ ≤ M := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm
      (BesselPotentialSpace.toZeroAtInfty hs₀ w) x
  -- Its derivative is square integrable, by the Beale–Kato–Majda estimate.
  set Uℓ := hU2.toLp U
  have hUℓ : (Uℓ : E → E) =ᵐ[volume] U := hU2.coeFn_toLp
  have hD : HasWeakFDerivOn volume ⊤ U (fderiv ℝ U) := hU1.contDiffOn.hasWeakFDerivOn_fderiv
  have hdistr : w.toDistr = ((complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp Uℓ :
      Lp (WithLp 2 (Complexification E)) 2 volume) := by
    refine ((BesselPotentialSpace.inclusionLp_eq_iff
      (nonneg_of_finrank_lt_two_mul hs₀)).1 (Lp.ext ?_)).symm
    filter_upwards [coeFn_inclusionLp_ae_eq hs₀ hw, hUℓ,
      ContinuousLinearMap.coeFn_compLp (complexificationOfRealₗᵢ E).toContinuousLinearMap Uℓ]
      with x hx hx' hx''
    simp [hx, hx'', hx']
  obtain ⟨C, -, hC⟩ := exists_lpNorm_weakFDeriv_top_le_mul_posLog hs
  have hD2 : MemLp (fderiv ℝ U) 2 volume :=
    (hC hdistr (hsol.congr_ae (ae_restrict_of_ae hUℓ.symm))
      (hD.congr_ae (ae_restrict_of_ae hUℓ.symm))).1
  refine ⟨hD2.of_le_mul ((hU1.continuous_fderiv one_ne_zero).clm_apply
      hU1.continuous).aestronglyMeasurable <| .of_forall fun x ↦
    ((fderiv ℝ U x).le_opNorm (U x)).trans <| by rw [mul_comm]; gcongr; exact hUM x, ?_⟩
  -- The convective term is orthogonal to `U` because `U` is bounded and divergence-free.
  simpa only [real_inner_comm (fderiv ℝ U _ (U _))] using
    hsol.integral_inner_apply_self_eq_zero_of_memLp_top hD
      (memLp_top_of_bound hU1.continuous.aestronglyMeasurable M (.of_forall hUM)) hU2 hD2

/-- **The energy identity at one time.** If `u` is the real field represented by `w ∈ Hˢ`, it is
divergence-free, and `w' ∈ H^{s-1}` represents `-((u·∇)u + ∇q)`, then `w` and `w'` are orthogonal
in `L²`. -/
private theorem inner_inclusionLp_eq_zero (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) (hq : Differentiable ℝ q) :
    ⟪BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) w,
      BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) w'⟫_ℂ = 0 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  have hU1 : ContDiff ℝ 1 U := contDiff_of_toZeroAtInfty_eq hs₀ (by push_cast; linarith) hw
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq hs₀ hU1.continuous hw
  have hsol : IsSolenoidalOn volume ⊤ U := hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x
  set A : E → E := fun x ↦ fderiv ℝ U x (U x)
  obtain ⟨hA2, hconv⟩ := memLp_and_integral_inner_fderiv_apply_self_eq_zero hs hw hU1 hsol
  -- `V = -(A + ∇q)` is the real field represented by `w'`, so `∇q = -V - A` is continuous and
  -- square integrable.
  set V : E → E := fun x ↦ complexificationReL E (BesselPotentialSpace.toZeroAtInfty hs₁ w' x)
  have hV (x : E) : V x = -(A x + ∇ q x) := by
    simp only [V, hw', complexificationReL_complexificationOfRealₗᵢ, A]
  have hVc : Continuous V :=
    (complexificationReL E).continuous.comp (BesselPotentialSpace.toZeroAtInfty hs₁ w').continuous
  have hV2 : MemLp V 2 volume := memLp_two_of_toZeroAtInfty_eq hs₁ hVc fun x ↦ by rw [hV, hw']
  have hG : ∇ q = fun x ↦ -V x - A x := funext fun x ↦ by rw [hV]; abel
  -- The pressure gradient is a square integrable gradient, so it is orthogonal to `U`.
  have hfderiv : fderiv ℝ q = fun x ↦ innerSL ℝ (∇ q x) := by
    ext x y
    simp [gradient]
  have hq1 : ContDiff ℝ 1 q := by
    refine contDiff_one_iff_fderiv.2 ⟨hq, ?_⟩
    rw [hfderiv, hG]
    exact (innerSL ℝ).continuous.comp (hVc.neg.sub
      ((hU1.continuous_fderiv one_ne_zero).clm_apply hU1.continuous))
  have hpres : ∫ x, ⟪U x, ∇ q x⟫_ℝ = 0 :=
    hsol.integral_inner_eq_zero_of_hasWeakFDerivOn (p := 2) (q := 2) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top hU2 (hfderiv ▸ hq1.contDiffOn.hasWeakFDerivOn_fderiv)
      (hG ▸ hV2.neg.sub hA2)
  have hint : ∫ x, ⟪U x, V x⟫_ℝ = 0 := by
    have hi {f : E → E} (hf : MemLp f 2 volume) : Integrable (fun x ↦ ⟪U x, f x⟫_ℝ) volume :=
      (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hU2 hf)).congr
        (.of_forall fun x ↦ innerSL_apply_apply (𝕜 := ℝ) (U x) (f x))
    simp_rw [hV, inner_neg_right, inner_add_right]
    rw [integral_neg, integral_add (hi hA2) (hi (hG ▸ hV2.neg.sub hA2)), hconv, hpres, add_zero,
      neg_zero]
  -- The complex `L²` inner product of `w` and `w'` is the real one of `U` and `V`.
  rw [L2.inner_def]
  calc ∫ x, ⟪(BesselPotentialSpace.inclusionLp _ w : E → WithLp 2 (Complexification E)) x,
        (BesselPotentialSpace.inclusionLp _ w' : E → WithLp 2 (Complexification E)) x⟫_ℂ
      = ∫ x, ((⟪U x, V x⟫_ℝ : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_inclusionLp_ae_eq hs₀ hw,
          coeFn_inclusionLp_ae_eq (U := V) hs₁ fun x ↦ by rw [hV, hw']] with x hx hx'
        rw [hx, hx', inner_complexificationOfRealₗᵢ]
    _ = 0 := by rw [integral_complex_ofReal, hint, Complex.ofReal_zero]

namespace IsEulerHsSolution

variable {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {a b : ℝ} {u : ℝ → E → E} {p : ℝ → E → ℝ}

/-- An `Hˢ` solution on `[a, b]` restricts to an `Hˢ` solution on every subinterval. -/
theorem mono (h : IsEulerHsSolution hs a b u p) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    IsEulerHsSolution hs a' b' u p := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  obtain ⟨w, w', hw, hw', hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  exact ⟨⟨w, w', hw.mono hsub, hw'.mono hsub, fun t ht ↦ (hd t (hsub ht)).mono hsub,
      fun t ht ↦ hu t (hsub ht), fun t ht ↦ heq t (hsub ht)⟩,
    fun t ht ↦ h.trace_fderiv_eq_zero t (hsub ht), fun t ht ↦ h.differentiable t (hsub ht)⟩

/-- **`Hˢ` solutions are smooth in space**: at every time, the velocity is `Cᵏ` for
`k < s - d / 2`, in particular `C¹`. -/
theorem contDiff (h : IsEulerHsSolution hs a b u p) {k : ℕ} (hk : finrank ℝ E + 2 * k < 2 * s)
    {t : ℝ} (ht : t ∈ Icc a b) : ContDiff ℝ k (u t) := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact contDiff_of_toZeroAtInfty_eq _ hk (hu t ht)

/-- **The momentum equation holds pointwise**: `∂ₜu + (u·∇)u + ∇p = 0` at every point of
`[a, b] × E`, with the time derivative taken within `[a, b]`. -/
theorem hasDerivWithinAt (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (u · x) (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x)) (Icc a b) t := by
  obtain ⟨w, w', -, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  -- Evaluate the real part of the continuous representative at `x`.
  let L : H^{s - 1}(E, WithLp 2 (Complexification E)) →L[ℝ] E :=
    complexificationReL E ∘L ((ZeroAtInftyContinuousMap.evalCLM ℂ x ∘L
      BesselPotentialSpace.toZeroAtInfty hs₁).restrictScalars ℝ)
  have hL (τ : ℝ) (hτ : τ ∈ Icc a b) :
      L (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (w τ)) = u τ x := by
    simp only [L]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [ZeroAtInftyContinuousMap.evalCLM_apply,
      BesselPotentialSpace.toZeroAtInfty_inclusion (hs := by linarith), hu τ hτ,
      complexificationReL_complexificationOfRealₗᵢ]
  have hL' : L (w' t) = -(fderiv ℝ (u t) x (u t x) + ∇ (p t) x) := by
    simp [L, heq t ht]
  rw [← hL']
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)).congr_of_mem
    (fun τ hτ ↦ (hL τ hτ).symm) ht

/-- The velocity of an `Hˢ` solution is square integrable at every time. -/
theorem memLp_two (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (u t) 2 volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact memLp_two_of_toZeroAtInfty_eq (by linarith)
    (h.contDiff (k := 0) (by push_cast; linarith) ht).continuous (hu t ht)

/-- **Conservation of energy.** The `L²` norm of the velocity of an `Hˢ` solution of the Euler
equations is constant in time: `‖u t‖₂ = ‖u a‖₂` for `t ∈ [a, b]`. -/
theorem eLpNorm_eq (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    eLpNorm (u t) 2 volume = eLpNorm (u a) 2 volume := by
  obtain ⟨w, w', -, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h₀ : (0 : ℝ) ≤ s - 1 := by linarith
  -- The path `g t = w t` in `L²` has derivative `w' t`.
  set g : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume :=
    fun τ ↦ BesselPotentialSpace.inclusionLp (h₀.trans (sub_le_self s zero_le_one)) (w τ)
  have hg (τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt g (BesselPotentialSpace.inclusionLp h₀ (w' τ)) (Icc a b) τ := by
    have := ((BesselPotentialSpace.inclusionLp (E := E) (G := WithLp 2 (Complexification E))
      (p := 2) h₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hd τ hτ)
    simpa [Function.comp_def, BesselPotentialSpace.inclusionLp_inclusion] using this
  -- Its squared norm has derivative `2 Re ⟪w, w'⟫ = 0`.
  have hφ (τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt (fun τ ↦ ⟪g τ, g τ⟫_ℂ) 0 (Icc a b) τ := by
    have h0 : ⟪g τ, BesselPotentialSpace.inclusionLp h₀ (w' τ)⟫_ℂ = 0 :=
      inner_inclusionLp_eq_zero hs (hu τ hτ) (heq τ hτ) (h.trace_fderiv_eq_zero τ hτ)
        (h.differentiable τ hτ)
    simpa [h0, inner_eq_zero_symm.1 h0] using (hg τ hτ).inner ℂ (hg τ hτ)
  have hconst := constant_of_has_deriv_right_zero (fun τ hτ ↦ (hφ τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hφ τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) t ht
  have hnorm : ‖g t‖ = ‖g a‖ := by
    have := congrArg Complex.re hconst
    simp only [inner_self_eq_norm_sq_to_K] at this
    norm_cast at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  -- The `L²` norm of `g τ` is that of `u τ`.
  have heLp (τ : ℝ) (hτ : τ ∈ Icc a b) : eLpNorm (u τ) 2 volume = ‖g τ‖ₑ := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_norm_ae
      (h.contDiff (k := 0) (by push_cast; linarith) hτ).continuous.aestronglyMeasurable
      (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_inclusionLp_ae_eq hs₀ (hu τ hτ)] with x hx
    simp [g, hx]
  rw [heLp t ht, heLp a (left_mem_Icc.2 (ht.1.trans ht.2)), ← ofReal_norm, ← ofReal_norm, hnorm]

end IsEulerHsSolution

end TauCeti
