/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Antiperiodic.Laplacian.Real
public import TauCeti.Geometry.Manifold.VectorBundle.Moebius.Sections
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Sobolev.Circle.Multiplier
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Fourier coefficients of smooth antiperiodic functions

A smooth `2π`-antiperiodic function `f : ℝ → ℝ`, the angular coefficient of a smooth section of
the Möbius line over the unit circle (`TauCeti.smoothTwoPiAntiperiodicFunctions`), is `4π`-periodic,
so it defines a function on the double cover `AddCircle (4π)`. Its Fourier series lies in the
circle Sobolev space `H²` (`TauCeti.smoothAntiperiodicFourier`, a real-linear injection whose
continuous representative is `f`), it has only odd modes and its coefficients at `n` and `-n` are
conjugate.

The angular eigenvalue equation `-f'' = μ f` holds exactly when this Fourier series lies in the
real eigenspace `TauCeti.CircleSobolev.realAntiperiodicLaplacianEigenspace μ` of the antiperiodic
Fourier Laplacian
(`TauCeti.smoothAntiperiodicFourier_mem_realAntiperiodicLaplacianEigenspace_iff`), and every
element of that eigenspace is the Fourier series of a smooth antiperiodic function. So the smooth
eigenspace `TauCeti.smoothAntiperiodicLaplacianEigenspace μ` is real-linearly equivalent to the
Fourier one (`TauCeti.smoothAntiperiodicLaplacianEigenspaceEquiv`). On the Fourier side these
eigenspaces are nonzero exactly for `μ = (j + 1/2)²`, where they have real dimension two
(`TauCeti.CircleSobolev.finrank_realAntiperiodicLaplacianEigenspace`). So for `μ = (j + 1/2)²` the
smooth eigenspace has real dimension two as well
(`TauCeti.finrank_smoothAntiperiodicLaplacianEigenspace`). These are the eigenvalues and
multiplicities of the angular model of the flat Möbius line. The identification of the connection
Laplacian with `-d²/dt²` is separate.
-/

public noncomputable section

open Complex Function Set TauCeti.CircleSobolev
open scoped ContDiff Real

namespace TauCeti

local notation "Tₘ" => (4 * π : ℝ)
local notation "H[" s "]" => CircleSobolev s ℂ
local instance instFactPosMoebiusFourierPeriod : Fact (0 < Tₘ) := ⟨by positivity⟩

private theorem contDiff_ofReal_smoothAntiperiodic (f : smoothTwoPiAntiperiodicFunctions) :
    ContDiff ℝ ∞ (fun t ↦ (f.val t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (smoothTwoPiAntiperiodicFunctions.contDiff f)

private theorem periodic_ofReal_smoothAntiperiodic (f : smoothTwoPiAntiperiodicFunctions) :
    Periodic (fun t ↦ (f.val t : ℂ)) Tₘ := by
  rw [show Tₘ = 2 * (2 * π) by ring]
  exact (smoothTwoPiAntiperiodicFunctions.antiperiodic f).periodic_two_mul.comp Complex.ofReal

private def smoothAntiperiodicLoop (f : smoothTwoPiAntiperiodicFunctions) : C(AddCircle Tₘ, ℂ) :=
  (periodic_ofReal_smoothAntiperiodic f).liftContinuousMap
    (contDiff_ofReal_smoothAntiperiodic f).continuous

private theorem smoothAntiperiodicLoop_apply (f : smoothTwoPiAntiperiodicFunctions) (t : ℝ) :
    smoothAntiperiodicLoop f t = (f.val t : ℂ) := Function.Periodic.liftContinuousMap_apply _ _ t

private theorem exists_smoothAntiperiodicFourier (f : smoothTwoPiAntiperiodicFunctions) :
    ∃ a : H[2], toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) a =
      smoothAntiperiodicLoop f :=
  exists_toContinuousMap_eq_of_contDiff (by norm_num) _ <| by
    simpa only [smoothAntiperiodicLoop, Function.Periodic.liftContinuousMap_apply] using
      contDiff_ofReal_smoothAntiperiodic f

private theorem toContinuousMap_angularChoice (f : smoothTwoPiAntiperiodicFunctions) (t : ℝ) :
    toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2)
      (exists_smoothAntiperiodicFourier f).choose t = (f.val t : ℂ) :=
  (congrArg (fun F : C(AddCircle Tₘ, ℂ) ↦ F t)
    (exists_smoothAntiperiodicFourier f).choose_spec).trans (smoothAntiperiodicLoop_apply f t)

/-- The Fourier series of a smooth `2π`-antiperiodic function `f`, as an element of the circle
Sobolev space `H²` of the double cover `AddCircle (4π)`: the element whose continuous
representative is `f` (`TauCeti.toContinuousMap_smoothAntiperiodicFourier_apply`). -/
def smoothAntiperiodicFourier : smoothTwoPiAntiperiodicFunctions →ₗ[ℝ] H[2] where
  toFun f := (exists_smoothAntiperiodicFourier f).choose
  map_add' f g := by
    refine toContinuousMap_injective Tₘ (by norm_num) (AddCircle.continuousMap_ext_coe fun t ↦ ?_)
    simp [toContinuousMap_angularChoice]
  map_smul' r f := by
    refine toContinuousMap_injective Tₘ (by norm_num) (AddCircle.continuousMap_ext_coe fun t ↦ ?_)
    simp [toContinuousMap_angularChoice, ContinuousLinearMap.map_smul_of_tower]

/-- The continuous representative of `smoothAntiperiodicFourier f` is the loop of `f`. -/
private theorem toContinuousMap_smoothAntiperiodicFourier (f : smoothTwoPiAntiperiodicFunctions) :
    toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) (smoothAntiperiodicFourier f) =
      smoothAntiperiodicLoop f := by
  rw [smoothAntiperiodicFourier, LinearMap.coe_mk, AddHom.coe_mk]
  exact (exists_smoothAntiperiodicFourier f).choose_spec

/-- The continuous representative of the Fourier series of `f` is `f`. -/
@[simp]
theorem toContinuousMap_smoothAntiperiodicFourier_apply (f : smoothTwoPiAntiperiodicFunctions)
    (t : ℝ) :
    toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) (smoothAntiperiodicFourier f) t =
      (f.val t : ℂ) := by
  rw [toContinuousMap_smoothAntiperiodicFourier, smoothAntiperiodicLoop_apply]

private theorem coeff_smoothAntiperiodicFourier (f : smoothTwoPiAntiperiodicFunctions) (n : ℤ) :
    (smoothAntiperiodicFourier f).coeff n =
      AddCircle.fourierCoeff (smoothAntiperiodicLoop f) n := by
  rw [← toContinuousMap_smoothAntiperiodicFourier, fourierCoeff_toContinuousMap]

/-- The Sobolev Fourier coefficient of a smooth antiperiodic function is its Fourier coefficient
over one `4π` period. -/
theorem coeff_smoothAntiperiodicFourier_eq_fourierCoeffOn (f : smoothTwoPiAntiperiodicFunctions)
    (n : ℤ) : (smoothAntiperiodicFourier f).coeff n =
      AddCircle.fourierCoeffOn (show (0 : ℝ) < Tₘ by positivity) (fun t ↦ (f.val t : ℂ)) n := by
  rw [coeff_smoothAntiperiodicFourier, fourierCoeff_eq_fourierCoeffOn 0]
  simp only [zero_add, smoothAntiperiodicLoop_apply]

private theorem half_period (x : ℝ) : x + Tₘ / 2 = x + 2 * π := by ring

/-- The Fourier series of a smooth `2π`-antiperiodic function is antiperiodic on the double cover:
it has only odd modes. -/
theorem smoothAntiperiodicFourier_mem_antiperiodic (f : smoothTwoPiAntiperiodicFunctions) :
    smoothAntiperiodicFourier f ∈ antiperiodic 2 ℂ := by
  refine (mem_antiperiodic_iff_toContinuousMap (T := Tₘ) (by norm_num : (1 / 2 : ℝ) < 2)).2 ?_
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_add, half_period, toContinuousMap_smoothAntiperiodicFourier_apply,
    toContinuousMap_smoothAntiperiodicFourier_apply]
  exact_mod_cast smoothTwoPiAntiperiodicFunctions.antiperiodic f t

/-- The Fourier series of a real function has conjugate coefficients at `n` and `-n`. -/
theorem coeff_smoothAntiperiodicFourier_neg_eq_star (f : smoothTwoPiAntiperiodicFunctions)
    (n : ℤ) :
    (smoothAntiperiodicFourier f).coeff (-n) = star ((smoothAntiperiodicFourier f).coeff n) := by
  have h : (fun x ↦ star ((smoothAntiperiodicLoop f) x)) = smoothAntiperiodicLoop f := by
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [smoothAntiperiodicLoop_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar := fourierCoeff_star (smoothAntiperiodicLoop f : AddCircle Tₘ → ℂ) (-n)
  rw [h, neg_neg] at hstar
  simpa only [coeff_smoothAntiperiodicFourier] using hstar

/-- The `4π`-periodic loop of the second derivative of a smooth antiperiodic function. -/
private def secondDerivLoop (f : smoothTwoPiAntiperiodicFunctions) : C(AddCircle Tₘ, ℂ) :=
  (periodic_ofReal_smoothAntiperiodic f).deriv.deriv.liftContinuousMap
    (((contDiff_ofReal_smoothAntiperiodic f).deriv' (n := ∞)).deriv' (n := ∞)).continuous

private theorem secondDerivLoop_apply (f : smoothTwoPiAntiperiodicFunctions) (t : ℝ) :
    secondDerivLoop f t = ((deriv (deriv (f : ℝ → ℝ)) t : ℝ) : ℂ) := by
  rw [secondDerivLoop, Function.Periodic.liftContinuousMap_apply,
    funext (deriv_ofReal_comp (f : ℝ → ℝ)), deriv_ofReal_comp]

private theorem ofContinuousMap_secondDerivLoop_eq_derivative
    (f : smoothTwoPiAntiperiodicFunctions) :
    ofContinuousMap Tₘ (secondDerivLoop f) =
      derivative Tₘ (le_refl ((0 : ℝ) + 1))
        (derivative Tₘ (by norm_num : (0 : ℝ) + 1 + 1 ≤ 2) (smoothAntiperiodicFourier f)) := by
  let g := (periodic_ofReal_smoothAntiperiodic f).deriv.liftContinuousMap
    ((contDiff_ofReal_smoothAntiperiodic f).deriv' (n := ∞)).continuous
  refine ofContinuousMap_eq_derivative_derivative Tₘ _ g _ ?_ ?_
  · intro t
    simpa only [g, Function.Periodic.liftContinuousMap_apply,
      toContinuousMap_smoothAntiperiodicFourier_apply] using
      ((contDiff_ofReal_smoothAntiperiodic f).differentiable (by simp) t).hasDerivAt
  · intro t
    have hg := (contDiff_ofReal_smoothAntiperiodic f).deriv' (n := ∞)
    simpa only [g, secondDerivLoop, Function.Periodic.liftContinuousMap_apply] using
      (hg.differentiable (by simp) t).hasDerivAt

private theorem neg_deriv_deriv_eq_iff (f : smoothTwoPiAntiperiodicFunctions) (μ : ℝ) :
    (-deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ)) ↔
      secondDerivLoop f = (-(μ : ℂ)) • smoothAntiperiodicLoop f := by
  have key (t : ℝ) : (-deriv (deriv (f : ℝ → ℝ))) t = (μ • (f : ℝ → ℝ)) t ↔
      secondDerivLoop f t = ((-(μ : ℂ)) • smoothAntiperiodicLoop f) t := by
    rw [Pi.neg_apply, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, secondDerivLoop_apply,
      smoothAntiperiodicLoop_apply, smul_eq_mul, smul_eq_mul, neg_eq_iff_eq_neg, ← neg_mul]
    norm_cast
  exact ⟨fun h ↦ AddCircle.continuousMap_ext_coe fun t ↦ (key t).1 (congrFun h t),
    fun h ↦ funext fun t ↦ (key t).2 (DFunLike.congr_fun h _)⟩

/-- **The angular eigenvalue equation in Fourier coefficients.** A smooth `2π`-antiperiodic
function satisfies `-f'' = μ f` exactly when its Fourier series lies in the real eigenspace of the
antiperiodic Fourier Laplacian for `μ`. -/
theorem smoothAntiperiodicFourier_mem_realAntiperiodicLaplacianEigenspace_iff
    (f : smoothTwoPiAntiperiodicFunctions) (μ : ℝ) :
    smoothAntiperiodicFourier f ∈ realAntiperiodicLaplacianEigenspace μ ↔
      -deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ) := by
  have hrep : ofContinuousMap Tₘ (smoothAntiperiodicLoop f) =
      inclusion (by norm_num : (0 : ℝ) ≤ 2) (smoothAntiperiodicFourier f) := by
    rw [← toContinuousMap_smoothAntiperiodicFourier, ofContinuousMap_toContinuousMap]
  have hlap : laplacian Tₘ (by norm_num : (0 : ℝ) + 2 ≤ 2) (smoothAntiperiodicFourier f) =
      (μ : ℂ) • inclusion (by norm_num : (0 : ℝ) ≤ 2) (smoothAntiperiodicFourier f) ↔
      secondDerivLoop f = (-(μ : ℂ)) • smoothAntiperiodicLoop f := by
    rw [laplacian_apply, ← ofContinuousMap_secondDerivLoop_eq_derivative, ← hrep,
      neg_eq_iff_eq_neg, ← neg_smul, ← map_smul]
    exact (ofContinuousMap_injective Tₘ).eq_iff
  rw [mem_realAntiperiodicLaplacianEigenspace_iff,
    mem_antiperiodicLaplacianEigenspace_iff_laplacian, hlap, neg_deriv_deriv_eq_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨smoothAntiperiodicFourier_mem_antiperiodic f, h⟩,
    coeff_smoothAntiperiodicFourier_neg_eq_star f⟩⟩

/-- A smooth antiperiodic function is determined by its Fourier coefficients. -/
theorem smoothAntiperiodicFourier_injective : Injective smoothAntiperiodicFourier := by
  intro f g h
  apply Subtype.ext
  funext t
  apply Complex.ofReal_injective
  rw [← toContinuousMap_smoothAntiperiodicFourier_apply f t,
    ← toContinuousMap_smoothAntiperiodicFourier_apply g t, h]

private theorem exists_smoothAntiperiodicFourier_eq {μ : ℝ} {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace μ) :
    ∃ f : smoothTwoPiAntiperiodicFunctions, smoothAntiperiodicFourier f = a := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · exact ⟨0, map_zero _⟩
  obtain ⟨j, rfl⟩ := (exists_ne_zero_mem_realAntiperiodicLaplacianEigenspace_iff μ).1 ⟨a, ha₀, ha⟩
  let w := toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) a
  let f : ℝ → ℝ := fun t ↦ (w t).re
  have hr (t : ℝ) : Complex.ofReal (f t) = w t := by
    apply Complex.ext
    · exact ofReal_re _
    · rw [ofReal_im]
      exact (toContinuousMap_im_eq_zero_of_mem_realAntiperiodicLaplacianEigenspace j ha _).symm
  have hw : ContDiff ℝ ∞ (fun t : ℝ ↦ w t) := by
    dsimp only [w]
    rw [eq_single_add_single_of_mem_realAntiperiodicLaplacianEigenspace j ha,
      map_add, toContinuousMap_single, toContinuousMap_single]
    simp only [smul_eq_mul, add_apply, mul_apply, ContinuousMap.const_apply]
    exact ((contDiff_fourier_coe _).mul contDiff_const).add
      ((contDiff_fourier_coe _).mul contDiff_const)
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hw
  have hanti : a ∈ antiperiodic 2 ℂ :=
    (mem_antiperiodicLaplacianEigenspace_iff_laplacian.1
      (mem_realAntiperiodicLaplacianEigenspace_iff.1 ha).1).1
  have hfa : Antiperiodic f (2 * π) := fun t ↦ by
    have h := (mem_antiperiodic_iff_toContinuousMap (T := Tₘ)
      (by norm_num : (1 / 2 : ℝ) < 2)).1 hanti (t : AddCircle Tₘ)
    rw [← AddCircle.coe_add, half_period] at h
    simpa only [Complex.neg_re] using congrArg Complex.re h
  refine ⟨⟨f, mem_smoothTwoPiAntiperiodicFunctions_iff.2 ⟨hf, hfa⟩⟩, ?_⟩
  refine toContinuousMap_injective Tₘ (by norm_num) (AddCircle.continuousMap_ext_coe fun t ↦ ?_)
  rw [toContinuousMap_smoothAntiperiodicFourier_apply]
  exact hr t

/-- The eigenspace of `-d²/dt²` for `μ` on smooth `2π`-antiperiodic functions: the functions with
`-f'' = μ f` (`TauCeti.mem_smoothAntiperiodicLaplacianEigenspace_iff`). -/
def smoothAntiperiodicLaplacianEigenspace (μ : ℝ) : Submodule ℝ smoothTwoPiAntiperiodicFunctions :=
  (realAntiperiodicLaplacianEigenspace μ).comap smoothAntiperiodicFourier

/-- The smooth eigenspace for `μ` is the preimage of the Fourier eigenspace under the Fourier
series. -/
theorem smoothAntiperiodicLaplacianEigenspace_eq_comap (μ : ℝ) :
    smoothAntiperiodicLaplacianEigenspace μ =
      (realAntiperiodicLaplacianEigenspace μ).comap smoothAntiperiodicFourier := (rfl)

/-- The smooth eigenspace for `μ` consists of the antiperiodic solutions of `-f'' = μ f`. -/
theorem mem_smoothAntiperiodicLaplacianEigenspace_iff {μ : ℝ}
    {f : smoothTwoPiAntiperiodicFunctions} :
    f ∈ smoothAntiperiodicLaplacianEigenspace μ ↔
      -deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ) := by
  rw [smoothAntiperiodicLaplacianEigenspace_eq_comap, Submodule.mem_comap]
  exact smoothAntiperiodicFourier_mem_realAntiperiodicLaplacianEigenspace_iff f μ

private theorem realAntiperiodicLaplacianEigenspace_le_range (μ : ℝ) :
    realAntiperiodicLaplacianEigenspace μ ≤ smoothAntiperiodicFourier.range := fun _ ha ↦
  LinearMap.mem_range.mpr (exists_smoothAntiperiodicFourier_eq ha)

/-- Fourier coefficients give a real-linear equivalence of the smooth angular and Fourier
antiperiodic eigenspaces. -/
def smoothAntiperiodicLaplacianEigenspaceEquiv (μ : ℝ) :
    smoothAntiperiodicLaplacianEigenspace μ ≃ₗ[ℝ] realAntiperiodicLaplacianEigenspace μ :=
  (LinearEquiv.ofEq _ _ (smoothAntiperiodicLaplacianEigenspace_eq_comap μ)).trans
    (Submodule.comap_equiv_self_of_inj_of_le smoothAntiperiodicFourier_injective
      (realAntiperiodicLaplacianEigenspace_le_range μ))

/-- The equivalence of the smooth and Fourier eigenspaces is the Fourier series. -/
@[simp]
theorem coe_smoothAntiperiodicLaplacianEigenspaceEquiv_apply (μ : ℝ)
    (f : smoothAntiperiodicLaplacianEigenspace μ) :
    (smoothAntiperiodicLaplacianEigenspaceEquiv μ f : H[2]) = smoothAntiperiodicFourier f := by
  rw [smoothAntiperiodicLaplacianEigenspaceEquiv, LinearEquiv.trans_apply,
    Submodule.comap_equiv_self_of_inj_of_le_apply, LinearMap.codRestrict_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_ofEq_apply]

/-- Applying the inverse Fourier equivalence at an angle gives the real part of the continuous
representative of the Fourier eigenmode. -/
@[simp]
theorem coe_smoothAntiperiodicLaplacianEigenspaceEquiv_symm_apply (μ : ℝ)
    (a : realAntiperiodicLaplacianEigenspace μ) (t : ℝ) :
    ((smoothAntiperiodicLaplacianEigenspaceEquiv μ).symm a).val.val t =
      (toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) (a : H[2]) t).re := by
  have h := congrArg Subtype.val ((smoothAntiperiodicLaplacianEigenspaceEquiv μ).apply_symm_apply a)
  rw [coe_smoothAntiperiodicLaplacianEigenspaceEquiv_apply] at h
  rw [← h, toContinuousMap_smoothAntiperiodicFourier_apply, Complex.ofReal_re]

/-- **Multiplicities in the angular model of the Möbius line.** For `μ = (j + 1/2)²` the
smooth `2π`-antiperiodic solutions of `-f'' = μ f` form a real vector space of dimension two. -/
theorem finrank_smoothAntiperiodicLaplacianEigenspace (j : ℕ) :
    Module.finrank ℝ (smoothAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) = 2 := by
  rw [(smoothAntiperiodicLaplacianEigenspaceEquiv _).finrank_eq,
    finrank_realAntiperiodicLaplacianEigenspace]

end TauCeti
