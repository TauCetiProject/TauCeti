/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Antiperiodic.Laplacian.Real
public import TauCeti.Geometry.Manifold.VectorBundle.Moebius.Sections
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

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
Fourier Laplacian (`TauCeti.smoothAntiperiodicFourier_mem_eigenspace_iff`), and every element of
that eigenspace is the Fourier series of a smooth antiperiodic function. So the smooth eigenspace
`TauCeti.smoothAntiperiodicLaplacianEigenspace μ` is real-linearly equivalent to the Fourier one
(`TauCeti.smoothAntiperiodicLaplacianEigenspaceEquiv`). On the Fourier side these eigenspaces are
nonzero exactly for `μ = (j + 1/2)²`, where they have real dimension two
(`TauCeti.CircleSobolev.finrank_realAntiperiodicLaplacianEigenspace`): these are the eigenvalues,
with multiplicities, of the flat Möbius line.
-/

public noncomputable section

open Complex Function Set TauCeti.CircleSobolev
open scoped ContDiff Real

namespace TauCeti

local notation "Tₘ" => (4 * π : ℝ)
local notation "H[" s "]" => CircleSobolev s ℂ
local instance instFactPosMoebiusFourierPeriod : Fact (0 < Tₘ) := ⟨by positivity⟩

private def periodicComplexLoop {g : ℝ → ℂ} (hg : Continuous g) (hper : Periodic g Tₘ) :
    C(AddCircle Tₘ, ℂ) :=
  ⟨hper.lift, continuous_coinduced_dom.2 hg⟩

private theorem periodicComplexLoop_apply {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Periodic g Tₘ) (t : ℝ) : periodicComplexLoop hg hper t = g t := hper.lift_coe t

private theorem hasDerivAt_periodicComplexLoop {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hper : Periodic g Tₘ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ periodicComplexLoop hg.continuous hper x)
      (periodicComplexLoop (hg.deriv' (n := ∞)).continuous hper.deriv t) t := by
  have hd := (hg.differentiable (by simp) t).hasDerivAt
  simpa only [periodicComplexLoop_apply] using hd

private theorem fourierCoeff_periodicComplexLoop_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hper : Periodic g Tₘ) (n : ℤ) :
    AddCircle.fourierCoeff (periodicComplexLoop (hg.deriv' (n := ∞)).continuous hper.deriv) n =
      (2 * π * I * n / Tₘ : ℂ) •
        AddCircle.fourierCoeff (periodicComplexLoop hg.continuous hper) n :=
  fourierCoeff_of_hasDerivAt (hasDerivAt_periodicComplexLoop hg hper)
    (ContinuousMap.continuous _) n

private theorem exists_toContinuousMap_eq_periodicComplexLoop {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : Periodic g Tₘ) :
    ∃ a : H[2], toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) a =
      periodicComplexLoop hg.continuous hper := by
  have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv' (n := ∞)
  obtain ⟨a, ha, _⟩ := exists_toContinuousMap_eq_and_derivative_eq Tₘ _ _
    (hasDerivAt_periodicComplexLoop hg hper)
  obtain ⟨b, hb, _⟩ := exists_toContinuousMap_eq_and_derivative_eq Tₘ _ _
    (hasDerivAt_periodicComplexLoop hg' hper.deriv)
  obtain ⟨c, hc, _⟩ := exists_inclusion_eq_and_derivative_eq Tₘ a b fun n ↦ by
    rw [← fourierCoeff_toContinuousMap Tₘ (by norm_num) b n, hb,
      fourierCoeff_periodicComplexLoop_deriv hg hper, ← ha, fourierCoeff_toContinuousMap]
  have hs : (1 : ℝ) + 1 = 2 := by norm_num
  refine ⟨⟨c.coeff, by simpa only [hs] using c.memℓp_weight_smul_coeff⟩, ?_⟩
  refine (toContinuousMap_eq_iff Tₘ _ _ _).2 fun n ↦ ?_
  rw [← ha, fourierCoeff_toContinuousMap, ← hc, coeff_inclusion]

private theorem smoothTwoPiAntiperiodicFunctions_contDiff (f : smoothTwoPiAntiperiodicFunctions) :
    ContDiff ℝ ∞ (f : ℝ → ℝ) := (mem_smoothTwoPiAntiperiodicFunctions_iff.1 f.property).1

private theorem antiperiodic_smoothTwoPi (f : smoothTwoPiAntiperiodicFunctions) :
    Antiperiodic (f : ℝ → ℝ) (2 * π) := (mem_smoothTwoPiAntiperiodicFunctions_iff.1 f.property).2

private theorem contDiff_ofReal_smoothAntiperiodic (f : smoothTwoPiAntiperiodicFunctions) :
    ContDiff ℝ ∞ (fun t ↦ (f.val t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (smoothTwoPiAntiperiodicFunctions_contDiff f)

private theorem periodic_ofReal_smoothAntiperiodic (f : smoothTwoPiAntiperiodicFunctions) :
    Periodic (fun t ↦ (f.val t : ℂ)) Tₘ := by
  have hp := (antiperiodic_smoothTwoPi f).periodic
  intro t
  have h : (2 : ℕ) • (2 * π : ℝ) = Tₘ := by rw [two_nsmul]; ring
  exact congrArg Complex.ofReal (show f.val (t + Tₘ) = f.val t by
    rw [← h]
    exact hp t)

private def smoothAntiperiodicLoop (f : smoothTwoPiAntiperiodicFunctions) : C(AddCircle Tₘ, ℂ) :=
  periodicComplexLoop (contDiff_ofReal_smoothAntiperiodic f).continuous
    (periodic_ofReal_smoothAntiperiodic f)

private theorem smoothAntiperiodicLoop_apply (f : smoothTwoPiAntiperiodicFunctions) (t : ℝ) :
    smoothAntiperiodicLoop f t = (f.val t : ℂ) := periodicComplexLoop_apply _ _ t

private theorem exists_smoothAntiperiodicFourier (f : smoothTwoPiAntiperiodicFunctions) :
    ∃ a : H[2], toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) a =
      smoothAntiperiodicLoop f :=
  exists_toContinuousMap_eq_periodicComplexLoop (contDiff_ofReal_smoothAntiperiodic f)
    (periodic_ofReal_smoothAntiperiodic f)

private theorem toContinuousMap_injective_on_angling {a b : H[2]}
    (h : ∀ t : ℝ, toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) a t =
      toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) b t) : a = b := by
  apply toContinuousMap_injective Tₘ (by norm_num)
  apply ContinuousMap.ext
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h t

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
    apply toContinuousMap_injective_on_angling
    intro t
    simp [toContinuousMap_angularChoice]
  map_smul' r f := by
    apply toContinuousMap_injective_on_angling
    intro t
    simp only [RingHom.id_apply, ← IsScalarTower.algebraMap_smul ℂ r, map_smul,
      smul_apply, toContinuousMap_angularChoice, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul]
    rfl

/-- The continuous representative of the Fourier series of `f` is `f`. -/
@[simp]
theorem toContinuousMap_smoothAntiperiodicFourier_apply (f : smoothTwoPiAntiperiodicFunctions)
    (t : ℝ) :
    toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) (smoothAntiperiodicFourier f) t =
      (f.val t : ℂ) :=
  toContinuousMap_angularChoice f t

private theorem coeff_smoothAntiperiodicFourier (f : smoothTwoPiAntiperiodicFunctions) (n : ℤ) :
    (smoothAntiperiodicFourier f).coeff n =
      AddCircle.fourierCoeff (smoothAntiperiodicLoop f) n := by
  have h : toContinuousMap Tₘ (by norm_num : (1 / 2 : ℝ) < 2) (smoothAntiperiodicFourier f) =
      smoothAntiperiodicLoop f := (exists_smoothAntiperiodicFourier f).choose_spec
  rw [← h, fourierCoeff_toContinuousMap]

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
  exact_mod_cast antiperiodic_smoothTwoPi f t

/-- The Fourier series of a real function has conjugate coefficients at `n` and `-n`. -/
theorem coeff_smoothAntiperiodicFourier_neg (f : smoothTwoPiAntiperiodicFunctions) (n : ℤ) :
    (smoothAntiperiodicFourier f).coeff (-n) = star ((smoothAntiperiodicFourier f).coeff n) := by
  have h : (fun x ↦ star ((smoothAntiperiodicLoop f) x)) = smoothAntiperiodicLoop f := by
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [smoothAntiperiodicLoop_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar := fourierCoeff_star (smoothAntiperiodicLoop f : AddCircle Tₘ → ℂ) (-n)
  rw [h, neg_neg] at hstar
  simpa only [coeff_smoothAntiperiodicFourier] using hstar

private theorem angularSymbol_sq (n : ℤ) :
    (2 * π * I * n / Tₘ : ℂ) ^ 2 = -Complex.ofReal (((n : ℝ) / 2) ^ 2) := by
  have h : (2 * π * I * n / Tₘ : ℂ) = (n : ℂ) / 2 * I := by
    push_cast
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring
  rw [h, mul_pow, I_sq]
  push_cast
  ring

private theorem deriv_ofReal_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (fun x ↦ (f x : ℂ)) = fun x ↦ Complex.ofReal (deriv f x) :=
  funext fun x ↦ ((hf.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

/-- The `4π`-periodic loop of the second derivative of a smooth antiperiodic function. -/
private def secondDerivLoop (f : smoothTwoPiAntiperiodicFunctions) : C(AddCircle Tₘ, ℂ) :=
  periodicComplexLoop
    (((contDiff_ofReal_smoothAntiperiodic f).deriv' (n := ∞)).deriv' (n := ∞)).continuous
    (periodic_ofReal_smoothAntiperiodic f).deriv.deriv

private theorem secondDerivLoop_apply (f : smoothTwoPiAntiperiodicFunctions) (t : ℝ) :
    secondDerivLoop f t = ((deriv (deriv (f : ℝ → ℝ)) t : ℝ) : ℂ) := by
  rw [secondDerivLoop, periodicComplexLoop_apply,
    deriv_ofReal_of_contDiff (smoothTwoPiAntiperiodicFunctions_contDiff f),
    deriv_ofReal_of_contDiff ((smoothTwoPiAntiperiodicFunctions_contDiff f).deriv' (n := ∞))]

private theorem fourierCoeff_secondDerivLoop (f : smoothTwoPiAntiperiodicFunctions) (n : ℤ) :
    AddCircle.fourierCoeff (secondDerivLoop f) n =
      -(((n : ℝ) / 2) ^ 2 : ℝ) * (smoothAntiperiodicFourier f).coeff n := by
  rw [secondDerivLoop, fourierCoeff_periodicComplexLoop_deriv
    ((contDiff_ofReal_smoothAntiperiodic f).deriv' (n := ∞))
    (periodic_ofReal_smoothAntiperiodic f).deriv, fourierCoeff_periodicComplexLoop_deriv
    (contDiff_ofReal_smoothAntiperiodic f) (periodic_ofReal_smoothAntiperiodic f), smul_smul,
    ← sq, angularSymbol_sq, coeff_smoothAntiperiodicFourier, smul_eq_mul]
  rfl

private theorem neg_deriv_deriv_eq_iff (f : smoothTwoPiAntiperiodicFunctions) (μ : ℝ) :
    (-deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ)) ↔
      secondDerivLoop f = (-(μ : ℂ)) • smoothAntiperiodicLoop f := by
  constructor
  · intro h
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have ht : deriv (deriv (f : ℝ → ℝ)) t = -μ * (f : ℝ → ℝ) t := by
      simpa [neg_eq_iff_eq_neg] using congrFun h t
    rw [FunLike.coe_smul, Pi.smul_apply, secondDerivLoop_apply,
      smoothAntiperiodicLoop_apply, ht, smul_eq_mul]
    push_cast
    ring
  · intro h
    funext t
    have ht := congrArg (fun U : C(AddCircle Tₘ, ℂ) ↦ (U t).re) h
    simp only [FunLike.coe_smul, Pi.smul_apply, secondDerivLoop_apply,
      smoothAntiperiodicLoop_apply, smul_eq_mul] at ht
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    simp at ht
    linarith

private theorem angularEquation_iff_fourierCoeff (f : smoothTwoPiAntiperiodicFunctions) (μ : ℝ) :
    (-deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ)) ↔
      ∀ n : ℤ, (smoothAntiperiodicFourier f).coeff n ≠ 0 → μ = ((n : ℝ) / 2) ^ 2 := by
  have hC (n : ℤ) : AddCircle.fourierCoeff (⇑((-(μ : ℂ)) • smoothAntiperiodicLoop f)) n =
      -(μ : ℂ) * (smoothAntiperiodicFourier f).coeff n := by
    rw [FunLike.coe_smul, AddCircle.fourierCoeff_const_smul,
      coeff_smoothAntiperiodicFourier, smul_eq_mul]
  rw [neg_deriv_deriv_eq_iff]
  constructor
  · intro h n hn
    have hc := congrArg (fun U : C(AddCircle Tₘ, ℂ) ↦ AddCircle.fourierCoeff U n) h
    simp only [fourierCoeff_secondDerivLoop, hC] at hc
    exact (Complex.ofReal_injective (neg_injective (mul_right_cancel₀ hn hc))).symm
  · intro h
    refine ofContinuousMap_injective Tₘ (CircleSobolev.coeff_injective (funext fun n ↦ ?_))
    rw [coeff_ofContinuousMap, coeff_ofContinuousMap, fourierCoeff_secondDerivLoop, hC]
    by_cases hn : (smoothAntiperiodicFourier f).coeff n = 0
    · rw [hn, mul_zero, mul_zero]
    · rw [h n hn]

/-- **The angular eigenvalue equation in Fourier coefficients.** A smooth `2π`-antiperiodic
function satisfies `-f'' = μ f` exactly when its Fourier series lies in the real eigenspace of the
antiperiodic Fourier Laplacian for `μ`. -/
theorem smoothAntiperiodicFourier_mem_eigenspace_iff (f : smoothTwoPiAntiperiodicFunctions)
    (μ : ℝ) :
    smoothAntiperiodicFourier f ∈ realAntiperiodicLaplacianEigenspace μ ↔
      -deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ) := by
  rw [mem_realAntiperiodicLaplacianEigenspace_iff, mem_antiperiodicLaplacianEigenspace_iff,
    angularEquation_iff_fourierCoeff]
  refine ⟨fun h n hn ↦ (h.1 n hn).2, fun h ↦ ⟨fun n hn ↦ ⟨?_, h n hn⟩,
    coeff_smoothAntiperiodicFourier_neg f⟩⟩
  exact Int.not_even_iff_odd.1 fun he ↦ hn
    ((mem_antiperiodic_iff.1 (smoothAntiperiodicFourier_mem_antiperiodic f)) n he)

private theorem smoothAntiperiodicFourier_injective : Injective smoothAntiperiodicFourier := by
  intro f g h
  apply Subtype.ext
  funext t
  apply Complex.ofReal_injective
  rw [← toContinuousMap_smoothAntiperiodicFourier_apply f t,
    ← toContinuousMap_smoothAntiperiodicFourier_apply g t, h]

private theorem contDiff_fourier_mode (n : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ AddCircle.fourier n (t : AddCircle Tₘ)) := by
  simp only [AddCircle.fourier_coe_apply]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).cexp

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
    have h := congrArg Subtype.val
      ((realAntiperiodicLaplacianEigenspaceEquiv j).symm_apply_apply ⟨a, ha⟩)
    simp only [realAntiperiodicLaplacianEigenspaceEquiv_symm_apply,
      realAntiperiodicLaplacianEigenspaceEquiv_apply] at h
    rw [h.symm, map_add,
      toContinuousMap_single, toContinuousMap_single]
    simp only [smul_eq_mul, add_apply, mul_apply, ContinuousMap.const_apply]
    exact ((contDiff_fourier_mode _).mul contDiff_const).add
      ((contDiff_fourier_mode _).mul contDiff_const)
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hw
  have hanti : a ∈ antiperiodic 2 ℂ := by
    refine mem_antiperiodic_iff.2 fun n he ↦ ?_
    by_contra hne
    have hspec := (mem_realAntiperiodicLaplacianEigenspace_iff.1 ha).1
    exact (Int.not_even_iff_odd.2 ((mem_antiperiodicLaplacianEigenspace_iff.1 hspec) n hne).1) he
  have hfa : Antiperiodic f (2 * π) := fun t ↦ by
    have h := (mem_antiperiodic_iff_toContinuousMap (T := Tₘ)
      (by norm_num : (1 / 2 : ℝ) < 2)).1 hanti (t : AddCircle Tₘ)
    rw [← AddCircle.coe_add, half_period] at h
    exact congrArg Complex.re h
  refine ⟨⟨f, mem_smoothTwoPiAntiperiodicFunctions_iff.2 ⟨hf, hfa⟩⟩, ?_⟩
  apply toContinuousMap_injective_on_angling
  intro t
  rw [toContinuousMap_smoothAntiperiodicFourier_apply]
  exact hr t

/-- The eigenspace of `-d²/dt²` for `μ` on smooth `2π`-antiperiodic functions: the functions with
`-f'' = μ f` (`TauCeti.mem_smoothAntiperiodicLaplacianEigenspace_iff`). -/
def smoothAntiperiodicLaplacianEigenspace (μ : ℝ) : Submodule ℝ smoothTwoPiAntiperiodicFunctions :=
  (realAntiperiodicLaplacianEigenspace μ).comap smoothAntiperiodicFourier

/-- The smooth eigenspace for `μ` consists of the antiperiodic solutions of `-f'' = μ f`. -/
theorem mem_smoothAntiperiodicLaplacianEigenspace_iff {μ : ℝ}
    {f : smoothTwoPiAntiperiodicFunctions} :
    f ∈ smoothAntiperiodicLaplacianEigenspace μ ↔
      -deriv (deriv (f : ℝ → ℝ)) = μ • (f : ℝ → ℝ) :=
  smoothAntiperiodicFourier_mem_eigenspace_iff f μ

/-- Fourier coefficients give a real-linear equivalence of the smooth angular and Fourier
antiperiodic eigenspaces. -/
def smoothAntiperiodicLaplacianEigenspaceEquiv (μ : ℝ) :
    smoothAntiperiodicLaplacianEigenspace μ ≃ₗ[ℝ] realAntiperiodicLaplacianEigenspace μ := by
  let L := LinearMap.codRestrict (realAntiperiodicLaplacianEigenspace μ)
    (smoothAntiperiodicFourier.comp (smoothAntiperiodicLaplacianEigenspace μ).subtype)
    fun f ↦ f.property
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro f g h
    exact Subtype.ext (smoothAntiperiodicFourier_injective (congrArg Subtype.val h))
  · intro a
    obtain ⟨f, hf⟩ := exists_smoothAntiperiodicFourier_eq a.property
    have hm : f ∈ smoothAntiperiodicLaplacianEigenspace μ :=
      Submodule.mem_comap.2 (hf ▸ a.property)
    exact ⟨⟨f, hm⟩, Subtype.ext hf⟩

/-- The equivalence of the smooth and Fourier eigenspaces is the Fourier series. -/
@[simp]
theorem coe_smoothAntiperiodicLaplacianEigenspaceEquiv_apply (μ : ℝ)
    (f : smoothAntiperiodicLaplacianEigenspace μ) :
    (smoothAntiperiodicLaplacianEigenspaceEquiv μ f : H[2]) = smoothAntiperiodicFourier f :=
  (rfl)

/-- **Multiplicities of the flat Möbius line.** For `μ = (j + 1/2)²` the smooth `2π`-antiperiodic
solutions of `-f'' = μ f` form a real vector space of dimension two. -/
theorem finrank_smoothAntiperiodicLaplacianEigenspace (j : ℕ) :
    Module.finrank ℝ (smoothAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) = 2 := by
  rw [(smoothAntiperiodicLaplacianEigenspaceEquiv _).finrank_eq,
    finrank_realAntiperiodicLaplacianEigenspace]

end TauCeti
