/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Periodization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.TestFunction
public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.NumberTheory.Modular.OrbitHeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CompactSupport
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutoffs in the cusps of `Γ \ ℍ` with small Laplacian

Let `H z = TauCeti.ModularGroup.orbitHeight z` be the largest imaginary part of a point of the
`SL(2, ℤ)`-orbit of `z : ℍ`. If `f` is smooth on `(0, ∞)` and constant on `(0, a)` for some
`a > 1`, then `f ∘ H` is a smooth `SL(2, ℤ)`-invariant function on `ℍ`, because `H` is locally the
imaginary part of a fixed translate where `H > 1`; and its hyperbolic Laplacian is `-H² f''(H)`,
because that of a function `f(y)` of the height is `-y² f''(y)`.

Applied to `f(t) = σ(2 - log t / (n + 1))`, for the smooth transition `σ` from `0` to `1`, this
gives cutoffs `χ_n = TauCeti.ModularGroup.cuspCutoff n` on `ℍ` that are `1` where
`log H ≤ n + 1`, vanish where `log H ≥ 2 (n + 1)`, and satisfy `|Δ χ_n| ≤ C / (n + 1)` with `C`
independent of `n`. The hyperbolic length of the cusp between these heights is `n + 1`, which is
what makes the Laplacian small.

For `Γ ≤ SL(2, ℤ)` of finite index, the points of `Γ \ ℍ` over `H ≤ T` form a compact set
(`Subgroup.isCompact_image_orbitHeight_le`, in `TauCeti.NumberTheory.Modular.OrbitHeight`), so the
cutoffs descend to functions `Subgroup.quotientCuspCutoff Γ n` with compact support on `Γ \ ℍ`. They
are periodizations of nonnegative test functions on `ℍ`.

## Main declarations

* `TauCeti.ModularGroup.contDiffAt_comp_orbitHeight`,
  `TauCeti.ModularGroup.hyperbolicLaplacian_comp_orbitHeight`: smoothness and the Laplacian of
  `f ∘ H`.
* `TauCeti.ModularGroup.cuspCutoff`: the cutoffs `χ_n`, with
  `TauCeti.ModularGroup.exists_norm_hyperbolicLaplacian_cuspCutoff_le`, the bound for `Δ χ_n`.
* `Subgroup.quotientCuspCutoff`: the cutoffs `χ_n` as functions on `Γ \ ℍ`; for `Γ` of finite index
  they have compact support (`Subgroup.hasCompactSupport_quotientCuspCutoff`) and are periodizations
  of nonnegative test functions (`Subgroup.exists_periodize_eq_quotientCuspCutoff`), with Laplacians
  of size `O(1 / n)`, by the following theorem in the namespace `TauCeti.ModularGroup`:
  `exists_norm_periodize_hyperbolicLaplacianTestFunction_le_of_periodize_eq_quotientCuspCutoff`.
-/

public section

noncomputable section

open Filter Set Topology TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped ContDiff MatrixGroups

namespace TauCeti.ModularGroup

/-! ### Functions of the height of an orbit -/

/-- If `f` is constant on `(0, a)` with `1 < a`, then near every point `z` of `ℍ` the function
`f ∘ H` is `w ↦ f (Im (g • w))`, for any `g` carrying `z` to a highest point of its orbit. -/
private theorem comp_orbitHeight_eventuallyEq {α : Type*} {f : ℝ → α} {a : ℝ} {c : α} (ha : 1 < a)
    (hc : ∀ t, 0 < t → t < a → f t = c) {z : ℍ} {g : SL(2, ℤ)}
    (hg : orbitHeight z = (g • z).im) :
    (fun w ↦ f (orbitHeight w)) =ᶠ[𝓝 z] fun w ↦ f (g • w).im := by
  rcases lt_or_ge 1 (orbitHeight z) with hz | hz
  · filter_upwards [eventually_orbitHeight_eq (hg ▸ hz)] with w hw
    rw [hw]
  · filter_upwards [continuous_orbitHeight.continuousAt.eventually_lt_const (hz.trans_lt ha)]
      with w hw
    rw [hc _ (orbitHeight_pos w) hw,
      hc _ (g • w).im_pos ((im_smul_le_orbitHeight g w).trans_lt hw)]

variable {f : ℝ → ℂ} {a : ℝ} {c : ℂ} {n : ℕ∞ω}

/-- **Smooth functions of the height of an orbit.** If `f` is of class `Cⁿ` on `(0, ∞)` and
constant on `(0, a)` with `1 < a`, then `z ↦ f (H z)` is of class `Cⁿ` on `ℍ`, for the height
`H z` of the `SL(2, ℤ)`-orbit of `z`. -/
theorem contDiffAt_comp_orbitHeight (hf : ContDiffOn ℝ n f (Ioi 0)) (ha : 1 < a)
    (hc : ∀ t, 0 < t → t < a → f t = c) (z : ℍ) :
    ContDiffAt ℝ n ((fun w ↦ f (orbitHeight w)) ∘ ofComplex) z := by
  obtain ⟨g, hg⟩ := exists_orbitHeight_eq z
  have h := contDiffAt_comp_psl_smul (sl2zToPSL2R g) (z := z)
    (contDiffAt_comp_im (hf.contDiffAt (Ioi_mem_nhds (UpperHalfPlane.im_pos _))))
  simp only [sl2zToPSL2R_smul] at h
  exact h.congr_of_eventuallyEq (comp_orbitHeight_eventuallyEq ha hc hg).comp_ofComplex

/-- **The hyperbolic Laplacian of a function of the height of an orbit.** If `f` is of class `C²` on
`(0, ∞)` and constant on `(0, a)` with `1 < a`, then `Δ (f ∘ H) = -H² f''(H)`, for the height `H`
of the `SL(2, ℤ)`-orbit. -/
theorem hyperbolicLaplacian_comp_orbitHeight (hf : ContDiffOn ℝ 2 f (Ioi 0)) (ha : 1 < a)
    (hc : ∀ t, 0 < t → t < a → f t = c) (z : ℍ) :
    hyperbolicLaplacian (fun w ↦ f (orbitHeight w)) z =
      -(orbitHeight z : ℂ) ^ 2 * deriv (deriv f) (orbitHeight z) := by
  obtain ⟨g, hg⟩ := exists_orbitHeight_eq z
  have h := hyperbolicLaplacian_comp_psl_smul (sl2zToPSL2R g) (z := z)
    (contDiffAt_comp_im (hf.contDiffAt (Ioi_mem_nhds (UpperHalfPlane.im_pos _))))
  simp only [sl2zToPSL2R_smul] at h
  rw [hyperbolicLaplacian_congr_nhds (comp_orbitHeight_eventuallyEq ha hc hg).comp_ofComplex, h,
    hyperbolicLaplacian_comp_im, hg]

/-! ### The cutoffs -/

/-- The profile `t ↦ σ(2 - log t / (n + 1))` of the cutoff in the cusp: the cutoff
`TauCeti.neckCutoff` of slope `-1 / (n + 1)`, at `log t - (n + 1)`. -/
private def cutoffProfile (n : ℕ) (t : ℝ) : ℝ :=
  neckCutoff (-((n : ℝ) + 1)⁻¹) (Real.log t - (n + 1))

/-- **The cutoff in the cusp** `χ_n(z) = σ(2 - log (H z) / (n + 1))` on `ℍ`, where `H z` is the
height of the `SL(2, ℤ)`-orbit of `z` and `σ` is the smooth transition from `0` to `1`
(`Real.smoothTransition`). It is `1` where `log (H z) ≤ n + 1` and `0` where
`2 (n + 1) ≤ log (H z)`. -/
def cuspCutoff (n : ℕ) (z : ℍ) : ℝ :=
  cutoffProfile n (orbitHeight z)

/-- The cutoff in the cusp is its profile, evaluated at the height of the orbit. -/
private theorem cuspCutoff_eq_cutoffProfile (n : ℕ) (z : ℍ) :
    cuspCutoff n z = cutoffProfile n (orbitHeight z) :=
  rfl

/-- The defining formula of the cutoff in the cusp. -/
theorem cuspCutoff_apply (n : ℕ) (z : ℍ) :
    cuspCutoff n z =
      Real.smoothTransition (2 - ((n : ℝ) + 1)⁻¹ * Real.log (orbitHeight z)) := by
  rw [cuspCutoff_eq_cutoffProfile, cutoffProfile, neckCutoff_def]
  congr 1
  field_simp
  ring

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The cutoffs in the cusp are `SL(2, ℤ)`-invariant. -/
theorem cuspCutoff_smul (n : ℕ) (g : SL(2, ℤ)) (z : ℍ) : cuspCutoff n (g • z) = cuspCutoff n z := by
  rw [cuspCutoff_apply, cuspCutoff_apply, orbitHeight_smul]

/-- The cutoffs in the cusp are nonnegative. -/
theorem cuspCutoff_nonneg (n : ℕ) (z : ℍ) : 0 ≤ cuspCutoff n z := by
  rw [cuspCutoff_eq_cutoffProfile, cutoffProfile]
  exact neckCutoff_nonneg _ _

/-- The cutoffs in the cusp are at most `1`. -/
theorem cuspCutoff_le_one (n : ℕ) (z : ℍ) : cuspCutoff n z ≤ 1 := by
  rw [cuspCutoff_eq_cutoffProfile, cutoffProfile]
  exact neckCutoff_le_one _ _

private theorem cutoffProfile_eq_one {n : ℕ} {t : ℝ} (ht : Real.log t ≤ n + 1) :
    cutoffProfile n t = 1 :=
  neckCutoff_eq_one (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity))
    (sub_nonpos.2 ht))

/-- The cutoff `χ_n` is `1` at the orbits of height at most `e ^ (n + 1)`. -/
theorem cuspCutoff_eq_one {n : ℕ} {z : ℍ} (hz : Real.log (orbitHeight z) ≤ n + 1) :
    cuspCutoff n z = 1 := by
  rw [cuspCutoff_eq_cutoffProfile, cutoffProfile_eq_one hz]

/-- The cutoff `χ_n` vanishes at the orbits of height at least `e ^ (2 (n + 1))`. -/
theorem cuspCutoff_eq_zero {n : ℕ} {z : ℍ} (hz : 2 * ((n : ℝ) + 1) ≤ Real.log (orbitHeight z)) :
    cuspCutoff n z = 0 := by
  rw [cuspCutoff_eq_cutoffProfile, cutoffProfile]
  have : 1 ≤ ((n : ℝ) + 1)⁻¹ * (Real.log (orbitHeight z) - (n + 1)) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith
  exact neckCutoff_eq_zero (by linarith)

private theorem contDiffOn_cutoffProfile (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ (cutoffProfile n t : ℂ)) (Ioi 0) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiff_neckCutoff _).comp_contDiffOn
    ((contDiffOn_id.log fun _ ht ↦ ne_of_gt ht).sub contDiffOn_const))

private theorem cutoffProfile_eq_one_of_lt {n : ℕ} (t : ℝ) (h0 : 0 < t) (ht : t < Real.exp 1) :
    (cutoffProfile n t : ℂ) = 1 := by
  rw [cutoffProfile_eq_one, Complex.ofReal_one]
  have := (Real.log_lt_iff_lt_exp h0).2 ht
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

private theorem deriv_deriv_cutoffProfile (n : ℕ) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) ^ 2 * deriv (deriv fun t ↦ (cutoffProfile n t : ℂ)) t =
      ((-(((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ *
        deriv (deriv Real.smoothTransition) (1 + -((n : ℝ) + 1)⁻¹ * (Real.log t - (n + 1))) +
          deriv Real.smoothTransition (1 + -((n : ℝ) + 1)⁻¹ * (Real.log t - (n + 1))))) : ℝ) :
            ℂ) := by
  set L : ℝ := ((n : ℝ) + 1)⁻¹
  have hs (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t ↦ Real.log t - (n + 1)) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').sub_const _
  have h1 (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t ↦ (cutoffProfile n t : ℂ))
      ((deriv Real.smoothTransition (1 + -L * (Real.log t - (n + 1))) * -L * t⁻¹ : ℝ) : ℂ) t :=
    ((hasDerivAt_neckCutoff (-L) _).comp t (hs t ht)).ofReal_comp
  have h2 : HasDerivAt
      (fun t ↦ ((deriv Real.smoothTransition (1 + -L * (Real.log t - (n + 1))) * -L * t⁻¹ : ℝ) :
        ℂ))
      ((deriv (deriv Real.smoothTransition) (1 + -L * (Real.log t - (n + 1))) * (-L * t⁻¹) * -L *
        t⁻¹ + deriv Real.smoothTransition (1 + -L * (Real.log t - (n + 1))) * -L * -(t ^ 2)⁻¹ :
          ℝ) : ℂ) t :=
    ((((Real.smoothTransition.differentiable_deriv _).hasDerivAt.comp t
      (((hs t ht).const_mul (-L)).const_add 1)).mul_const (-L)).mul
        (hasDerivAt_inv ht.ne')).ofReal_comp
  have hev : deriv (fun t ↦ (cutoffProfile n t : ℂ)) =ᶠ[𝓝 t] fun t ↦
      ((deriv Real.smoothTransition (1 + -L * (Real.log t - (n + 1))) * -L * t⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu using (h1 u hu).deriv
  rw [hev.deriv_eq, h2.deriv, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- The cutoffs in the cusp are smooth on `ℍ`. -/
theorem isSmoothOnUpperHalfPlane_cuspCutoff (n : ℕ) :
    IsSmoothOnUpperHalfPlane fun z ↦ (cuspCutoff n z : ℂ) := by
  simp only [cuspCutoff_eq_cutoffProfile]
  exact isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦
    contDiffAt_comp_orbitHeight (contDiffOn_cutoffProfile n) (Real.one_lt_exp_iff.2 one_pos)
      cutoffProfile_eq_one_of_lt z

/-- **The cutoffs in the cusp have small Laplacian**: `|Δ χ_n| ≤ C / (n + 1)` on `ℍ`, with `C`
independent of `n`. -/
theorem exists_norm_hyperbolicLaplacian_cuspCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℍ),
      ‖hyperbolicLaplacian (fun w ↦ (cuspCutoff n w : ℂ)) z‖ ≤ C / (n + 1) := by
  obtain ⟨C₁, h₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨C₂, h₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hC₁ := (norm_nonneg _).trans (h₁ 0)
  have hC₂ := (norm_nonneg _).trans (h₂ 0)
  refine ⟨C₂ + C₁, by positivity, fun n z ↦ ?_⟩
  have hL : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hL0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have h := hyperbolicLaplacian_comp_orbitHeight ((contDiffOn_cutoffProfile n).of_le (by simp))
    (Real.one_lt_exp_iff.2 one_pos) cutoffProfile_eq_one_of_lt z
  rw [deriv_deriv_cutoffProfile n (orbitHeight_pos z)] at h
  simp only [cuspCutoff_eq_cutoffProfile]
  rw [h, Complex.norm_real, norm_neg, norm_mul, Real.norm_of_nonneg hL0, div_eq_inv_mul]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₁ _))
  rw [norm_mul, Real.norm_of_nonneg hL0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (h₂ _)

end TauCeti.ModularGroup

/-! ### The cutoffs on `Γ \ ℍ` -/

namespace Subgroup

open MeasureTheory MulAction TauCeti.ModularGroup
open scoped ComplexConjugate Distributions

variable (Γ : Subgroup SL(2, ℤ))

/-- **The cutoffs in the cusps of `Γ \ ℍ`**: the function on `Γ \ ℍ` whose lift to `ℍ` is the
`SL(2, ℤ)`-invariant function `TauCeti.ModularGroup.cuspCutoff n`. -/
def quotientCuspCutoff (n : ℕ) : orbitRel.Quotient Γ ℍ → ℂ :=
  Quotient.lift (fun z ↦ (cuspCutoff n z : ℂ)) <| by
    rintro _ z ⟨γ, rfl⟩
    exact congrArg _ (cuspCutoff_smul n (γ : SL(2, ℤ)) z)

/-- The value of a cutoff at the image of a point of `ℍ`. -/
@[simp]
theorem quotientCuspCutoff_mk (n : ℕ) (z : ℍ) :
    Γ.quotientCuspCutoff n (Quotient.mk (orbitRel Γ ℍ) z) = cuspCutoff n z :=
  (rfl)

/-- The cutoffs in the cusps of `Γ \ ℍ` are real. -/
@[simp]
theorem conj_quotientCuspCutoff (n : ℕ) (x : orbitRel.Quotient Γ ℍ) :
    conj (Γ.quotientCuspCutoff n x) = Γ.quotientCuspCutoff n x := by
  induction x using Quotient.inductionOn with | _ z =>
  rw [quotientCuspCutoff_mk, Complex.conj_ofReal]

/-- The lifts to `ℍ` of the cutoffs in the cusps of `Γ \ ℍ` are smooth. -/
theorem isSmoothOnUpperHalfPlane_quotientCuspCutoff_mk (n : ℕ) :
    IsSmoothOnUpperHalfPlane fun z ↦ Γ.quotientCuspCutoff n (Quotient.mk (orbitRel Γ ℍ) z) := by
  simpa only [quotientCuspCutoff_mk] using isSmoothOnUpperHalfPlane_cuspCutoff n

/-- For `Γ` of finite index, the cutoffs in the cusps of `Γ \ ℍ` have compact support. -/
theorem hasCompactSupport_quotientCuspCutoff [Γ.FiniteIndex] (n : ℕ) :
    HasCompactSupport (Γ.quotientCuspCutoff n) := by
  refine .of_support_subset_isCompact
    (Γ.isCompact_image_orbitHeight_le (Real.exp (2 * ((n : ℝ) + 1)))) fun x hx ↦ ?_
  induction x using Quotient.inductionOn with | _ z =>
  refine ⟨z, ?_, rfl⟩
  by_contra hz
  refine hx ?_
  rw [quotientCuspCutoff_mk, cuspCutoff_eq_zero, Complex.ofReal_zero]
  exact ((Real.lt_log_iff_exp_lt (orbitHeight_pos z)).2 (not_le.1 hz)).le

/-- The cutoffs in the cusps of `Γ \ ℍ` are continuous. -/
theorem continuous_quotientCuspCutoff (n : ℕ) : Continuous (Γ.quotientCuspCutoff n) :=
  (isSmoothOnUpperHalfPlane_cuspCutoff n).continuous.quotient_lift _

/-- The cutoffs in the cusps of `Γ \ ℍ` are bounded by `1`. -/
theorem norm_quotientCuspCutoff_le_one (n : ℕ) (x : orbitRel.Quotient Γ ℍ) :
    ‖Γ.quotientCuspCutoff n x‖ ≤ 1 := by
  induction x using Quotient.inductionOn with | _ z =>
  rw [quotientCuspCutoff_mk, Complex.norm_real, Real.norm_of_nonneg (cuspCutoff_nonneg n z)]
  exact cuspCutoff_le_one n z

/-- The cutoffs in the cusps of `Γ \ ℍ` differ from `1` by at most `1`. -/
theorem norm_quotientCuspCutoff_sub_one_le (n : ℕ) (x : orbitRel.Quotient Γ ℍ) :
    ‖Γ.quotientCuspCutoff n x - 1‖ ≤ 1 := by
  induction x using Quotient.inductionOn with | _ z =>
  rw [quotientCuspCutoff_mk, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith [cuspCutoff_nonneg n z, cuspCutoff_le_one n z]

/-- At every point of `Γ \ ℍ`, all but finitely many of the cutoffs in the cusps are `1`. -/
theorem eventually_quotientCuspCutoff_eq_one (x : orbitRel.Quotient Γ ℍ) :
    ∀ᶠ n in atTop, Γ.quotientCuspCutoff n x = 1 := by
  induction x using Quotient.inductionOn with | _ z =>
  filter_upwards [eventually_ge_atTop ⌈Real.log (orbitHeight z)⌉₊] with n hn
  rw [quotientCuspCutoff_mk, cuspCutoff_eq_one, Complex.ofReal_one]
  exact (Nat.ceil_le.1 hn).trans (by linarith)

/-- The integrals of an integrable function on `Γ \ ℍ` against the cutoffs in the cusps tend to its
integral. -/
theorem tendsto_integral_mul_quotientCuspCutoff {f : orbitRel.Quotient Γ ℍ → ℂ}
    (hf : Integrable f Γ.quotientVolume) :
    Tendsto (fun n ↦ ∫ x, f x * Γ.quotientCuspCutoff n x ∂Γ.quotientVolume) atTop
      (𝓝 (∫ x, f x ∂Γ.quotientVolume)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ hf.aestronglyMeasurable.mul
      (Γ.continuous_quotientCuspCutoff n).aestronglyMeasurable) hf.norm
    (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Γ.norm_quotientCuspCutoff_le_one n x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Γ.eventually_quotientCuspCutoff_eq_one x] with n hn
    rw [hn, mul_one]

/-- For `Γ` of finite index, the cutoffs in the cusps of `Γ \ ℍ` are periodizations of nonnegative
test functions on `ℍ`. -/
theorem exists_periodize_eq_quotientCuspCutoff [Γ.FiniteIndex] (n : ℕ) :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      Γ.periodize (restrictTestFunction φ) = Γ.quotientCuspCutoff n ∧
        ∀ z : ℍ, ∃ r : ℝ, 0 ≤ r ∧ φ z = r := by
  obtain ⟨φ, hφ, hφ0⟩ := exists_periodize_restrictTestFunction_eq
    (Γ.isSmoothOnUpperHalfPlane_quotientCuspCutoff_mk n) (Γ.hasCompactSupport_quotientCuspCutoff n)
  refine ⟨φ, hφ, fun z ↦ ?_⟩
  obtain ⟨c, hc, hcz⟩ := hφ0 z
  exact ⟨c * cuspCutoff n z, mul_nonneg hc (cuspCutoff_nonneg n z), by
    rw [hcz, quotientCuspCutoff_mk, Complex.ofReal_mul]⟩

end Subgroup

namespace TauCeti.ModularGroup

open scoped Distributions

/-- **The cutoffs in the cusps of `Γ \ ℍ` have small Laplacian**: there is a constant `C`,
independent of `Γ` and `n`, such that `|Δ χ_n| ≤ C / (n + 1)`, where `Δ χ_n` is the periodization of
`Δ φ` for any test function `φ` on `ℍ` whose periodization is the cutoff `χ_n`. -/
theorem exists_norm_periodize_hyperbolicLaplacianTestFunction_le_of_periodize_eq_quotientCuspCutoff
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Γ : Subgroup SL(2, ℤ)} {n : ℕ} {φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)},
      Γ.periodize (restrictTestFunction φ) = Γ.quotientCuspCutoff n →
        ∀ x, ‖Γ.periodize (hyperbolicLaplacianTestFunction φ) x‖ ≤ C / (n + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hyperbolicLaplacian_cuspCutoff_le
  refine ⟨C, hC0, fun {Γ n φ} hφ x ↦ ?_⟩
  induction x using Quotient.inductionOn with | _ z =>
  have h := congrFun (Subgroup.hyperbolicLaplacian_periodize (Γ := Γ)
    (restrictTestFunction φ).hasCompactSupport
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)) z
  simp only [hφ, Subgroup.quotientCuspCutoff_mk] at h
  rw [coe_hyperbolicLaplacianTestFunction, ← h]
  exact hC n z

end TauCeti.ModularGroup
