/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.QuotientMeasure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.NumberTheory.Modular.OrbitHeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
(`Subgroup.isCompact_image_orbitHeight_le`), so the cutoffs descend to functions with compact
support on `Γ \ ℍ`.

## Main declarations

* `TauCeti.ModularGroup.contDiffAt_comp_orbitHeight`,
  `TauCeti.ModularGroup.hyperbolicLaplacian_comp_orbitHeight`: smoothness and the Laplacian of
  `f ∘ H`.
* `TauCeti.ModularGroup.cuspCutoff`: the cutoffs `χ_n`, with
  `TauCeti.ModularGroup.exists_norm_hyperbolicLaplacian_cuspCutoff_le`, the bound for `Δ χ_n`.
* `Subgroup.isCompact_image_orbitHeight_le`: for `Γ` of finite index, a bound on the height defines
  a compact part of `Γ \ ℍ`.
-/

public section

noncomputable section

open Filter MulAction Set Topology TauCeti.UpperHalfPlane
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

/-- The profile `t ↦ σ(2 - log t / (n + 1))` of the cutoff in the cusp. -/
private def cutoffProfile (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - ((n : ℝ) + 1)⁻¹ * Real.log t)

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
      Real.smoothTransition (2 - ((n : ℝ) + 1)⁻¹ * Real.log (orbitHeight z)) :=
  (rfl)

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The cutoffs in the cusp are `SL(2, ℤ)`-invariant. -/
theorem cuspCutoff_smul (n : ℕ) (g : SL(2, ℤ)) (z : ℍ) : cuspCutoff n (g • z) = cuspCutoff n z := by
  rw [cuspCutoff_apply, cuspCutoff_apply, orbitHeight_smul]

/-- The cutoffs in the cusp are nonnegative. -/
theorem cuspCutoff_nonneg (n : ℕ) (z : ℍ) : 0 ≤ cuspCutoff n z := by
  rw [cuspCutoff_apply]
  exact Real.smoothTransition.nonneg _

/-- The cutoffs in the cusp are at most `1`. -/
theorem cuspCutoff_le_one (n : ℕ) (z : ℍ) : cuspCutoff n z ≤ 1 := by
  rw [cuspCutoff_apply]
  exact Real.smoothTransition.le_one _

private theorem cutoffProfile_eq_one {n : ℕ} {t : ℝ} (ht : Real.log t ≤ n + 1) :
    cutoffProfile n t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ((n : ℝ) + 1)⁻¹ * Real.log t ≤ 1 := by
    rwa [inv_mul_le_iff₀ (by positivity), mul_one]
  linarith

/-- The cutoff `χ_n` is `1` at the orbits of height at most `e ^ (n + 1)`. -/
theorem cuspCutoff_eq_one {n : ℕ} {z : ℍ} (hz : Real.log (orbitHeight z) ≤ n + 1) :
    cuspCutoff n z = 1 := by
  rw [cuspCutoff_eq_cutoffProfile, cutoffProfile_eq_one hz]

/-- The cutoff `χ_n` vanishes at the orbits of height at least `e ^ (2 (n + 1))`. -/
theorem cuspCutoff_eq_zero {n : ℕ} {z : ℍ} (hz : 2 * ((n : ℝ) + 1) ≤ Real.log (orbitHeight z)) :
    cuspCutoff n z = 0 := by
  rw [cuspCutoff_apply]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ((n : ℝ) + 1)⁻¹ * Real.log (orbitHeight z) := by
    rwa [le_inv_mul_iff₀ (by positivity), mul_comm]
  linarith

private theorem contDiffOn_cutoffProfile (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ (cutoffProfile n t : ℂ)) (Ioi 0) := by
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.sub
      (contDiffOn_const.mul ?_)))
  exact contDiffOn_id.log fun t ht ↦ (ne_of_gt ht)

private theorem cutoffProfile_eq_one_of_lt {n : ℕ} (t : ℝ) (h0 : 0 < t) (ht : t < Real.exp 1) :
    (cutoffProfile n t : ℂ) = 1 := by
  rw [cutoffProfile_eq_one, Complex.ofReal_one]
  have := (Real.log_lt_iff_lt_exp h0).2 ht
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

private theorem deriv_deriv_cutoffProfile (n : ℕ) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) ^ 2 * deriv (deriv fun t ↦ (cutoffProfile n t : ℂ)) t =
      ((-(((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ *
        deriv (deriv Real.smoothTransition) (2 - ((n : ℝ) + 1)⁻¹ * Real.log t) +
          deriv Real.smoothTransition (2 - ((n : ℝ) + 1)⁻¹ * Real.log t))) : ℝ) : ℂ) := by
  set L : ℝ := ((n : ℝ) + 1)⁻¹
  have hs (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t ↦ 2 - L * Real.log t) (-(L * t⁻¹)) t := by
    simpa using ((Real.hasDerivAt_log ht.ne').const_mul L).const_sub 2
  have h1 (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t ↦ (cutoffProfile n t : ℂ))
      ((deriv Real.smoothTransition (2 - L * Real.log t) * -(L * t⁻¹) : ℝ) : ℂ) t :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (hs t ht)).ofReal_comp
  have h2 : HasDerivAt
      (fun t ↦ ((deriv Real.smoothTransition (2 - L * Real.log t) * -(L * t⁻¹) : ℝ) : ℂ))
      ((deriv (deriv Real.smoothTransition) (2 - L * Real.log t) * -(L * t⁻¹) * -(L * t⁻¹) +
        deriv Real.smoothTransition (2 - L * Real.log t) * -(L * -(t ^ 2)⁻¹) : ℝ) : ℂ) t :=
    (((Real.smoothTransition.differentiable_deriv _).hasDerivAt.comp t (hs t ht)).mul
      ((hasDerivAt_inv ht.ne').const_mul L).neg).ofReal_comp
  have hev : deriv (fun t ↦ (cutoffProfile n t : ℂ)) =ᶠ[𝓝 t]
      fun t ↦ ((deriv Real.smoothTransition (2 - L * Real.log t) * -(L * t⁻¹) : ℝ) : ℂ) := by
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

namespace Subgroup

open TauCeti.ModularGroup

/-- **The part of `Γ \ ℍ` of bounded height is compact** for `Γ ≤ SL(2, ℤ)` of finite index: it is
covered by the images of finitely many translates of the truncated standard fundamental domain. -/
theorem isCompact_image_orbitHeight_le (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    IsCompact (Quotient.mk (orbitRel Γ ℍ) '' {z | orbitHeight z ≤ T}) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Γ ℍ)) :=
    isOpenQuotientMap_quotientMk
  have hcompact : IsCompact (⋃ q : SL(2, ℤ) ⧸ Γ, Quotient.mk (orbitRel Γ ℍ) ''
      ((fun z : ℍ ↦ q.out⁻¹ • z) '' _root_.ModularGroup.truncatedFundamentalDomain T)) :=
    isCompact_iUnion fun q ↦ ((_root_.ModularGroup.isCompact_truncatedFundamentalDomain T).image
      (continuous_const_smul _)).image hq.continuous
  refine hcompact.of_isClosed_subset ?_ ?_
  · rw [← hq.isQuotientMap.isClosed_preimage]
    convert isClosed_le continuous_orbitHeight (continuous_const (y := T)) using 1
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨w, hw, hwz⟩
    obtain ⟨γ, rfl⟩ := Quotient.exact hwz
    exact (orbitHeight_smul (γ : SL(2, ℤ)) z).symm.trans_le hw
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := exists_smul_mem_truncatedFundamentalDomain hz
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ g
    refine mem_iUnion.2 ⟨(g : SL(2, ℤ) ⧸ Γ), _, ⟨g • z, hg, rfl⟩, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
    simp only [hγ, mul_inv_rev, Subgroup.smul_def, smul_smul]
    simp

end Subgroup
