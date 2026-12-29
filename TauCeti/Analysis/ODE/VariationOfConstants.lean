/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle

/-!
# Variation of constants

Let `E` be a Banach space over `𝕜`, and let `P : ℝ → E →L[𝕜] E` and `F : ℝ → E` be integrable on
`[a, b]`. For `t₀ ∈ [a, b]` and `y₀ : E`, the solution of the inhomogeneous linear equation

`x t = y₀ + ∫ u in t₀..t, (P u (x u) + F u)`

on `[a, b]` is given by the propagator `N_P` (`TauCeti.propagator`):

`x t = N_P(t, t₀) y₀ + ∫ s in t₀..t, N_P(t, s) (F s)`.

The proof expands `N_P(t, s) (F s) = F s + ∫ u in s..t, P u (N_P(u, s) (F s))` and exchanges the
order of integration over the triangle between `t₀` and `t`
(`intervalIntegral.integral_integral_swap_triangle`). No continuity of `P` or `F` is needed.

## Main results

* `TauCeti.integral_propagator_apply_eq`: the Duhamel term
  `w t = ∫ s in t₀..t, N_P(t, s) (F s)` satisfies `w t = ∫ u in t₀..t, (P u (w u) + F u)`.
* `TauCeti.continuousOn_propagator_apply_add_integral`: the variation of constants formula is
  continuous on `[a, b]`.
* `TauCeti.propagator_apply_add_integral_eq`: it solves the inhomogeneous equation.
* `TauCeti.eq_propagator_apply_add_integral`: every continuous solution is given by it.
* `TauCeti.eq_add_integral_add_iff`: the same for the equation
  `x t = y₀ + ∫ u in t₀..t, (P u (x u) + F u) + n t` with a continuous path `n`, which need not have
  bounded variation. This is the pathwise form of a linear equation with additive noise.
* `TauCeti.eq_exp_smul_apply_add_integral_of_hasDerivWithinAt`: for a constant coefficient `B`,
  every solution of `z' = B z + f σ` is `z τ = exp ((τ - s) B) z s + ∫ σ in s..τ,
  exp ((τ - σ) B) (f σ)`.
* `TauCeti.propagator_sub_propagator_eq_integral`: Duhamel's formula
  `N_{P'}(t, t₀) - N_P(t, t₀) = ∫ s in t₀..t, N_P(t, s) (P' s - P s) N_{P'}(s, t₀)` comparing the
  propagators of two coefficients.

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, Chapter 1, §7.
-/

public section

open MeasureTheory Set intervalIntegral

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E] {P : ℝ → E →L[𝕜] E} {F : ℝ → E} {a b t₀ t : ℝ}

namespace VariationOfConstants

/-- `(u, s) ↦ P u (N_P(u, s) (F s))` is integrable on `[a, b]²`. -/
private theorem integrableOn_prod (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ P p.1 (propagator P p.1 p.2 (F p.2))) (Icc a b ×ˢ Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_propagator hP)
  have hμ : (volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)) =
      (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc a b) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hN : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ propagator P p.1 p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    rw [hμ]
    exact (continuousOn_propagator hP).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ P p.1 (propagator P p.1 p.2 (F p.2)))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
    (ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).aestronglyMeasurable_comp₂
      hP.aestronglyMeasurable.comp_fst
      ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).aestronglyMeasurable_comp₂ hN
        hF.aestronglyMeasurable.comp_snd)
  have hbound : Integrable (fun p : ℝ × ℝ ↦ C * (‖P p.1‖ * ‖F p.2‖))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
    (hP.norm.mul_prod hF.norm).const_mul C
  rw [IntegrableOn, ← hμ]
  refine hbound.mono' hmeas ?_
  rw [hμ, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  refine ae_of_all _ fun p hp ↦ ?_
  calc ‖P p.1 (propagator P p.1 p.2 (F p.2))‖
      ≤ ‖P p.1‖ * (‖propagator P p.1 p.2‖ * ‖F p.2‖) :=
        (P p.1).le_opNorm_of_le ((propagator P p.1 p.2).le_opNorm _)
    _ ≤ ‖P p.1‖ * (C * ‖F p.2‖) := by gcongr; exact hC p hp
    _ = C * (‖P p.1‖ * ‖F p.2‖) := by ring

/-- The iterated integral of `P u (N_P(u, s) (F s))` over the triangle between `t₀` and `t`, in
either order. -/
private theorem integral_integral_swap (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) (h₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ s in t₀..t, ∫ u in s..t, P u (propagator P u s (F s)) =
      ∫ u in t₀..t, ∫ s in t₀..u, P u (propagator P u s (F s)) := by
  have hsub : uIcc t₀ t ×ˢ uIcc t₀ t ⊆ Icc a b ×ˢ Icc a b :=
    prod_mono (uIcc_subset_Icc h₀ ht) (uIcc_subset_Icc h₀ ht)
  exact (integral_integral_swap_triangle (g := fun u s ↦ P u (propagator P u s (F s)))
    ((integrableOn_prod hP hF).mono_set hsub)).symm

end VariationOfConstants

open VariationOfConstants

/-- On `[a, b]`, the Duhamel term `∫ s in t₀..t, N_P(t, s) (F s)` is
`N_P(t, c) (∫ s in t₀..t, N_P(c, s) (F s))` for every `c ∈ [a, b]`. -/
private theorem integral_propagator_apply_eq_propagator_apply (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) {c : ℝ} (hc : c ∈ Icc a b) (h₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ∫ s in t₀..t, propagator P t s (F s) =
      propagator P t c (∫ s in t₀..t, propagator P c s (F s)) := by
  have hI : IntervalIntegrable (fun s ↦ propagator P c s (F s)) volume t₀ t :=
    ((hF.continuousOn_clm_apply (continuousOn_propagator_right hP hc) isCompact_Icc).mono_set
      (uIcc_subset_Icc h₀ ht)).intervalIntegrable
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hI]
  refine integral_congr fun s hs ↦ ?_
  rw [← ContinuousLinearMap.comp_apply,
    propagator_comp_propagator hP hc (uIcc_subset_Icc h₀ ht hs) ht]

/-- The Duhamel term `t ↦ ∫ s in t₀..t, N_P(t, s) (F s)` is continuous on `[a, b]`. -/
private theorem continuousOn_integral_propagator_apply (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) (h₀ : t₀ ∈ Icc a b) :
    ContinuousOn (fun t ↦ ∫ s in t₀..t, propagator P t s (F s)) (Icc a b) := by
  have hab : a ≤ b := h₀.1.trans h₀.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hG : ContinuousOn (fun t ↦ ∫ s in t₀..t, propagator P a s (F s)) (Icc a b) := by
    have := continuousOn_primitive_interval' (μ := volume) (a := t₀)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
        (hF.continuousOn_clm_apply (continuousOn_propagator_right hP ha) isCompact_Icc))
      (by rwa [uIcc_of_le hab])
    rwa [uIcc_of_le hab] at this
  exact ((continuousOn_propagator_left hP ha).clm_apply hG).congr fun t ht ↦
    integral_propagator_apply_eq_propagator_apply hP hF ha h₀ ht

/-- **The Duhamel term solves the inhomogeneous equation with zero initial value.** For `t₀, t` in
`[a, b]`, `w t = ∫ s in t₀..t, N_P(t, s) (F s)` satisfies
`w t = ∫ u in t₀..t, (P u (w u) + F u)`. -/
theorem integral_propagator_apply_eq (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) (h₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ s in t₀..t, propagator P t s (F s) =
      ∫ u in t₀..t, (P u (∫ s in t₀..u, propagator P u s (F s)) + F u) := by
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc h₀ ht
  have hFi : IntervalIntegrable F volume t₀ t := (hF.mono_set hsub).intervalIntegrable
  -- Expand `N_P(t, s) (F s) = F s + ∫ u in s..t, P u (N_P(u, s) (F s))`.
  have hexp : ∀ s ∈ uIcc t₀ t, propagator P t s (F s) =
      F s + ∫ u in s..t, P u (propagator P u s (F s)) := fun s hs ↦
    propagator_apply_eq_add_integral hP (hsub hs) ht (F s)
  have hinner : IntervalIntegrable (fun s ↦ ∫ u in s..t, P u (propagator P u s (F s)))
      volume t₀ t := by
    refine ((((hF.continuousOn_clm_apply (continuousOn_propagator_right hP ht)
      isCompact_Icc).mono_set hsub).intervalIntegrable).sub hFi).congr fun s hs ↦ ?_
    simp only [hexp s (uIoc_subset_uIcc hs), add_sub_cancel_left]
  -- Pull `P u` out of the inner integrals.
  have hpull : ∀ u ∈ uIcc t₀ t, ∫ s in t₀..u, P u (propagator P u s (F s)) =
      P u (∫ s in t₀..u, propagator P u s (F s)) := fun u hu ↦
    ContinuousLinearMap.intervalIntegral_comp_comm _
      ((hF.continuousOn_clm_apply (continuousOn_propagator_right hP (hsub hu))
        isCompact_Icc).mono_set
        (uIcc_subset_Icc h₀ (hsub hu))).intervalIntegrable
  have hw : IntervalIntegrable (fun u ↦ P u (∫ s in t₀..u, propagator P u s (F s))) volume t₀ t :=
    ((hP.clm_apply_continuousOn (continuousOn_integral_propagator_apply hP hF h₀)
      isCompact_Icc).mono_set hsub).intervalIntegrable
  rw [integral_congr hexp, integral_add hFi hinner, integral_integral_swap hP hF h₀ ht,
    integral_congr hpull, integral_add hw hFi, add_comm]

/-- The variation of constants formula `t ↦ N_P(t, t₀) y₀ + ∫ s in t₀..t, N_P(t, s) (F s)` is
continuous on `[a, b]`. -/
theorem continuousOn_propagator_apply_add_integral (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) (h₀ : t₀ ∈ Icc a b) (y₀ : E) :
    ContinuousOn (fun t ↦ propagator P t t₀ y₀ + ∫ s in t₀..t, propagator P t s (F s))
      (Icc a b) :=
  ((continuousOn_propagator_left hP h₀).clm_apply continuousOn_const).add
    (continuousOn_integral_propagator_apply hP hF h₀)

/-- **Variation of constants.** For `P` and `F` integrable on `[a, b]` and `t₀, t ∈ [a, b]`,
`x t = N_P(t, t₀) y₀ + ∫ s in t₀..t, N_P(t, s) (F s)` satisfies
`x t = y₀ + ∫ u in t₀..t, (P u (x u) + F u)`. -/
theorem propagator_apply_add_integral_eq (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) (h₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (y₀ : E) :
    propagator P t t₀ y₀ + ∫ s in t₀..t, propagator P t s (F s) =
      y₀ + ∫ u in t₀..t,
        (P u (propagator P u t₀ y₀ + ∫ s in t₀..u, propagator P u s (F s)) + F u) := by
  have hN := (continuousOn_propagator_left hP h₀).clm_apply (continuousOn_const (c := y₀))
  have hw := continuousOn_integral_propagator_apply hP hF h₀
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc h₀ ht
  rw [propagator_apply_eq_add_integral hP h₀ ht y₀, integral_propagator_apply_eq hP hF h₀ ht,
    add_assoc, ← integral_add
      (((hP.clm_apply_continuousOn hN isCompact_Icc).mono_set hsub).intervalIntegrable)
      ((((hP.clm_apply_continuousOn hw isCompact_Icc).mono_set hsub).intervalIntegrable).add
        (hF.mono_set hsub).intervalIntegrable)]
  congr 1
  refine integral_congr fun u _ ↦ ?_
  simp only [map_add, add_assoc]

/-- **Solutions of the inhomogeneous equation are given by variation of constants.** A curve `x`
continuous on `[a, b]` with `x r = x t₀ + ∫ u in t₀..r, (P u (x u) + F u)` for `r ∈ [a, b]`
satisfies `x t = N_P(t, t₀) (x t₀) + ∫ s in t₀..t, N_P(t, s) (F s)`. -/
theorem eq_propagator_apply_add_integral (hP : IntegrableOn P (Icc a b))
    (hF : IntegrableOn F (Icc a b)) (h₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) {x : ℝ → E}
    (hx : ContinuousOn x (Icc a b))
    (h : ∀ r ∈ Icc a b, x r = x t₀ + ∫ u in t₀..r, (P u (x u) + F u)) :
    x t = propagator P t t₀ (x t₀) + ∫ s in t₀..t, propagator P t s (F s) := by
  have hpicard (y : ℝ → E) (r : ℝ) : ODE.picard (fun u z ↦ (P u).restrictScalars ℝ z + F u) t₀
      (x t₀) y r = x t₀ + ∫ u in t₀..r, (P u (y u) + F u) := by
    simp [ODE.picard_apply]
  exact eqOn_of_forall_mem_Icc_eq_picard (M := fun u ↦ (P u).restrictScalars ℝ) (F := F)
    (x₀ := x t₀) h₀ ((ContinuousLinearMap.restrictScalarsL 𝕜 E E ℝ ℝ).integrable_comp hP) hF hx
    (continuousOn_propagator_apply_add_integral hP hF h₀ (x t₀))
    (fun r hr ↦ (h r hr).trans (hpicard x r).symm)
    (fun r hr ↦ (propagator_apply_add_integral_eq hP hF h₀ hr (x t₀)).trans
      (hpicard _ r).symm) ht

/-- **Variation of constants for a constant coefficient.** A solution of `z' = B z + f σ` on
`[s, τ]`, with `f` integrable, satisfies
`z τ = exp ((τ - s) B) z s + ∫ σ in s..τ, exp ((τ - σ) B) (f σ)`. -/
theorem eq_exp_smul_apply_add_integral_of_hasDerivWithinAt {B : E →L[𝕜] E} {f z : ℝ → E}
    {s τ : ℝ} (hsτ : s ≤ τ) (hf : IntegrableOn f (Icc s τ))
    (hz : ∀ σ ∈ Icc s τ, HasDerivWithinAt z (B (z σ) + f σ) (Icc s τ) σ) :
    z τ = NormedSpace.exp ((τ - s) • B) (z s) +
      ∫ σ in s..τ, NormedSpace.exp ((τ - σ) • B) (f σ) := by
  have hzc : ContinuousOn z (Icc s τ) := fun σ hσ ↦ (hz σ hσ).continuousWithinAt
  have hz' : IntegrableOn (fun σ ↦ B (z σ) + f σ) (Icc s τ) :=
    (B.continuous.comp_continuousOn hzc).integrableOn_Icc.add hf
  have hint : ∀ u ∈ Icc s τ, z u = z s + ∫ v in s..u, ((fun _ ↦ B) v (z v) + f v) := by
    intro u hu
    have hsub : Icc s u ⊆ Icc s τ := Icc_subset_Icc_right hu.2
    rw [integral_eq_sub_of_hasDeriv_right_of_le hu.1 (hzc.mono hsub)
        (fun v hv ↦ ((hz v (Ioo_subset_Icc_self ⟨hv.1, hv.2.trans_le hu.2⟩)).hasDerivAt
          (Icc_mem_nhds hv.1 (hv.2.trans_le hu.2))).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).2 (hz'.mono_set hsub))]
    abel
  simpa only [propagator_const, ← RCLike.real_smul_eq_coe_smul] using
    eq_propagator_apply_add_integral (P := fun _ ↦ B) continuousOn_const.integrableOn_Icc hf
      ⟨le_rfl, hsτ⟩ ⟨hsτ, le_rfl⟩ hzc hint

/-- **Variation of constants with an additive perturbation.** For `P` and `F` integrable and `n` and
`x` continuous on `[a, b]` and `t₀ ∈ [a, b]`, the equation
`x t = y₀ + ∫ u in t₀..t, (P u (x u) + F u) + n t` holds on `[a, b]` if and only if `x` is the
solution given by the propagator, in which `n` enters through
`N_P(t₀, t) (n t) + ∫ u in t₀..t, N_P(t₀, u) (P u (n u))`. For a continuously differentiable `n`
this is `n t₀ + ∫ u in t₀..t, N_P(t₀, u) (n' u)`, but `n` need not have bounded variation. -/
theorem eq_add_integral_add_iff (hP : IntegrableOn P (Icc a b)) (hF : IntegrableOn F (Icc a b))
    (h₀ : t₀ ∈ Icc a b) {n x : ℝ → E} (hn : ContinuousOn n (Icc a b))
    (hx : ContinuousOn x (Icc a b)) (y₀ : E) :
    (∀ t ∈ Icc a b, x t = y₀ + (∫ u in t₀..t, (P u (x u) + F u)) + n t) ↔
      ∀ t ∈ Icc a b, x t = propagator P t t₀ (y₀ + (∫ u in t₀..t, propagator P t₀ u (F u)) +
        (propagator P t₀ t (n t) + ∫ u in t₀..t, propagator P t₀ u (P u (n u)))) := by
  have hPn : IntegrableOn (fun u ↦ P u (n u)) (Icc a b) :=
    hP.clm_apply_continuousOn hn isCompact_Icc
  have hG : IntegrableOn (fun u ↦ P u (n u) + F u) (Icc a b) := hPn.add hF
  have hsub {t : ℝ} (ht : t ∈ Icc a b) : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc h₀ ht
  have hNi {G : ℝ → E} (hG : IntegrableOn G (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
      IntervalIntegrable (fun u ↦ propagator P t₀ u (G u)) volume t₀ t :=
    ((hG.continuousOn_clm_apply (continuousOn_propagator_right hP h₀)
      isCompact_Icc).mono_set (hsub ht)).intervalIntegrable
  -- The right-hand side is `n` plus the solution with inhomogeneity `P n + F`.
  have key {t : ℝ} (ht : t ∈ Icc a b) : propagator P t t₀ (y₀ +
      (∫ u in t₀..t, propagator P t₀ u (F u)) + (propagator P t₀ t (n t) +
        ∫ u in t₀..t, propagator P t₀ u (P u (n u)))) = propagator P t t₀ y₀ +
          (∫ u in t₀..t, propagator P t u (P u (n u) + F u)) + n t := by
    have hinv : propagator P t t₀ (propagator P t₀ t (n t)) = n t := by
      rw [← ContinuousLinearMap.comp_apply, propagator_comp_propagator_swap hP ht h₀,
        one_apply_eq_self]
    rw [integral_propagator_apply_eq_propagator_apply hP hG h₀ h₀ ht]
    simp only [map_add]
    rw [integral_add (hNi hPn ht) (hNi hF ht), map_add, hinv]
    abel
  have hx' : ContinuousOn (fun u ↦ x u - n u) (Icc a b) := hx.sub hn
  constructor <;> intro h t ht
  · have hx₀ : x t₀ - n t₀ = y₀ := by simp [h t₀ h₀]
    have hz : ∀ r ∈ Icc a b, x r - n r = (x t₀ - n t₀) +
        ∫ u in t₀..r, (P u (x u - n u) + (P u (n u) + F u)) := fun r hr ↦ by
      rw [hx₀, h r hr]
      simp [← add_assoc]
    rw [key ht, ← sub_eq_iff_eq_add, eq_propagator_apply_add_integral hP hG h₀ ht hx' hz, hx₀]
  · have hz : ∀ r ∈ Icc a b, x r - n r = propagator P r t₀ y₀ +
        ∫ u in t₀..r, propagator P r u (P u (n u) + F u) := fun r hr ↦ by
      rw [h r hr, key hr, add_sub_cancel_right]
    rw [← sub_eq_iff_eq_add, hz t ht, propagator_apply_add_integral_eq hP hG h₀ ht y₀]
    refine congrArg (y₀ + ·) (integral_congr fun u hu ↦ ?_)
    simp only [← hz u (hsub ht hu), map_sub]
    abel

/-- For `P` and `P'` integrable on `[a, b]` and `s, t ∈ [a, b]`, the integrand
`r ↦ N_P(t, r) (P' r - P r) N_{P'}(r, s)` of Duhamel's formula
`TauCeti.propagator_sub_propagator_eq_integral` is integrable on `[a, b]`. -/
theorem integrableOn_propagator_comp_sub_comp {P' : ℝ → E →L[𝕜] E} {s : ℝ}
    (hP : IntegrableOn P (Icc a b)) (hP' : IntegrableOn P' (Icc a b)) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    IntegrableOn (fun r ↦ propagator P t r ∘L (P' r - P r) ∘L propagator P' r s) (Icc a b) := by
  have h := ((hP'.sub hP).mul_continuousOn (continuousOn_propagator_left hP' hs)
    isCompact_Icc).continuousOn_mul (continuousOn_propagator_right hP ht) isCompact_Icc
  simpa only [ContinuousLinearMap.mul_def, Pi.sub_apply] using h

/-- **Duhamel's formula for two coefficients.** For `P` and `P'` integrable on `[a, b]` and
`t₀, t ∈ [a, b]`,
`N_{P'}(t, t₀) - N_P(t, t₀) = ∫ s in t₀..t, N_P(t, s) (P' s - P s) N_{P'}(s, t₀)`: the difference
`(N_{P'}(·, t₀) - N_P(·, t₀)) y` solves the equation of `P` with inhomogeneity
`(P' - P) N_{P'}(·, t₀) y` and vanishes at `t₀`. -/
theorem propagator_sub_propagator_eq_integral {P' : ℝ → E →L[𝕜] E}
    (hP : IntegrableOn P (Icc a b)) (hP' : IntegrableOn P' (Icc a b)) (h₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    propagator P' t t₀ - propagator P t t₀ =
      ∫ s in t₀..t, propagator P t s ∘L (P' s - P s) ∘L propagator P' s t₀ := by
  have hN := continuousOn_propagator_left hP h₀
  have hN' := continuousOn_propagator_left hP' h₀
  have hK : IntervalIntegrable
      (fun s ↦ propagator P t s ∘L (P' s - P s) ∘L propagator P' s t₀) volume t₀ t :=
    ((integrableOn_propagator_comp_sub_comp hP hP' h₀ ht).mono_set
      (uIcc_subset_Icc h₀ ht)).intervalIntegrable
  ext1 y
  rw [ContinuousLinearMap.intervalIntegral_apply hK]
  set x : ℝ → E := fun r ↦ (propagator P' r t₀ - propagator P r t₀) y
  have hx : ContinuousOn x (Icc a b) := (hN'.sub hN).clm_apply continuousOn_const
  have hF : IntegrableOn (fun u ↦ (P' u - P u) (propagator P' u t₀ y)) (Icc a b) :=
    (hP'.sub hP).clm_apply_continuousOn (hN'.clm_apply continuousOn_const) isCompact_Icc
  have hx₀ : x t₀ = 0 := by simp [x, propagator_self]
  have key := eq_propagator_apply_add_integral hP hF h₀ ht hx fun r hr ↦ by
    have hsub := uIcc_subset_Icc h₀ hr
    have h₁ := ((hP'.clm_apply_continuousOn (hN'.clm_apply (continuousOn_const (c := y)))
      isCompact_Icc).mono_set hsub).intervalIntegrable
    have h₂ := ((hP.clm_apply_continuousOn (hN.clm_apply (continuousOn_const (c := y)))
      isCompact_Icc).mono_set hsub).intervalIntegrable
    rw [hx₀, zero_add]
    simp only [x, sub_apply]
    rw [propagator_apply_eq_add_integral hP' h₀ hr, propagator_apply_eq_add_integral hP h₀ hr,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h₁ h₂]
    refine integral_congr fun u _ ↦ ?_
    simp only [map_sub]
    abel
  rw [hx₀, map_zero, zero_add] at key
  simpa [x, ContinuousLinearMap.mul_def] using key

end TauCeti
