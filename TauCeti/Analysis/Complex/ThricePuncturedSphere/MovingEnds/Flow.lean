/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Deriv.Const
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Orientation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Moving the input ends of a sphere along a path of configurations

A sphere with moving input ends has input punctures at centers `c i ∈ ℂ` with nonzero scales
`a i`, the input end `i` being the image of the end lift `z ↦ c i + a i φ₀(z)`, and an output end
at `∞`. Let `τ ↦ (c τ, a τ)` be a `C²` path of such configurations along which the discs
`‖w - c τ i‖ < ‖a τ i‖ / 2` stay pairwise disjoint and inside a fixed disc `‖w‖ ≤ R`. This file
constructs a family of homeomorphisms `Φ_{s,t}` of `ℂ` carrying the configuration at `s` to the
configuration at `t` end by end:

`Φ_{s,t} (c s i + a s i v) = c t i + a t i v` for `‖v‖ ≤ 1 / 4`

(`TauCeti.ThricePuncturedSphere.configurationFlow_add_mul`), equal to the identity on
`‖w‖ > R` (`TauCeti.ThricePuncturedSphere.configurationFlow_of_lt_norm`), with inverse `Φ_{t,s}`
(`TauCeti.ThricePuncturedSphere.configurationFlow_configurationFlow`), jointly continuous in
both times and the point (`TauCeti.ThricePuncturedSphere.continuous_configurationFlow`), and the
identity while the configuration does not move
(`TauCeti.ThricePuncturedSphere.configurationFlow_eq_self_of_forall_mem_uIcc`). In
particular `Φ_{s,t}` carries the sphere minus the centers at `s` onto the sphere minus the centers
at `t` (`TauCeti.ThricePuncturedSphere.configurationFlow_ne_iff`), and the part
`re z ≥ log 2 / (2π)` of the input end `i` at time `s` onto the same part of the input end `i` at
time `t`, point by point in the end coordinates. So a map `u` of the sphere at `t` whose loops
converge along its ends gives the map `u ∘ Φ_{s,t}` of the sphere at `s` with the same loops along
the same ends, and a family of maps over a moving configuration becomes a family of maps of one
fixed sphere.

`Φ_{s,t}` is the time-dependent flow (`TauCeti.timeDependentFlowOf`) of the field
`TauCeti.ThricePuncturedSphere.configurationField`,

`X τ w = ∑ i, χ_i(τ, w) (c_i'(τ) + a_i'(τ) / a_i(τ) (w - c_i(τ)))`,

where the cutoff `χ_i` is the smooth transition `β(2 - 16 ‖w - c_i‖² / ‖a_i‖²)`, which is `1` on
`‖w - c_i‖ ≤ ‖a_i‖ / 4` and vanishes on `‖w - c_i‖ ≥ ‖a_i‖ / 2`. The field vanishes outside the
disc of radius `R` at every time, so its flow is complete; on the disc `‖w - c_i‖ ≤ ‖a_i‖ / 4` it
is the affine field whose solutions are the curves `τ ↦ c_i(τ) + a_i(τ) v`, which therefore are
the curves of the flow.

This is the isotopy extension theorem made explicit for the affine motion of finitely many discs,
by the same integration of a cut-off velocity field. The general theorem,
`TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq`, gives a diffeotopy on compact parts of the
source after a change of time on `[0, 1]`; here the time is the parameter `τ ∈ ℝ` of the path
itself, the motion is exactly affine on the closed inner discs, and the flow is the identity
outside a prescribed disc, which is what reading maps of spheres with moving ends on one fixed
sphere uses.

## Main definitions

* `TauCeti.ThricePuncturedSphere.configurationField`: the field moving the input discs.
* `TauCeti.ThricePuncturedSphere.configurationFlow`: its time-dependent flow `Φ_{s,t}`.

## Main results

* `TauCeti.ThricePuncturedSphere.configurationFlow_add_mul`: `Φ_{s,t}` is affine on the inner
  input discs, carrying the configuration at `s` to that at `t`.
* `TauCeti.ThricePuncturedSphere.configurationFlow_of_lt_norm`: it is the identity outside the
  disc of radius `R`.
* `TauCeti.ThricePuncturedSphere.configurationFlow_trans`, `configurationFlow_configurationFlow`:
  `Φ_{t,u} ∘ Φ_{s,t} = Φ_{s,u}`, so `Φ_{t,s}` inverts it.
* `TauCeti.ThricePuncturedSphere.configurationFlow_ne_iff`: it carries the complement of the
  centers at `s` onto the complement of the centers at `t`.
* `TauCeti.ThricePuncturedSphere.configurationFlow_mem_puncturedSphereTruncation_iff`: it carries
  the truncations of the sphere at `s` onto those of the sphere at `t`.
* `TauCeti.ThricePuncturedSphere.continuous_configurationFlow`: it is jointly continuous.
* `TauCeti.ThricePuncturedSphere.contDiff_configurationFlow`,
  `TauCeti.ThricePuncturedSphere.det_fderiv_configurationFlow_pos`: each `Φ_{s,t}` is `C^m` for a
  `C^(m + 1)` path, with
  positive Jacobian determinant, so maps of the spheres can be compared through it by the change
  of variables formula.
* `TauCeti.ThricePuncturedSphere.configurationFlow_eq_self_of_forall_mem_uIcc`: it is the identity
  between two times between which the configuration does not move.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §1 (isotopy extension
  by compactly supported time-dependent vector fields).
-/

public section

noncomputable section

open Set Real Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.ThricePuncturedSphere

/-! ### The cutoff of an input disc -/

/-- **The cutoff of an input disc** of center `c` and scale `a`: the smooth transition
`β(2 - 16 ‖w - c‖² / ‖a‖²)`, which is `1` on `‖w - c‖ ≤ ‖a‖ / 4` and `0` on
`‖w - c‖ ≥ ‖a‖ / 2`. -/
private def inputDiscCutoff (c a w : ℂ) : ℝ :=
  smoothTransition (2 - 16 * (‖w - c‖ ^ 2 / ‖a‖ ^ 2))

/-- The cutoff of an input disc is `1` on the disc `‖w - c‖ ≤ ‖a‖ / 4`. -/
private theorem inputDiscCutoff_eq_one {c a w : ℂ} (h : ‖w - c‖ ≤ ‖a‖ / 4) :
    inputDiscCutoff c a w = 1 := by
  refine smoothTransition.one_of_one_le ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha' : 0 < ‖a‖ ^ 2 := by positivity
  have hw : ‖w - c‖ ^ 2 ≤ (‖a‖ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have : ‖w - c‖ ^ 2 / ‖a‖ ^ 2 ≤ 1 / 16 := by
    rw [div_le_iff₀ ha']
    linarith
  linarith

/-- The cutoff of an input disc of nonzero scale vanishes off the disc `‖w - c‖ < ‖a‖ / 2`. -/
private theorem inputDiscCutoff_eq_zero {c a w : ℂ} (ha : a ≠ 0) (h : ‖a‖ / 2 ≤ ‖w - c‖) :
    inputDiscCutoff c a w = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have ha' : 0 < ‖a‖ ^ 2 := by positivity
  have hw : (‖a‖ / 2) ^ 2 ≤ ‖w - c‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have : 1 / 4 ≤ ‖w - c‖ ^ 2 / ‖a‖ ^ 2 := by
    rw [le_div_iff₀ ha']
    linarith
  linarith

/-! ### The field moving the input discs -/

variable {ι : Type*} [Fintype ι] {c a : ℝ → ι → ℂ} {R τ : ℝ}

/-- **The field moving the input discs** of a path of configurations `τ ↦ (c τ, a τ)`:
`X τ w = ∑ i, χ_i(τ, w) (c_i'(τ) + a_i'(τ) / a_i(τ) (w - c_i(τ)))`, with `χ_i` the cutoff of the
input disc `i` at time `τ` (`TauCeti.ThricePuncturedSphere.inputDiscCutoff`). On the disc
`‖w - c_i‖ ≤ ‖a_i‖ / 4` it is the velocity field of the affine motion `w ↦ c_i + a_i v` of that
disc. -/
def configurationField (c a : ℝ → ι → ℂ) (τ : ℝ) (w : ℂ) : ℂ :=
  ∑ i, inputDiscCutoff (c τ i) (a τ i) w •
    (deriv (fun σ ↦ c σ i) τ + deriv (fun σ ↦ a σ i) τ / a τ i * (w - c τ i))

/-- **The field moving the input discs vanishes outside the disc of radius `R`** containing every
input disc `‖w - c_i‖ < ‖a_i‖ / 2`. -/
theorem configurationField_eq_zero_of_lt_norm (ha₀ : ∀ τ i, a τ i ≠ 0)
    (hR : ∀ τ i, ‖c τ i‖ + ‖a τ i‖ / 2 ≤ R) {w : ℂ} (hw : R < ‖w‖) :
    configurationField c a τ w = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inputDiscCutoff_eq_zero (ha₀ τ i), zero_smul]
  have := norm_sub_norm_le w (c τ i)
  linarith [hR τ i]

/-- **On the inner input disc the field is the velocity of the affine motion of that disc.** If the
discs `‖w - c_j‖ < ‖a_j‖ / 2` are pairwise disjoint at time `τ`, then at the point
`c_i + a_i v` with `‖v‖ ≤ 1 / 4` the field is `c_i' + a_i' v`. -/
theorem configurationField_add_mul (ha₀ : ∀ i, a τ i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a τ i‖ / 2 + ‖a τ j‖ / 2 ≤ ‖c τ i - c τ j‖) (i : ι) {v : ℂ}
    (hv : ‖v‖ ≤ 1 / 4) :
    configurationField c a τ (c τ i + a τ i * v) =
      deriv (fun σ ↦ c σ i) τ + deriv (fun σ ↦ a σ i) τ * v := by
  have hav : ‖a τ i * v‖ ≤ ‖a τ i‖ / 4 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (a τ i), norm_nonneg v]
  rw [configurationField, Finset.sum_eq_single i]
  · rw [inputDiscCutoff_eq_one (by rwa [add_sub_cancel_left]), one_smul, add_sub_cancel_left]
    field_simp [ha₀ i]
  · intro j _ hji
    rw [inputDiscCutoff_eq_zero (ha₀ j), zero_smul]
    have h₁ := hsep hji.symm
    have h₂ : ‖c τ i - c τ j‖ ≤ ‖c τ i + a τ i * v - c τ j‖ + ‖a τ i * v‖ := by
      calc ‖c τ i - c τ j‖ = ‖(c τ i + a τ i * v - c τ j) - a τ i * v‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [norm_nonneg (a τ i)]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **The field moving the input discs is `C^m`** jointly in the time and the point, for a `C^n`
path of configurations with nonzero scales, `m + 1 ≤ n`. -/
theorem contDiff_configurationField {m n : ℕ∞} (hmn : m + 1 ≤ n) (hc : ContDiff ℝ n c)
    (ha : ContDiff ℝ n a) (ha₀ : ∀ τ i, a τ i ≠ 0) :
    ContDiff ℝ m fun p : ℝ × ℂ ↦ configurationField c a p.1 p.2 := by
  simp only [configurationField]
  refine ContDiff.sum fun i _ ↦ ?_
  have hmn' : (m : ℕ∞ω) + 1 ≤ n := by exact_mod_cast hmn
  have hm : (m : ℕ∞ω) ≤ n := le_self_add.trans hmn'
  have hci : ContDiff ℝ n fun σ ↦ c σ i := contDiff_pi.1 hc i
  have hai : ContDiff ℝ n fun σ ↦ a σ i := contDiff_pi.1 ha i
  have hc' : ContDiff ℝ m (deriv fun σ ↦ c σ i) := (hci.of_le hmn').deriv'
  have ha' : ContDiff ℝ m (deriv fun σ ↦ a σ i) := (hai.of_le hmn').deriv'
  have hc₁ : ContDiff ℝ m fun p : ℝ × ℂ ↦ c p.1 i := (hci.of_le hm).comp contDiff_fst
  have ha₁ : ContDiff ℝ m fun p : ℝ × ℂ ↦ a p.1 i := (hai.of_le hm).comp contDiff_fst
  have hχ : ContDiff ℝ m fun p : ℝ × ℂ ↦ inputDiscCutoff (c p.1 i) (a p.1 i) p.2 := by
    refine smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul ?_))
    refine ContDiff.div ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub hc₁))
      ((contDiff_norm_sq ℝ).comp ha₁) fun p ↦ ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (ha₀ p.1 i))
  refine hχ.smul ((hc'.comp contDiff_fst).add (ContDiff.mul ?_ (contDiff_snd.sub hc₁)))
  simp_rw [div_eq_mul_inv]
  exact (ha'.comp contDiff_fst).mul (ha₁.inv fun p ↦ ha₀ p.1 i)

/-- The field moving the input discs, read as a section of the tangent bundle of `ℂ`, is `C^m` for
a `C^n` path of configurations with nonzero scales, `m + 1 ≤ n`. -/
theorem contMDiff_configurationField {m n : ℕ∞} (hmn : m + 1 ≤ n) (hc : ContDiff ℝ n c)
    (ha : ContDiff ℝ n a) (ha₀ : ∀ τ i, a τ i ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent m
      (fun p : ℝ × ℂ ↦ (⟨p.2, configurationField c a p.1 p.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) :=
  contMDiff_tangentBundle_mk_modelSpace contMDiff_snd
    ((contDiff_configurationField hmn hc ha ha₀).contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))

/-- The field moving the input discs of a `C²` path of configurations is `C¹`, the regularity its
flow needs. -/
private theorem contMDiff_one_configurationField (hc : ContDiff ℝ 2 c) (ha : ContDiff ℝ 2 a)
    (ha₀ : ∀ τ i, a τ i ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent 1
      (fun p : ℝ × ℂ ↦ (⟨p.2, configurationField c a p.1 p.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) :=
  contMDiff_configurationField (m := 1) (n := 2) one_add_one_eq_two.le hc ha ha₀

/-! ### The flow moving the input discs -/

/-- **The flow moving the input discs**: the time-dependent flow `Φ_{s,t}` of
`TauCeti.ThricePuncturedSphere.configurationField` from time `s` to time `t`. -/
def configurationFlow (c a : ℝ → ι → ℂ) (s t : ℝ) (w : ℂ) : ℂ :=
  timeDependentFlowOf (I := 𝓘(ℝ, ℂ)) (configurationField c a) s t w

/-- The flow moving the input discs is the time-dependent flow of the field moving them. -/
theorem configurationFlow_def (c a : ℝ → ι → ℂ) (s t : ℝ) (w : ℂ) :
    configurationFlow c a s t w =
      timeDependentFlowOf (I := 𝓘(ℝ, ℂ)) (configurationField c a) s t w :=
  (rfl)

/-- The flow moving the input discs from a time to itself is the identity. -/
@[simp] theorem configurationFlow_self (s : ℝ) (w : ℂ) : configurationFlow c a s s w = w :=
  timeDependentFlowOf_self _ s w

section Flow

variable (hc : ContDiff ℝ 2 c) (ha : ContDiff ℝ 2 a) (ha₀ : ∀ τ i, a τ i ≠ 0)
  (hR : ∀ τ i, ‖c τ i‖ + ‖a τ i‖ / 2 ≤ R)
include hc ha ha₀ hR

/-- The suspension of the field moving the input discs is complete: the field vanishes outside the
disc of radius `R` at every time. -/
theorem isCompleteVectorField_timeDependentSuspensionField_configurationField :
    IsCompleteVectorField (timeDependentSuspensionField (I := 𝓘(ℝ, ℂ)) (configurationField c a)) :=
  isCompleteVectorField_timeDependentSuspensionField (contMDiff_one_configurationField hc ha ha₀)
    (isCompact_closedBall (0 : ℂ) R) fun _ w hw ↦
      configurationField_eq_zero_of_lt_norm ha₀ hR (by simpa using hw)

/-- **The flow moving the input discs is the identity outside the disc of radius `R`.** -/
theorem configurationFlow_of_lt_norm {w : ℂ} (hw : R < ‖w‖) (s t : ℝ) :
    configurationFlow c a s t w = w :=
  timeDependentFlowOf_eq_self_of_forall_eq_zero
    (fun _ ↦ (contMDiff_one_configurationField hc ha ha₀).contMDiffAt)
    (fun _ ↦ configurationField_eq_zero_of_lt_norm ha₀ hR hw) s t

/-- **Flowing the input discs from `s` to `t` and then from `t` to `u` is flowing them from `s`
to `u`.** -/
theorem configurationFlow_trans (s t u : ℝ) (w : ℂ) :
    configurationFlow c a t u (configurationFlow c a s t w) = configurationFlow c a s u w :=
  timeDependentFlowOf_trans
    (isCompleteVectorField_timeDependentSuspensionField_configurationField hc ha ha₀ hR)
    (contMDiff_one_configurationField hc ha ha₀) s t u w

/-- **The flow moving the input discs is inverted by the flow backwards.** -/
theorem configurationFlow_configurationFlow (s t : ℝ) (w : ℂ) :
    configurationFlow c a t s (configurationFlow c a s t w) = w := by
  rw [configurationFlow_trans hc ha ha₀ hR, configurationFlow_self]

/-- **The flow moving the input discs is jointly continuous** in both times and the point. -/
theorem continuous_configurationFlow :
    Continuous fun p : (ℝ × ℝ) × ℂ ↦ configurationFlow c a p.1.1 p.1.2 p.2 :=
  (contMDiff_timeDependentFlowOf
      (isCompleteVectorField_timeDependentSuspensionField_configurationField hc ha ha₀ hR) le_rfl
    (contMDiff_one_configurationField hc ha ha₀)).continuous

omit hc ha in
/-- **The flow moving the input discs is `C^m`** in the point, for fixed times and a `C^n` path of
configurations, `1 ≤ m` and `m + 1 ≤ n`. -/
theorem contDiff_configurationFlow {m n : ℕ∞} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    (hc : ContDiff ℝ n c) (ha : ContDiff ℝ n a) (s t : ℝ) :
    ContDiff ℝ m (configurationFlow c a s t) := by
  have h2 : ((2 : ℕ∞) : ℕ∞ω) ≤ n :=
    WithTop.coe_le_coe.2 (one_add_one_eq_two.symm.le.trans ((add_le_add_left hm 1).trans hmn))
  rw [funext (configurationFlow_def c a s t)]
  have h := (contMDiff_timeDependentFlowOf
    (isCompleteVectorField_timeDependentSuspensionField_configurationField (hc.of_le h2)
      (ha.of_le h2) ha₀ hR) hm (contMDiff_configurationField hmn hc ha ha₀)).comp
      ((contMDiff_const (c := (s, t))).prodMk contMDiff_id)
  exact_mod_cast contMDiff_iff_contDiff.1 h

/-- **The flow moving the input discs preserves orientation**: its Jacobian determinant is positive
at every point, between any two times. -/
theorem det_fderiv_configurationFlow_pos (s t : ℝ) (w : ℂ) :
    0 < (fderiv ℝ (configurationFlow c a s t) w).det := by
  rw [funext (configurationFlow_def c a s t)]
  exact det_fderiv_timeDependentFlowOf_pos
    (isCompleteVectorField_timeDependentSuspensionField_configurationField hc ha ha₀ hR)
    (contMDiff_one_configurationField hc ha ha₀) s t w

omit hR in
/-- **The flow moving the input discs is affine on the inner input discs.** If the discs
`‖w - c_i‖ < ‖a_i‖ / 2` stay pairwise disjoint, then for `‖v‖ ≤ 1 / 4` the flow from `s` to `t`
carries `c_i(s) + a_i(s) v` to `c_i(t) + a_i(t) v`: the curve `τ ↦ c_i(τ) + a_i(τ) v` solves the
equation of the field. -/
theorem configurationFlow_add_mul
    (hsep : ∀ τ, Pairwise fun i j ↦ ‖a τ i‖ / 2 + ‖a τ j‖ / 2 ≤ ‖c τ i - c τ j‖) (i : ι)
    {v : ℂ} (hv : ‖v‖ ≤ 1 / 4) (s t : ℝ) :
    configurationFlow c a s t (c s i + a s i * v) = c t i + a t i * v := by
  have hci : Differentiable ℝ fun σ ↦ c σ i := (contDiff_pi.1 hc i).differentiable (by norm_num)
  have hai : Differentiable ℝ fun σ ↦ a σ i := (contDiff_pi.1 ha i).differentiable (by norm_num)
  refine timeDependentFlowOf_eq_of_forall_hasMFDerivAt
    (fun _ ↦ (contMDiff_one_configurationField hc ha ha₀).contMDiffAt)
    (γ := fun σ ↦ c σ i + a σ i * v) (fun σ ↦ ?_) s t
  have h : HasDerivAt (fun σ ↦ c σ i + a σ i * v)
      (configurationField c a σ (c σ i + a σ i * v)) σ := by
    rw [configurationField_add_mul (ha₀ σ) (hsep σ) i hv]
    exact (hci σ).hasDerivAt.add ((hai σ).hasDerivAt.mul_const v)
  exact h.hasFDerivAt.hasMFDerivAt

omit hR in
/-- **The flow moving the input discs carries the centers at `s` to the centers at `t`.** -/
theorem configurationFlow_center
    (hsep : ∀ τ, Pairwise fun i j ↦ ‖a τ i‖ / 2 + ‖a τ j‖ / 2 ≤ ‖c τ i - c τ j‖) (i : ι)
    (s t : ℝ) : configurationFlow c a s t (c s i) = c t i := by
  simpa using configurationFlow_add_mul hc ha ha₀ hsep i (v := 0) (by norm_num) s t

/-- **The flow moving the input discs carries the sphere minus the centers at `s` onto the sphere
minus the centers at `t`.** -/
theorem configurationFlow_ne_iff
    (hsep : ∀ τ, Pairwise fun i j ↦ ‖a τ i‖ / 2 + ‖a τ j‖ / 2 ≤ ‖c τ i - c τ j‖) (s t : ℝ)
    (w : ℂ) : (∀ i, configurationFlow c a s t w ≠ c t i) ↔ ∀ i, w ≠ c s i := by
  refine forall_congr' fun i ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← configurationFlow_configurationFlow hc ha ha₀ hR s t w, h,
      configurationFlow_center hc ha ha₀ hsep]
  · rw [h, configurationFlow_center hc ha ha₀ hsep]

/-- **The flow moving the input discs carries the truncation at `s` onto the truncation at `t`**,
if the truncation is cut along circles of the inner input discs, `exp (-2πr) ≤ 1 / 2`, and along a
circle outside the disc of radius `R`: the flow carries these circles to each other. -/
theorem configurationFlow_mem_puncturedSphereTruncation_iff
    (hsep : ∀ τ, Pairwise fun i j ↦ ‖a τ i‖ / 2 + ‖a τ j‖ / 2 ≤ ‖c τ i - c τ j‖) {r : ℝ}
    (hr : Real.exp (-(2 * π * r)) ≤ 1 / 2) (hRr : R ≤ 2 * Real.exp (2 * π * r)) (s t : ℝ)
    (w : ℂ) : configurationFlow c a s t w ∈ puncturedSphereTruncation (c t) (a t) r ↔
      w ∈ puncturedSphereTruncation (c s) (a s) r := by
  -- The flow carries points off the truncation at `s` to points off that at `t`.
  have key (s t : ℝ) {w : ℂ} (hw : w ∉ puncturedSphereTruncation (c s) (a s) r) :
      configurationFlow c a s t w ∉ puncturedSphereTruncation (c t) (a t) r := by
    rw [mem_puncturedSphereTruncation, not_and_or, not_forall] at hw ⊢
    rcases hw with ⟨i, hi⟩ | hw
    · refine Or.inl ⟨i, ?_⟩
      rw [not_le] at hi ⊢
      have hai := norm_pos_iff.2 (ha₀ s i)
      set v := (w - c s i) / a s i with hv
      have hv' : ‖v‖ < Real.exp (-(2 * π * r)) / 2 := by
        rw [hv, norm_div, div_lt_iff₀ hai]
        linarith
      have hwv : w = c s i + a s i * v := by
        rw [hv, mul_div_cancel₀ _ (ha₀ s i), add_sub_cancel]
      rw [hwv, configurationFlow_add_mul hc ha ha₀ hsep i (by linarith) s t, add_sub_cancel_left,
        norm_mul]
      have := mul_lt_mul_of_pos_left hv' (norm_pos_iff.2 (ha₀ t i))
      linarith
    · rw [configurationFlow_of_lt_norm hc ha ha₀ hR (hRr.trans_lt (not_le.1 hw))]
      exact Or.inr hw
  refine ⟨fun h ↦ by_contra fun hw ↦ key s t hw h, fun h ↦ by_contra fun hw ↦ key t s hw ?_⟩
  rwa [configurationFlow_configurationFlow hc ha ha₀ hR]

omit hR in
/-- **The flow moving the input discs is the identity while the configuration is constant.** If
`c` and `a` are constant between the times `s` and `t`, then the flow from `s` to `t` is the
identity: the velocities `c_i'` and `a_i'` vanish between them, also at `s` and `t`
themselves. -/
theorem configurationFlow_eq_self_of_forall_mem_uIcc {s t : ℝ}
    (hcs : ∀ σ ∈ uIcc s t, c σ = c s) (has : ∀ σ ∈ uIcc s t, a σ = a s) (w : ℂ) :
    configurationFlow c a s t w = w := by
  rcases eq_or_ne s t with rfl | hst
  · exact configurationFlow_self s w
  refine timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero
    (contMDiff_one_configurationField hc ha ha₀) s t fun σ hσ ↦ ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [deriv_eq_zero_of_forall_mem_uIcc_eq hst (fun σ h ↦ congrFun (hcs σ h) i) hσ,
    deriv_eq_zero_of_forall_mem_uIcc_eq hst (fun σ h ↦ congrFun (has σ h) i) hσ]
  simp only [zero_div, zero_mul, add_zero, smul_zero]
  -- the two zeros are those of `ℂ` and of its tangent space `TangentSpace 𝓘(ℝ, ℂ) w = ℂ`
  rfl

end Flow

end TauCeti.ThricePuncturedSphere
