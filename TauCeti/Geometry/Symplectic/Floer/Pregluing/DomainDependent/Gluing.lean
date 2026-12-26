/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Gluing a Floer cylinder to domain-dependent Floer data

Let `(V, ω)` be a finite-dimensional symplectic vector space, `J_t` a family of endomorphisms and
`H_t` a Hamiltonian, both of period one in `t`, and let `x` be a one-periodic orbit of `X_{H_t}`.
Many of the cylinders that break in the one-dimensional moduli spaces of Floer theory carry
domain-dependent Floer data `(J, K_s, K_t)` rather than the cylindrical datum `K = H_t dt`: a
continuation cylinder, or the pair of pants capped at one input by a PSS plane and read on the
cylinder (`TauCeti.Floer.cappedCylinderComponent`). Let `u` solve the Floer equation

`∂s u - X_{K_s^u}(u) + J_u(u) (∂t u - X_{K_t^u}(u)) = 0`

(`TauCeti.SymplecticForm.floerOperator`) of data `(J_u, K_s^u, K_t^u)` and `v` that of data
`(J_v, K_s^v, K_t^v)` on the strip `ℝ × [0, 1]`, with `u` converging to `x` in `C¹` at the rate
`e^{-κ s}` as `s → +∞` and `v` at the rate `e^{κ s}` as `s → -∞`, and suppose that these data are
the cylindrical data `(J_t, 0, H_t)` for `s` large along `u` and for `-s` large along `v`. Along the
pre-glued map `w_R` (`TauCeti.Floer.preglue`) take data `(J_R, K_s^R, K_t^R)` which, for every large
`R`, are those of `u` translated by `R` on `s < 0` and those of `v` translated by `-R` on `s ≥ 0`.
The linear estimates for these data are
`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic`; this file proves the
nonlinear gluing theorem. The main results are:

* `TauCeti.SymplecticForm.`
  `exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq`:
  for every large `R` the Floer operator of `w_R` for the data `(J_R, K_s^R, K_t^R)` has `Lᵖ` norm
  `O(e^{-κ R})` on the strip, for every `1 ≤ p ≤ ∞`. On the neck `[-1, 1] × [0, 1]` the data are
  cylindrical for large `R`, so there the error is that of the cylindrical datum
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le`); off the neck `w_R` is
  a translate of `u` or of `v` carrying its translated data, and the error vanishes
  (`TauCeti.SymplecticForm.`
  `eventually_forall_floerOperator_preglue_eq_indicator_of_eventually_eq`).
* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`:
  if `D_u` and `D_v` have bounded right inverses on `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, then for
  every large `R` some `ξ ∈ W^{1,p}` of norm `O(e^{-κ R})` makes `w_R + ξ` a weak solution of the
  Floer equation of the data `(J_R, K_s^R, K_t^R)`. This is the Newton iteration
  `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add` along `w_R`, with the uniformly
  bounded right inverses of
  `TauCeti.SymplecticForm.`
  `eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq`.
* `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq`:
  if moreover the data are `C^ℓ` (`C^(ℓ+1)` for the Hamiltonians) and of period one in `t`, the
  structures are almost complex, and `u` and `v` are `C^ℓ` and of period one in `t`, then `w_R + ξ`
  is a `C^ℓ` cylinder of period one in `t` solving the Floer equation of the data
  `(J_R, K_s^R, K_t^R)` everywhere, within `O(e^{-κ R})` of `w_R` at every point.
* `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub`: when
  `u` is a Floer cylinder of the datum `K = H_t dt` and `v` carries data `D` that are cylindrical
  for large `-s`, the data along `w_R` can be taken to be the translate `D(s - R, t)`, and the
  glued Floer cylinders exist under hypotheses on `u`, `v` and `D` alone. This is the gluing of a
  Floer cylinder to the output end of a continuation cylinder, or of the capped pair of pants read
  on the cylinder.
* `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_add`: the
  same at the positive end, when `u` carries data `D` that are cylindrical for large `s` and `v` is
  a Floer cylinder of the datum `K = H_t dt`; the data along `w_R` are then the translate
  `D(s + R, t)`. This glues a Floer cylinder to the input end of a continuation cylinder, or of the
  capped pair of pants read on the cylinder.
* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq`:
  the glued solutions are transversal. There is `r > 0`, independent of `R`, such that for every
  large `R` the derivative of the Floer section of the data `(J_R, K_s^R, K_t^R)` around `w_R`
  (`TauCeti.SymplecticForm.floerSection`) at every `y ∈ W^{1,p}` with `‖y‖ ≤ r` has a right
  inverse of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`, and the correction `ξ` lies in that ball.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq`:
  near `w_R` the weak solutions of the Floer equation of the data `(J_R, K_s^R, K_t^R)` form a
  graph over the kernel of `D_{w_R}`, uniformly in `R`: for some right inverse `Q` of `D_{w_R}` of
  norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, the solutions `w_R + ξ` with `‖ξ‖ ≤ r` are determined by their
  kernel components `ξ - Q (D_{w_R} ξ)`, with Lipschitz constant `2`, and every element of
  `ker D_{w_R}` of norm at most `r / 2` is the kernel component of one of them.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq`:
  the same for classical solutions. Two differentiable cylinders of period one in `t` solving the
  Floer equation of the data `(J_R, K_s^R, K_t^R)`, whose differences with `w_R` have jets in the
  ball of radius `r` of `W^{1,p}` with equal kernel components, are equal.
* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub`
  and `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_sub`:
  transversality and local uniqueness of the glued cylinders at the negative end of data `D`, for
  the translated data `D(s - R, t)` and under hypotheses on `u`, `v` and `D` alone, as for their
  existence. The bounds asked of the cylindrical data of `u` are those of `D` at a large
  negative `s`. Their counterparts at the positive end, for the translated data `D(s + R, t)`, are
  in `TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.PositiveEnd`.

The data `(J_t, 0, H_t)` at every point satisfy these hypotheses, so the gluing theorems for the
cylindrical datum in `TauCeti.Geometry.Symplectic.Floer.Pregluing.Gluing` are derived from these.
The Newton iteration evaluates the coefficients at every value of `w_R + ξ`, so the bounds on `J`
and on the derivatives in the target point of `J` and of the zeroth-order term
`-X_{K_s} - J X_{K_t}` (`TauCeti.SymplecticForm.floerZerothOrder`) are global in the target point.
They are assumed for the data of `u` and of `v`, and pass to the data along `w_R`, which at every
point are data of `u` or of `v`. The graph over the kernel is the local part of the surjectivity
of the gluing map. With the a priori estimate placing every solution near the broken configuration
within reach of some `w_R`, it gives the surjectivity of the gluing map for these data
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq`, in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity`). The transfer to a closed symplectic
manifold is not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.5
  and Chapter 10, on the Newton iteration near an approximate solution and on gluing.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ} {C κ : ℝ}

omit [FiniteDimensional ℝ V] in
/-- For every large `R`, the data along `w_R` are those of `u` translated by `R` for `s < 1`, those
of `v` translated by `-R` for `s > -1`, and the cylindrical data on the neck `|s| ≤ 1`. -/
private theorem eventually_glued_data_eq
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0))) :
    ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.1 < 1 →
        Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0))) ∧
      (∀ z : ℝ × ℝ, -1 < z.1 →
        Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0))) ∧
      ∀ z : ℝ × ℝ, z.1 ∈ Icc (-1 : ℝ) 1 → Jg R z = J z.2 ∧ Ksg R z = 0 ∧ Ktg R z = H z.2 := by
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 hdu
  obtain ⟨Sv, hSv⟩ := eventually_atBot.1 hdv
  filter_upwards [hgu, hgv, eventually_ge_atTop (Su + 1), eventually_ge_atTop (1 - Sv)]
    with R hRu hRv hR₁ hR₂
  -- Near the neck both translates carry the cylindrical data.
  have hu' (z : ℝ × ℝ) (hz : -1 ≤ z.1) :
      Ju (z + (R, 0)) = J z.2 ∧ Ksu (z + (R, 0)) = 0 ∧ Ktu (z + (R, 0)) = H z.2 := by
    rw [show z + (R, 0) = (z.1 + R, z.2) from Prod.ext rfl (add_zero z.2)]
    exact hSu (z.1 + R) (by linarith) z.2
  have hv' (z : ℝ × ℝ) (hz : z.1 ≤ 1) :
      Jv (z - (R, 0)) = J z.2 ∧ Ksv (z - (R, 0)) = 0 ∧ Ktv (z - (R, 0)) = H z.2 := by
    rw [show z - (R, 0) = (z.1 - R, z.2) from Prod.ext rfl (sub_zero z.2)]
    exact hSv (z.1 - R) (by linarith) z.2
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases lt_or_ge z.1 0 with h | h
    · exact hRu z h
    · obtain ⟨h₁, h₂, h₃⟩ := hRv z h
      obtain ⟨h₄, h₅, h₆⟩ := hv' z hz.le
      obtain ⟨h₇, h₈, h₉⟩ := hu' z (by linarith)
      exact ⟨by rw [h₁, h₄, h₇], by rw [h₂, h₅, h₈], by rw [h₃, h₆, h₉]⟩
  · rcases lt_or_ge z.1 0 with h | h
    · obtain ⟨h₁, h₂, h₃⟩ := hRu z h
      obtain ⟨h₄, h₅, h₆⟩ := hu' z hz.le
      obtain ⟨h₇, h₈, h₉⟩ := hv' z (by linarith)
      exact ⟨by rw [h₁, h₄, h₇], by rw [h₂, h₅, h₈], by rw [h₃, h₆, h₉]⟩
    · exact hRv z h
  · rcases lt_or_ge z.1 0 with h | h
    · obtain ⟨h₁, h₂, h₃⟩ := hRu z h
      obtain ⟨h₄, h₅, h₆⟩ := hu' z hz.1
      exact ⟨h₁.trans h₄, h₂.trans h₅, h₃.trans h₆⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hRv z h
      obtain ⟨h₄, h₅, h₆⟩ := hv' z hz.2
      exact ⟨h₁.trans h₄, h₂.trans h₅, h₃.trans h₆⟩

omit [FiniteDimensional ℝ V] in
/-- At every point, data that agree with the translates of the data of `u` for `s < 1` and with
those of `v` for `s > -1` are the data of `u` or the data of `v` at some point. -/
private theorem glued_data_cases {R : ℝ}
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (z : ℝ × ℝ) :
    (∃ z', Jg R z = Ju z' ∧ Ksg R z = Ksu z' ∧ Ktg R z = Ktu z') ∨
      ∃ z', Jg R z = Jv z' ∧ Ksg R z = Ksv z' ∧ Ktg R z = Ktv z' := by
  rcases lt_or_ge z.1 0 with h | h
  · exact Or.inl ⟨_, h₁ z (by linarith)⟩
  · exact Or.inr ⟨_, h₂ z (by linarith)⟩

/-- A function of `(z, y)` that agrees with a `Cⁿ` function for `s < 1` and with another `Cⁿ`
function for `s > -1`, where `z = (s, t)`, is `Cⁿ`. -/
private theorem contDiff_uncurry_of_eq_of_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {f f₁ f₂ : ℝ × ℝ → E → F} (h₁ : ContDiff ℝ n (uncurry f₁)) (h₂ : ContDiff ℝ n (uncurry f₂))
    (e₁ : ∀ z : ℝ × ℝ, z.1 < 1 → f z = f₁ z) (e₂ : ∀ z : ℝ × ℝ, -1 < z.1 → f z = f₂ z) :
    ContDiff ℝ n (uncurry f) :=
  contDiff_of_contDiffOn_union_of_isOpen (s := {q : (ℝ × ℝ) × E | q.1.1 < 1})
    (t := {q | -1 < q.1.1}) (h₁.contDiffOn.congr fun q hq ↦ congrFun (e₁ q.1 hq) q.2)
    (h₂.contDiffOn.congr fun q hq ↦ congrFun (e₂ q.1 hq) q.2)
    (eq_univ_of_forall fun q ↦ by
      rcases lt_or_ge q.1.1 1 with h | h
      exacts [Or.inl h, Or.inr (by linarith : (-1 : ℝ) < q.1.1)])
    (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const)
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst))

omit [FiniteDimensional ℝ V] in
/-- Data that agree with the translates of the data of `u` for `s < 1` and with those of `v` for
`s > -1` are of period one in `t` when the data of `u` and `v` are. -/
private theorem glued_periodic {R : ℝ}
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hJup : ∀ s t, Ju (s, t + 1) = Ju (s, t)) (hKsup : ∀ s t, Ksu (s, t + 1) = Ksu (s, t))
    (hKtup : ∀ s t, Ktu (s, t + 1) = Ktu (s, t)) (hJvp : ∀ s t, Jv (s, t + 1) = Jv (s, t))
    (hKsvp : ∀ s t, Ksv (s, t + 1) = Ksv (s, t)) (hKtvp : ∀ s t, Ktv (s, t + 1) = Ktv (s, t)) :
    (∀ s t, Jg R (s, t + 1) = Jg R (s, t)) ∧ (∀ s t, Ksg R (s, t + 1) = Ksg R (s, t)) ∧
      ∀ s t, Ktg R (s, t + 1) = Ktg R (s, t) := by
  have hu (s t : ℝ) (hs : s < 1) :
      Jg R (s, t + 1) = Jg R (s, t) ∧ Ksg R (s, t + 1) = Ksg R (s, t) ∧
        Ktg R (s, t + 1) = Ktg R (s, t) := by
    obtain ⟨a, b, c⟩ := h₁ (s, t + 1) hs
    obtain ⟨a', b', c'⟩ := h₁ (s, t) hs
    simp only [a, b, c, a', b', c', Prod.mk_add_mk, add_zero, hJup, hKsup, hKtup, and_self]
  have hv (s t : ℝ) (hs : -1 < s) :
      Jg R (s, t + 1) = Jg R (s, t) ∧ Ksg R (s, t + 1) = Ksg R (s, t) ∧
        Ktg R (s, t + 1) = Ktg R (s, t) := by
    obtain ⟨a, b, c⟩ := h₂ (s, t + 1) hs
    obtain ⟨a', b', c'⟩ := h₂ (s, t) hs
    simp only [a, b, c, a', b', c', Prod.mk_sub_mk, sub_zero, hJvp, hKsvp, hKtvp, and_self]
  have h (s t : ℝ) :=
    (lt_or_ge s 0).elim (fun hs ↦ hu s t (by linarith)) fun hs ↦ hv s t (by linarith)
  exact ⟨fun s t ↦ (h s t).1, fun s t ↦ (h s t).2.1, fun s t ↦ (h s t).2.2⟩

/-- **The pre-gluing error of glued data is the cylindrical error on the neck.** If the data
`(J_R, K_s^R, K_t^R)` are those of `u` translated by `R` for `s < 1`, those of `v` translated by
`-R` for `s > -1` and the cylindrical data `(J_t, 0, H_t)` on the neck `|s| ≤ 1`, and if `u` and
`v` solve the Floer equations of their data on the strip `ℝ × [0, 1]`, then on the strip the Floer
operator of the pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)` is the indicator of the neck
`[-1, 1] × [0, 1]` times its Floer operator for the cylindrical data: off the neck `w_R` is a
translate of `u` or of `v` carrying its translated data. -/
private theorem floerOperator_preglue_eq_indicator (ω : SymplecticForm V) {R : ℝ}
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (h₃ : ∀ z : ℝ × ℝ, z.1 ∈ Icc (-1 : ℝ) 1 → Jg R z = J z.2 ∧ Ksg R z = 0 ∧ Ktg R z = H z.2)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0) :
    ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R) z =
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
          (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) (preglue x u v R)) z := by
  rintro z ⟨-, hz⟩
  by_cases hzN : z.1 ∈ Icc (-1 : ℝ) 1
  · obtain ⟨a, b, c⟩ := h₃ z hzN
    rw [indicator_of_mem (mk_mem_prod hzN hz)]
    exact ω.floerOperator_congr_data _ a b c
  rw [indicator_of_notMem fun h : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ↦ hzN h.1]
  rcases lt_or_ge z.1 (-1) with h | h
  · obtain ⟨a, b, c⟩ := h₁ z (by linarith)
    rw [ω.floerOperator_congr_data (J' := fun w ↦ Ju (w + (R, 0)))
      (Ks' := fun w ↦ Ksu (w + (R, 0))) (Kt' := fun w ↦ Ktu (w + (R, 0))) _ a b c,
      ω.floerOperator_congr_of_eventuallyEq _ _ _ (preglue_eventuallyEq_of_lt_neg_one h),
      floerOperator_comp_add_right]
    exact huF _ ⟨mem_univ _, by simpa using hz⟩
  · have h' : 1 < z.1 := lt_of_not_ge fun h'' ↦ hzN ⟨h, h''⟩
    obtain ⟨a, b, c⟩ := h₂ z (by linarith)
    have ht := ω.floerOperator_comp_add_right Jv Ksv Ktv v (-(R, 0)) z
    simp only [← sub_eq_add_neg] at ht
    rw [ω.floerOperator_congr_data (J' := fun w ↦ Jv (w - (R, 0)))
      (Ks' := fun w ↦ Ksv (w - (R, 0))) (Kt' := fun w ↦ Ktv (w - (R, 0))) _ a b c,
      ω.floerOperator_congr_of_eventuallyEq _ _ _ (preglue_eventuallyEq_of_one_lt h'), ht]
    exact hvF _ ⟨mem_univ _, by simpa using hz⟩

/-- **Locality of the pre-gluing error for domain-dependent data.** Let the data
`(J_u, K_s^u, K_t^u)` of `u` be the cylindrical data `(J_t, 0, H_t)` for large `s` and those of `v`
for large `-s`, and let the data `(J_R, K_s^R, K_t^R)` along the pre-glued map `w_R` be those of
`u` translated by `R` on `s < 0` and those of `v` translated by `-R` on `s ≥ 0`, for large `R`. If
`u` and `v` solve the Floer equations of their data on `ℝ × [0, 1]`, then for every large `R` the
Floer operator of `w_R` for the data `(J_R, K_s^R, K_t^R)` on `ℝ × [0, 1]` is the Floer operator of
`w_R` for the cylindrical datum `K = H_t dt` on the neck `[-1, 1] × [0, 1]`, and vanishes off it.
-/
theorem eventually_forall_floerOperator_preglue_eq_indicator_of_eventually_eq
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0) :
    ∀ᶠ R in atTop, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R) z =
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
          (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) z :=
  (eventually_glued_data_eq hdu hdv hgu hgv).mono fun _ ⟨h₁, h₂, h₃⟩ ↦
    floerOperator_preglue_eq_indicator ω h₁ h₂ h₃ huF hvF

/-- **The pre-gluing error of domain-dependent data.** Let `H_t` be a `C²` Hamiltonian, `J_t` a
continuous family of endomorphisms and `x` an orbit of `X_{H_t}`, and let `u` and `v` be continuous
maps converging to `x` in `C¹` at the exponential rate `κ > 0`, `u` as `s → +∞` and `v` as
`s → -∞`, as in
`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le`. Suppose that `u` solves
the Floer equation of data `(J_u, K_s^u, K_t^u)` and `v` that of data `(J_v, K_s^v, K_t^v)` on the
strip `ℝ × [0, 1]`, that these data are the cylindrical data `(J_t, 0, H_t)` for `s` large along `u`
and for `-s` large along `v`, and that for every large `R` the data `(J_R, K_s^R, K_t^R)` along the
pre-glued map `w_R` are those of `u` translated by `R` on `s < 0` and those of `v` translated by
`-R` on `s ≥ 0`. Then for every large `R` and every `1 ≤ p ≤ ∞`, the Floer operator of `w_R` for
these data lies in `Lᵖ` of the strip, with norm at most `C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq
    (ω : SymplecticForm V) (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (huc : Continuous u) (hvc : Continuous v)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ p : ℝ≥0∞, 1 ≤ p →
      MemLp (ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) p stripMeasure ∧
        (eLpNorm (ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) p
          stripMeasure).toReal ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_norm_floerOperator_preglue_le hH hJ hx hκ hud hux hdux hvd hvx hdvx
  refine exists_eventually_memLp_and_toReal_eLpNorm_le (C := 2 * max C' 0) ?_
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  -- On the strip the error is the cylindrical error on the neck, and it vanishes off the neck.
  filter_upwards [hC', eventually_forall_floerOperator_preglue_eq_indicator_of_eventually_eq
    (x := x) hdu hdv hgu hgv huF hvF] with R hR hEq p hp
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) hEq),
    mul_assoc]
  exact ω.eLpNorm_indicator_floerOperator_preglue_le (hH.of_le one_le_two) hJ
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) huc hvc
    (fun z hz ↦ (hR z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)) hp

/-- For data that agree with the translates of the data of `u` for `s < 1` and with those of `v`
for `s > -1`, so does the zeroth-order term `-X_{K_s} - J X_{K_t}` of the Floer operator. -/
private theorem floerZerothOrder_glued_eq (ω : SymplecticForm V) {R : ℝ}
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0))) :
    (∀ z : ℝ × ℝ, z.1 < 1 → ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z =
      ω.floerZerothOrder Ju Ksu Ktu (z + (R, 0))) ∧
    ∀ z : ℝ × ℝ, -1 < z.1 → ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z =
      ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0)) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := h₁ z hz
    funext y
    simp only [floerZerothOrder_def, a, b, c]
  · obtain ⟨a, b, c⟩ := h₂ z hz
    funext y
    simp only [floerZerothOrder_def, a, b, c]

omit [FiniteDimensional ℝ V] in
/-- Data that agree with the translates of the data of `u` for `s < 1` and with those of `v` for
`s > -1` are as smooth, jointly in `(z, y)`, as the data of `u` and `v`. -/
private theorem glued_contDiff {R : ℝ} {n m : WithTop ℕ∞}
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hJu : ContDiff ℝ n (uncurry Ju)) (hKsu : ContDiff ℝ m (uncurry Ksu))
    (hKtu : ContDiff ℝ m (uncurry Ktu)) (hJv : ContDiff ℝ n (uncurry Jv))
    (hKsv : ContDiff ℝ m (uncurry Ksv)) (hKtv : ContDiff ℝ m (uncurry Ktv)) :
    ContDiff ℝ n (uncurry (Jg R)) ∧ ContDiff ℝ m (uncurry (Ksg R)) ∧
      ContDiff ℝ m (uncurry (Ktg R)) := by
  -- Translations in the domain point are smooth.
  have htr (a : ℝ × ℝ) : ContDiff ℝ ⊤ fun q : (ℝ × ℝ) × V ↦ (q.1 + a, q.2) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have htr' (a : ℝ × ℝ) : ContDiff ℝ ⊤ fun q : (ℝ × ℝ) × V ↦ (q.1 - a, q.2) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  exact ⟨contDiff_uncurry_of_eq_of_eq (f₁ := fun z ↦ Ju (z + (R, 0)))
      (f₂ := fun z ↦ Jv (z - (R, 0))) (hJu.comp ((htr (R, 0)).of_le le_top))
      (hJv.comp ((htr' (R, 0)).of_le le_top)) (fun z hz ↦ (h₁ z hz).1) fun z hz ↦ (h₂ z hz).1,
    contDiff_uncurry_of_eq_of_eq (f₁ := fun z ↦ Ksu (z + (R, 0)))
      (f₂ := fun z ↦ Ksv (z - (R, 0))) (hKsu.comp ((htr (R, 0)).of_le le_top))
      (hKsv.comp ((htr' (R, 0)).of_le le_top)) (fun z hz ↦ (h₁ z hz).2.1)
      fun z hz ↦ (h₂ z hz).2.1,
    contDiff_uncurry_of_eq_of_eq (f₁ := fun z ↦ Ktu (z + (R, 0)))
      (f₂ := fun z ↦ Ktv (z - (R, 0))) (hKtu.comp ((htr (R, 0)).of_le le_top))
      (hKtv.comp ((htr' (R, 0)).of_le le_top)) (fun z hz ↦ (h₁ z hz).2.2)
      fun z hz ↦ (h₂ z hz).2.2⟩

/-- The continuity hypotheses of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add` for data that agree with the
translates of the data of `u` for `s < 1` and with those of `v` for `s > -1`: the structures, the
zeroth-order term and their derivatives in the target point are jointly continuous. -/
private theorem glued_continuous (ω : SymplecticForm V) {R : ℝ}
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0))) :
    Continuous (uncurry (Jg R)) ∧
      Continuous (uncurry (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R))) ∧
      Continuous (uncurry fun z ↦ fderiv ℝ (Jg R z)) ∧
      Continuous (uncurry fun z ↦ fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z)) := by
  have htr (a : ℝ × ℝ) : ContDiff ℝ ⊤ fun q : (ℝ × ℝ) × V ↦ (q.1 + a, q.2) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have htr' (a : ℝ × ℝ) : ContDiff ℝ ⊤ fun q : (ℝ × ℝ) × V ↦ (q.1 - a, q.2) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  obtain ⟨hGu, hGv⟩ := floerZerothOrder_glued_eq ω h₁ h₂
  have hZu := (ω.contDiff_uncurry_floerZerothOrder hJu hKsu hKtu).comp ((htr (R, 0)).of_le le_top)
  have hZv := (ω.contDiff_uncurry_floerZerothOrder hJv hKsv hKtv).comp ((htr' (R, 0)).of_le le_top)
  refine ⟨(glued_contDiff h₁ h₂ hJu hKsu hKtu hJv hKsv hKtv).1.continuous,
    contDiff_zero.1 (contDiff_uncurry_of_eq_of_eq
      (f₁ := fun z ↦ ω.floerZerothOrder Ju Ksu Ktu (z + (R, 0)))
      (f₂ := fun z ↦ ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0)))
      (hZu.of_le zero_le_one) (hZv.of_le zero_le_one) hGu hGv),
    contDiff_zero.1 (contDiff_uncurry_of_eq_of_eq (f := fun z ↦ fderiv ℝ (Jg R z))
      (f₁ := fun z ↦ fderiv ℝ (Ju (z + (R, 0)))) (f₂ := fun z ↦ fderiv ℝ (Jv (z - (R, 0))))
      (contDiff_zero.2 (continuous_fderiv_slice_right (f := fun z ↦ Ju (z + (R, 0)))
        (hJu.comp ((htr (R, 0)).of_le le_top))))
      (contDiff_zero.2 (continuous_fderiv_slice_right (f := fun z ↦ Jv (z - (R, 0)))
        (hJv.comp ((htr' (R, 0)).of_le le_top))))
      (fun z hz ↦ congrArg (fderiv ℝ) (h₁ z hz).1) fun z hz ↦ congrArg (fderiv ℝ) (h₂ z hz).1),
    contDiff_zero.1 (contDiff_uncurry_of_eq_of_eq
      (f := fun z ↦ fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z))
      (f₁ := fun z ↦ fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu (z + (R, 0))))
      (f₂ := fun z ↦ fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0))))
      (contDiff_zero.2 (continuous_fderiv_slice_right
        (f := fun z ↦ ω.floerZerothOrder Ju Ksu Ktu (z + (R, 0))) hZu))
      (contDiff_zero.2 (continuous_fderiv_slice_right
        (f := fun z ↦ ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0))) hZv))
      (fun z hz ↦ congrArg (fderiv ℝ) (hGu z hz)) fun z hz ↦ congrArg (fderiv ℝ) (hGv z hz))⟩

/-- The pointwise hypotheses of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add` for data that agree with the
translates of the data of `u` for `s < 1` and with those of `v` for `s > -1`, from the same
hypotheses on the data of `u` and of `v`, with the derivatives in the target point taken as
`fderiv`. -/
private theorem glued_pointwise (ω : SymplecticForm V) {R C₀ : ℝ} {K M L N : ℝ≥0}
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (h₁ : ∀ z : ℝ × ℝ, z.1 < 1 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (h₂ : ∀ z : ℝ × ℝ, -1 < z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    (∀ z y, ‖Jg R z y‖ ≤ C₀) ∧
      (∀ z y, HasFDerivAt (Jg R z) (fderiv ℝ (Jg R z) y) y) ∧
      (∀ z y, ‖fderiv ℝ (Jg R z) y‖ ≤ K) ∧
      (∀ z, LipschitzWith M (fderiv ℝ (Jg R z))) ∧
      (∀ z y, HasFDerivAt (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z)
        (fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z) y) y) ∧
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z) y‖ ≤ L) ∧
      (∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z))) ∧
      (∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ksg R z)) y) ∧
      ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ktg R z)) y := by
  obtain ⟨hGu, hGv⟩ := floerZerothOrder_glued_eq ω h₁ h₂
  -- At every point the zeroth-order term is that of `u` or of `v` at some point.
  have hG (z : ℝ × ℝ) :
      (∃ z', ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z = ω.floerZerothOrder Ju Ksu Ktu z') ∨
        ∃ z', ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z = ω.floerZerothOrder Jv Ksv Ktv z' := by
    rcases lt_or_ge z.1 0 with h | h
    exacts [Or.inl ⟨_, hGu z (by linarith)⟩, Or.inr ⟨_, hGv z (by linarith)⟩]
  have hZu := ω.contDiff_uncurry_floerZerothOrder hJu hKsu hKtu
  have hZv := ω.contDiff_uncurry_floerZerothOrder hJv hKsv hKtv
  -- The slices `y ↦ f (z, y)` of a `C¹` function are differentiable.
  have hsl (z : ℝ × ℝ) (y : V) : DifferentiableAt ℝ (fun y' : V ↦ ((z, y') : (ℝ × ℝ) × V)) y :=
    (differentiableAt_const z).prodMk differentiableAt_id
  refine ⟨fun z y ↦ ?_, fun z y ↦ ?_, fun z y ↦ ?_, fun z ↦ ?_, fun z y ↦ ?_, fun z y ↦ ?_,
    fun z ↦ ?_, fun z y ↦ ?_, fun z y ↦ ?_⟩
  · rcases glued_data_cases h₁ h₂ z with ⟨z', a, -, -⟩ | ⟨z', a, -, -⟩ <;> rw [a]
    exacts [hJuC z' y, hJvC z' y]
  · rcases glued_data_cases h₁ h₂ z with ⟨z', a, -, -⟩ | ⟨z', a, -, -⟩ <;> rw [a]
    exacts [((hJu.differentiable one_ne_zero (z', y)).comp y (hsl z' y)).hasFDerivAt,
      ((hJv.differentiable one_ne_zero (z', y)).comp y (hsl z' y)).hasFDerivAt]
  · rcases glued_data_cases h₁ h₂ z with ⟨z', a, -, -⟩ | ⟨z', a, -, -⟩ <;> rw [a]
    exacts [hJu'K z' y, hJv'K z' y]
  · rcases glued_data_cases h₁ h₂ z with ⟨z', a, -, -⟩ | ⟨z', a, -, -⟩ <;> rw [a]
    exacts [hJu'L z', hJv'L z']
  · rcases hG z with ⟨z', a⟩ | ⟨z', a⟩ <;> rw [a]
    exacts [((hZu.differentiable one_ne_zero (z', y)).comp y (hsl z' y)).hasFDerivAt,
      ((hZv.differentiable one_ne_zero (z', y)).comp y (hsl z' y)).hasFDerivAt]
  · rcases hG z with ⟨z', a⟩ | ⟨z', a⟩ <;> rw [a]
    exacts [hGu'K z' y, hGv'K z' y]
  · rcases hG z with ⟨z', a⟩ | ⟨z', a⟩ <;> rw [a]
    exacts [hGu'L z', hGv'L z']
  · rcases glued_data_cases h₁ h₂ z with ⟨z', -, a, -⟩ | ⟨z', -, a, -⟩ <;> rw [a]
    exacts [((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hKsu).differentiable
      one_ne_zero (z', y)).comp y (hsl z' y),
      ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hKsv).differentiable
        one_ne_zero (z', y)).comp y (hsl z' y)]
  · rcases glued_data_cases h₁ h₂ z with ⟨z', -, -, a⟩ | ⟨z', -, -, a⟩ <;> rw [a]
    exacts [((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hKtu).differentiable
      one_ne_zero (z', y)).comp y (hsl z' y),
      ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hKtv).differentiable
        one_ne_zero (z', y)).comp y (hsl z' y)]

omit [FiniteDimensional ℝ V] in
/-- The cylindrical data `(J_t, 0, H_t)` are the data of `u` for `s` eventually along a nontrivial
filter, such as `s` large or `-s` large, so they are as smooth as those, of period one in `t` when
those are, and the `J_t` square to `-1` when those of `u` do. -/
theorem cylindrical_data_of_eventually_eq {l : Filter ℝ} [l.NeBot]
    (hdu : ∀ᶠ s in l, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t) :
    (∀ {n : WithTop ℕ∞}, ContDiff ℝ n (uncurry Ju) → ContDiff ℝ n (uncurry J)) ∧
      (∀ {n : WithTop ℕ∞}, ContDiff ℝ n (uncurry Ktu) → ContDiff ℝ n (uncurry H)) ∧
      ((∀ s t, Ju (s, t + 1) = Ju (s, t)) → Periodic J 1) ∧
      ((∀ s t, Ktu (s, t + 1) = Ktu (s, t)) → Periodic H 1) ∧
      ((∀ z y, Ju z y * Ju z y = -1) → ∀ t y, J t y * J t y = -1) := by
  obtain ⟨S, hS⟩ := hdu.exists
  refine ⟨fun hJu ↦ contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hJu
      (hdu.mono fun _ h t ↦ (h t).1),
    fun hKtu ↦ contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hKtu
      (hdu.mono fun _ h t ↦ (h t).2.2), fun hJup t ↦ ?_, fun hKtup t ↦ ?_, fun hJu2 t y ↦ ?_⟩
  · rw [← (hS (t + 1)).1, ← (hS t).1, hJup]
  · rw [← (hS (t + 1)).2.2, ← (hS t).2.2, hKtup]
  · rw [← (hS t).1]
    exact hJu2 _ y

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniformly in `R`, along the pre-glued map `w_R` with the data `(J_R, K_s^R, K_t^R)`: right
inverses of `D_{w_R}` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, a defect `F_R(w_R)` in `Lᵖ` of norm
`O(e^{-κ R})`, a bound `B'` on `∂t w_R`, and the agreement of the data with the translated data of
`u` for `s < 1` and of `v` for `s > -1`. These are the inputs of the Newton iteration along `w_R`
shared by the gluing theorems below. -/
private theorem exists_eventually_rightInverse_and_memLp_floerOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKtu : ContDiff ℝ 2 (uncurry Ktu))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) :
    ∃ Cd B' : ℝ, 0 ≤ B' ∧ (∀ R, AEStronglyMeasurable (preglue x u v R) stripMeasure ∧
        ∀ z, ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ B') ∧
      ∀ᶠ R in atTop, (∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
          (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).comp Q =
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖)) ∧
        MemLp (ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) p stripMeasure ∧
        (eLpNorm (ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) p
          stripMeasure).toReal ≤ Cd * Real.exp (-(κ * R)) ∧
        (∀ z : ℝ × ℝ, z.1 < 1 →
          Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0))) ∧
        ∀ z : ℝ × ℝ, -1 < z.1 →
          Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)) := by
  -- The cylindrical data are as smooth as the data of `u`, which they are for large `s`.
  have hJ : ContDiff ℝ 1 (uncurry J) :=
    contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hJu (hdu.mono fun _ h t ↦ (h t).1)
  have hH : ContDiff ℝ 2 (uncurry H) :=
    contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hKtu (hdu.mono fun _ h t ↦ (h t).2.2)
  obtain ⟨hux', hdux', hvx', hdvx'⟩ := tendstoUniformly_ends_of_exp hκ hux hdux hvx hdvx
  have hQ := ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq hJ hH
    hJp hHp hx hxp hu hv hux' hdux' hvx' hdvx' hdu hdv hgu hgv hQu hQv
  obtain ⟨Cd, hCd⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (Eventually.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _)
      (hux.mono fun _ h t _ ↦ h t) (hdux.mono fun _ h t _ ↦ h t)
      (Eventually.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _)
      (hvx.mono fun _ h t _ ↦ h t) (hdvx.mono fun _ h t _ ↦ h t) hdu hdv hgu hgv huF hvF
  obtain ⟨B', hwB⟩ := ω.exists_forall_norm_fderiv_preglue_apply_le (hH.of_le one_le_two) hx hxp
    (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) huB hvB
  refine ⟨Cd, B', (norm_nonneg _).trans (hwB 0 0), fun R ↦ ⟨?_, hwB R⟩, ?_⟩
  · exact (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)).continuous.aestronglyMeasurable
  · filter_upwards [hQ, hCd, eventually_glued_data_eq hdu hdv hgu hgv] with R hQR hF ⟨h₁, h₂, _⟩
    exact ⟨hQR, (hF p Fact.out).1, (hF p Fact.out).2, h₁, h₂⟩

/-- **Gluing a Floer cylinder to domain-dependent data, weakly.** Let
`2 < p < ∞`. Let `J_t` and `H_t` be of period one in `t`, and `x` an orbit of `X_{H_t}` of period
one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as
`s → +∞` and `v` as `s → -∞`, with bounded `t`-derivatives, solving on the strip `ℝ × [0, 1]` the
Floer equations of data `(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)`, where `J_u`, `J_v` are
`C¹` and the Hamiltonians are `C²`, jointly in `(z, y)`. Suppose that these data are the cylindrical
data `(J_t, 0, H_t)` for `s` large along `u` and for `-s` large along `v`, that for every large `R`
the data `(J_R, K_s^R, K_t^R)` are those of `u` translated by `R` on `s < 0` and those of `v`
translated by `-R` on `s ≥ 0`, and that the linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses. Suppose finally that
`J_u` and `J_v` are bounded, with derivatives in the target point bounded and Lipschitz, and that
the zeroth-order terms `-X_{K_s} - J X_{K_t}` of both data have derivatives in the target point
bounded and Lipschitz, all uniformly in the domain point. Then there is `C` such that for every
large `R` some `ξ ∈ W^{1,p}` of norm at most `C e^{-κ R}` makes `w_R + ξ`, with `w_R` the
pre-glued map, a weak solution of the Floer equation of the data `(J_R, K_s^R, K_t^R)`: with the
continuous value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`, almost everywhere on the strip,
`∂s w_R + ξ_s - X_{K_s^R}(w_R + ξ) + J_R(w_R + ξ) (∂t w_R + ξ_t - X_{K_t^R}(w_R + ξ)) = 0`. -/
theorem exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
            ω.hamiltonianVectorField (Ksg R z) (preglue x u v R z + continuousValue p ξ z) +
          Jg R z (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (Ktg R z) (preglue x u v R z + continuousValue p ξ z)) =
          0 := by
  -- Uniformly in `R`: right inverses of `D_{w_R}` bounded by `Q₀`, a defect `O(e^{-κ R})` in
  -- `Lᵖ`, and a bound `B'` on `∂t w_R`.
  obtain ⟨Cd, B', hB', hw, hev⟩ :=
    exists_eventually_rightInverse_and_memLp_floerOperator_preglue_of_eventually_eq ω hJp hHp hx
      hxp hu hv hκ hux hdux hvx hdvx hJu hKtu hdu hdv hgu hgv huF hvF hQu hQv huB hvB
  set Q₀ := 8 * (‖Qu‖ + ‖Qv‖)
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  -- For large `R` the defect is small against these constants, and the Newton iteration applies.
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop (2 * Q₀ ^ 2 * Λ * Cd) hκ
  refine ⟨2 * Q₀ * Cd, ?_⟩
  filter_upwards [hev, hexp.eventually_lt_const one_pos]
    with R ⟨⟨Q, hQR, hQn⟩, hFm, hFn, h₁, h₂⟩ hRs
  obtain ⟨hJc, hGc, hJ'c, hG'c⟩ := glued_continuous ω hJu hKsu hKtu hJv hKsv hKtv h₁ h₂
  obtain ⟨hJC, hJd, hJ'K, hJ'L, hGd, hG'K, hG'L, hKs, hKt⟩ := glued_pointwise ω hJu hKsu hKtu hJv
    hKsv hKtv h₁ h₂ hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  obtain ⟨ξ, -, hξn, hξ⟩ := exists_mem_range_norm_le_ae_floer_add (ω := ω)
    (J' := fun z ↦ fderiv ℝ (Jg R z))
    (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z)) hp hpt hJc hGc hJ'c
    hG'c (hw R).1 (hw R).2 hJC hJd hJ'K hJ'L hGd hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _)
    hQR hFm
    (calc _ ≤ 2 * Q₀ ^ 2 * Λ * (Cd * Real.exp (-(κ * R))) := by gcongr
      _ = 2 * Q₀ ^ 2 * Λ * Cd * Real.exp (-(κ * R)) := by ring
      _ < 1 := hRs)
  refine ⟨ξ, hξn.trans ?_, (ae_floer_add_iff ξ).1 hξ⟩
  calc _ ≤ 2 * Q₀ * (Cd * Real.exp (-(κ * R))) := by gcongr
    _ = _ := by ring

/-- **Gluing a Floer cylinder to domain-dependent data.** Let `2 < p < ∞` and
`1 ≤ ℓ`. Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`,
suppose moreover that `u`, `v` and the structures `J_u`, `J_v` are `C^ℓ`, that the Hamiltonians of
both data are `C^(ℓ+1)`, all of period one in `t`, and that `J_u` and `J_v` are almost complex
structures. Then there is `C` such that for every large `R` there is a `C^ℓ` cylinder of period one
in `t` solving the Floer equation of the data `(J_R, K_s^R, K_t^R)` everywhere, within `C e^{-κ R}`
at every point of the pre-glued map `w_R`. The cylindrical data `(J_t, 0, H_t)` inherit their
smoothness and periodicity from the data of `u`, which they are for large `s`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ ℓ (uncurry Ju)) (hKsu : ContDiff ℝ (ℓ + 1) (uncurry Ksu))
    (hKtu : ContDiff ℝ (ℓ + 1) (uncurry Ktu)) (hJv : ContDiff ℝ ℓ (uncurry Jv))
    (hKsv : ContDiff ℝ (ℓ + 1) (uncurry Ksv)) (hKtv : ContDiff ℝ (ℓ + 1) (uncurry Ktv))
    (hJup : ∀ s t, Ju (s, t + 1) = Ju (s, t)) (hKsup : ∀ s t, Ksu (s, t + 1) = Ksu (s, t))
    (hKtup : ∀ s t, Ktu (s, t + 1) = Ktu (s, t)) (hJvp : ∀ s t, Jv (s, t + 1) = Jv (s, t))
    (hKsvp : ∀ s t, Ksv (s, t + 1) = Ksv (s, t)) (hKtvp : ∀ s t, Ktv (s, t + 1) = Ktv (s, t))
    (hJu2 : ∀ z y, Ju z y * Ju z y = -1) (hJv2 : ∀ z y, Jv z y * Jv z y = -1)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (Jg R) (Ksg R) (Ktg R) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  -- The cylindrical data are the data of `u` for large `s`: smooth and of period one in `t`.
  have hH : ContDiff ℝ (ℓ + 1) (uncurry H) :=
    contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hKtu (hdu.mono fun _ h t ↦ (h t).2.2)
  obtain ⟨S, hS⟩ := hdu.exists
  have hJp : Periodic J 1 := fun t ↦ by rw [← (hS (t + 1)).1, ← (hS t).1, hJup]
  have hHp : Periodic H 1 := fun t ↦ by rw [← (hS (t + 1)).2.2, ← (hS t).2.2, hKtup]
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq hp
    hpt hJp hHp hx hxp (hu.of_le hℓ') (hv.of_le hℓ') hκ hux hdux hvx hdvx
    (hJu.of_le hℓ') (hKsu.of_le (WithTop.coe_le_coe.2 h2)) (hKtu.of_le (WithTop.coe_le_coe.2 h2))
    (hJv.of_le hℓ') (hKsv.of_le (WithTop.coe_le_coe.2 h2)) (hKtv.of_le (WithTop.coe_le_coe.2 h2))
    hdu hdv hgu hgv
    huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  refine ⟨‖continuousValue (V := V) p‖ * C', ?_⟩
  filter_upwards [hC', eventually_glued_data_eq hdu hdv hgu hgv] with R ⟨ξ, hξn, hξ⟩ ⟨h₁, h₂, _⟩
  -- The pre-glued map is `C^ℓ` and of period one in `t`, as `x`, `u` and `v` are.
  have hw : ContDiff ℝ ℓ (preglue x u v R) := contDiff_preglue
    ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField hH hx).of_le le_self_add) hu hv
  have hwp (s t : ℝ) : preglue x u v R (s, t + 1) = preglue x u v R (s, t) :=
    periodic_preglue hxp (fun s t ↦ hup s t) (fun s t ↦ hvp s t) s t
  -- The glued data are as smooth as the data of `u` and `v`, of period one in `t`, and almost
  -- complex.
  obtain ⟨hJg, hKsg, hKtg⟩ := glued_contDiff h₁ h₂ hJu hKsu hKtu hJv hKsv hKtv
  have hper : (∀ s t, Jg R (s, t + 1) = Jg R (s, t)) ∧ (∀ s t, Ksg R (s, t + 1) = Ksg R (s, t)) ∧
      ∀ s t, Ktg R (s, t + 1) = Ktg R (s, t) :=
    glued_periodic h₁ h₂ hJup hKsup hKtup hJvp hKsvp hKtvp
  have hJ2 (z : ℝ × ℝ) (y : V) : Jg R z y * Jg R z y = -1 := by
    rcases glued_data_cases h₁ h₂ z with ⟨z', a, -, -⟩ | ⟨z', a, -, -⟩ <;> rw [a]
    exacts [hJu2 z' y, hJv2 z' y]
  -- Elliptic regularity: the weak solution `w_R + ξ` is a `C^ℓ` solution.
  refine ⟨fun z ↦ preglue x u v R z + continuousValue p ξ z,
    ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ hJg hKsg hKtg hper.1 hper.2.1 hper.2.2
      hw hwp ξ (Eventually.of_forall fun z ↦ hJ2 z _) hξ,
    fun s t ↦ by simp only [hwp, continuousValue_add_one hp hpt],
    ω.floerOperator_add_continuousValue_eq_zero_of_ae_floer hp hpt hℓ hJg hKsg hKtg hper.1
      hper.2.1 hper.2.2 hw hwp ξ (Eventually.of_forall fun z ↦ hJ2 z _) hξ,
    fun z ↦ ?_⟩
  rw [add_sub_cancel_left]
  calc ‖continuousValue p ξ z‖ ≤ ‖continuousValue p ξ‖ := (continuousValue p ξ).norm_coe_le_norm z
    _ ≤ ‖continuousValue (V := V) p‖ * ‖ξ‖ := (continuousValue p).le_opNorm ξ
    _ ≤ ‖continuousValue (V := V) p‖ * (C' * Real.exp (-(κ * R))) := by gcongr
    _ = _ := by ring

/-- When the data `D = (J_v, K_s^v, K_t^v)` are the cylindrical data `(J_t, 0, H_t)` for `s`
eventually along a nontrivial filter, such as `s` large or `-s` large, bounds on `J_v` and on the
derivatives in the target point of `J_v` and of the zeroth-order term of `D` are bounds of the same
kind for the cylindrical data, read off at one such `s`. -/
theorem cylindrical_bounds_of_eventually_eq (ω : SymplecticForm V) {l : Filter ℝ}
    [l.NeBot] (hdv : ∀ᶠ s in l, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K)
    (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z)) :
    (∀ z y, ‖J (z : ℝ × ℝ).2 y‖ ≤ C₀) ∧
      (∀ z y, ‖fderiv ℝ (J (z : ℝ × ℝ).2) y‖ ≤ K) ∧ (∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K) ∧
      (∀ z : ℝ × ℝ, LipschitzWith M (fderiv ℝ (J z.2))) ∧
      (∀ z, LipschitzWith M (fderiv ℝ (Jv z))) ∧
      (∀ z y, ‖fderiv ℝ
        (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L) ∧
      (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L) ∧
      (∀ z, LipschitzWith N
        (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z))) ∧
      ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z)) := by
  -- The cylindrical data are the data `D` at some `s = S` eventually along `l`.
  obtain ⟨S, hS⟩ := hdv.exists
  have hJS (t : ℝ) : J t = Jv (S, t) := (hS t).1.symm
  have hJvf (z : ℝ × ℝ) : fderiv ℝ (Jv z) = J'v z := funext fun y ↦ (hJv' z y).fderiv
  have hGvf (z : ℝ × ℝ) : fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) = G'v z :=
    funext fun y ↦ (hGv' z y).fderiv
  have hGS (z : ℝ × ℝ) : ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z =
      ω.floerZerothOrder Jv Ksv Ktv (S, z.2) := by
    obtain ⟨a, b, c⟩ := hS z.2
    funext y
    simp only [floerZerothOrder_def, a, b, c, Pi.zero_def]
  exact ⟨fun z y ↦ by rw [hJS z.2]; exact hJvC _ y,
    fun z y ↦ by rw [hJS z.2, hJvf]; exact hJ'vK _ y, fun z y ↦ by rw [hJvf]; exact hJ'vK z y,
    fun z ↦ by rw [hJS z.2, hJvf]; exact hJ'vL _, fun z ↦ by rw [hJvf]; exact hJ'vL z,
    fun z y ↦ by rw [hGS, hGvf]; exact hG'vK _ y, fun z y ↦ by rw [hGvf]; exact hG'vK z y,
    fun z ↦ by rw [hGS, hGvf]; exact hG'vL _, fun z ↦ by rw [hGvf]; exact hG'vL z⟩

/-- **Gluing a Floer cylinder to the negative end of domain-dependent data.** Let `2 < p < ∞` and
`1 ≤ ℓ`, and let `x` be an orbit of `X_{H_t}` of period one. Let `u` be a Floer cylinder of the
datum `K = H_t dt` and `v` a solution of the Floer equation of data `D = (J_v, K_s^v, K_t^v)` that
are the cylindrical data `(J_t, 0, H_t)` for large `-s`, such as a continuation cylinder or the
capped pair of pants read on the cylinder; so `J` and `H` are as smooth as `D`, and of period one
in `t` when `D` is. Suppose that `u` and `v` are `C^ℓ` and of period one in `t`, converge to `x`
in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, have bounded
`t`-derivatives, and that their linearized operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)`
have bounded right inverses. Suppose that `D` is
of period one in `t`, `J_v` is a jointly `C^ℓ` family of almost complex structures and `K_s^v`,
`K_t^v` are jointly `C^(ℓ+1)`, and that `J_v` is bounded, with derivatives `J'_v` of `J_v` and
`G'_v` of the zeroth-order term `G_v = -X_{K_s^v} - J_v X_{K_t^v}` in the target point that are
bounded and Lipschitz. Then there is `C'` such that for every large `R` there is a `C^ℓ` cylinder of
period one in `t` solving the Floer equation of the translated data `D(s - R, t)` everywhere,
within `C' e^{-κ R}` of the pre-glued map `w_R` at every point. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v)
    (hup : ∀ s t, u (s, t + 1) = u (s, t)) (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hJvs : ContDiff ℝ ℓ fun y : (ℝ × ℝ) × V ↦ Jv y.1 y.2)
    (hKsv : ContDiff ℝ (ℓ + 1) (uncurry Ksv)) (hKtv : ContDiff ℝ (ℓ + 1) (uncurry Ktv))
    (hDvp : ∀ s t, Jv (s, t + 1) = Jv (s, t) ∧ Ksv (s, t + 1) = Ksv (s, t) ∧
      Ktv (s, t + 1) = Ktv (s, t))
    (hJv2 : ∀ z y, Jv z y * Jv z y = -1)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'v : ℝ × ℝ → V → V →L[ℝ] V}
    (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀) (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y)
    (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K) (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
        (fun z ↦ Ktv (z - (R, 0))) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  -- The cylindrical data `(J_t, 0, H_t)` are the data `D` at a large negative `s`, so the
  -- hypotheses on the data of `u` follow from those on `D`.
  obtain ⟨hJ, hH, hJp, hHp, hJ2⟩ := cylindrical_data_of_eventually_eq hdv
  obtain ⟨hJuC, hJu'K, hJv'K, hJu'L, hJv'L, hGu'K, hGv'K, hGu'L, hGv'L⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdv hJvC hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL
  -- Along `w_R` the translated data `D(s - R, t)` are the cylindrical data on `s < 0`.
  exact ω.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq hp hpt hℓ
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (Jg := fun R z ↦ Jv (z - (R, 0))) (Ksg := fun R z ↦ Ksv (z - (R, 0)))
    (Ktg := fun R z ↦ Ktv (z - (R, 0))) hx hxp hu hv hup hvp hκ hux hdux hvx hdvx
    (hJ hJvs).uncurry_comp_snd contDiff_const (hH hKtv).uncurry_comp_snd hJvs hKsv hKtv
    (fun _ t ↦ hJp (fun s t ↦ (hDvp s t).1) t) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHp (fun s t ↦ (hDvp s t).2.2) t) (fun s t ↦ (hDvp s t).1) (fun s t ↦ (hDvp s t).2.1)
    (fun s t ↦ (hDvp s t).2.2) (fun z ↦ hJ2 hJv2 z.2) hJv2
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K
    hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L

/-- **Gluing a Floer cylinder to the positive end of domain-dependent data.** Let `2 < p < ∞` and
`1 ≤ ℓ`. Let `x` be a one-periodic orbit of `X_{H_t}`. Let `u` be a solution of the Floer equation
of data `D = (J_u, K_s^u, K_t^u)` that are the cylindrical data `(J_t, 0, H_t)` for large `s`, such
as a continuation cylinder or the capped pair of pants read on the cylinder, and `v` a Floer
cylinder of the datum `K = H_t dt`. Suppose that `u` and `v` are `C^ℓ` and of period one in `t`,
converge to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, have bounded
`t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses. Suppose that `D` is
of period one in `t`, `J_u` is a jointly `C^ℓ` family of almost complex structures and `K_s^u`,
`K_t^u` are jointly `C^(ℓ+1)`, and that `J_u` is bounded, with derivatives `J'_u` of `J_u` and
`G'_u` of the zeroth-order term `G_u = -X_{K_s^u} - J_u X_{K_t^u}` in the target point that are
bounded and Lipschitz. Then there is `C'` such that for every large `R` there is a `C^ℓ` cylinder of
period one in `t` solving the Floer equation of the translated data `D(s + R, t)` everywhere,
within `C' e^{-κ R}` of the pre-glued map `w_R` at every point. The cylindrical data `(J_t, 0, H_t)`
inherit their smoothness, periodicity and bounds from `D`, which they are for large `s`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v)
    (hup : ∀ s t, u (s, t + 1) = u (s, t)) (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hJus : ContDiff ℝ ℓ (uncurry Ju))
    (hKsu : ContDiff ℝ (ℓ + 1) (uncurry Ksu)) (hKtu : ContDiff ℝ (ℓ + 1) (uncurry Ktu))
    (hDup : ∀ s t, Ju (s, t + 1) = Ju (s, t) ∧ Ksu (s, t + 1) = Ksu (s, t) ∧
      Ktu (s, t + 1) = Ktu (s, t))
    (hJu2 : ∀ z y, Ju z y * Ju z y = -1)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'u : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'u : ℝ × ℝ → V → V →L[ℝ] V}
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJu' : ∀ z y, HasFDerivAt (Ju z) (J'u z y) y)
    (hJ'uK : ∀ z y, ‖J'u z y‖ ≤ K) (hJ'uL : ∀ z, LipschitzWith M (J'u z))
    (hGu' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Ju Ksu Ktu z) (G'u z y) y)
    (hG'uK : ∀ z y, ‖G'u z y‖ ≤ L) (hG'uL : ∀ z, LipschitzWith N (G'u z)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
        (fun z ↦ Ktu (z + (R, 0))) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  -- The cylindrical data `(J_t, 0, H_t)` are the data `D` at a large `s`, so the hypotheses on
  -- the data of `v` follow from those on `D`.
  obtain ⟨hJ, hH, hJp, hHp, hJ2⟩ := cylindrical_data_of_eventually_eq hdu
  obtain ⟨hJC, hJK, hJuK, hJL, hJuL, hGK, hGuK, hGL, hGuL⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdu hJuC hJu' hJ'uK hJ'uL hGu' hG'uK hG'uL
  -- Along `w_R` the translated data `D(s + R, t)` are the cylindrical data on `s ≥ 0`.
  exact ω.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq hp hpt hℓ
    (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    (Jg := fun R z ↦ Ju (z + (R, 0))) (Ksg := fun R z ↦ Ksu (z + (R, 0)))
    (Ktg := fun R z ↦ Ktu (z + (R, 0))) hx hxp hu hv hup hvp hκ hux hdux hvx hdvx
    hJus hKsu hKtu (hJ hJus).uncurry_comp_snd contDiff_const (hH hKtu).uncurry_comp_snd
    (fun s t ↦ (hDup s t).1) (fun s t ↦ (hDup s t).2.1) (fun s t ↦ (hDup s t).2.2)
    (fun _ t ↦ hJp (fun s t ↦ (hDup s t).1) t) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHp (fun s t ↦ (hDup s t).2.2) t) hJu2 (fun z ↦ hJ2 hJu2 z.2) hdu
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_forall_nonneg_comp_add_eq hdu) huF hvF hQu hQv huB hvB
    hJuC hJC hJuK hJK hJuL hJL hGuK hGK hGuL hGL

/-! ### Transversality and local uniqueness of the glued cylinders -/

/-- **The glued cylinders of domain-dependent data are transversal.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`,
there are constants `C'` and `r > 0` such that for every large gluing parameter `R` the following
hold, for the Floer section `S_R` of the data `(J_R, K_s^R, K_t^R)` around the pre-glued map `w_R`
(`TauCeti.SymplecticForm.floerSection`):

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`, so it is onto;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation of the data `(J_R, K_s^R, K_t^R)`.

So the glued solution `w_R + ξ` is a transversal zero, and so is every zero within `r` of `w_R`;
the radius `r` and the bound on the right inverses do not depend on `R`. This is the persistence
of right inverses of the derivative of the Floer section near the reference map,
`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`, applied to the
uniformly bounded right inverses of `D_{w_R}`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (Jg R) (Ksg R) (Ktg R)
              (preglue x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksg R z) (preglue x u v R z + continuousValue p ξ z) +
            Jg R z (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktg R z) (preglue x u v R z + continuousValue p ξ z)) =
            0 := by
  -- Uniformly in `R`: the glued zeros of norm `O(e^{-κ R})`, right inverses of `D_{w_R}` of norm
  -- at most `8 (‖Q_u‖ + ‖Q_v‖)`, and a bound `B'` on `∂t w_R`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq hp
    hpt hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx hJu hKsu hKtu hJv hKsv hKtv hdu hdv hgu hgv huF
    hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  obtain ⟨_, B', hB', hw, hev⟩ :=
    exists_eventually_rightInverse_and_memLp_floerOperator_preglue_of_eventually_eq ω hJp hHp hx
      hxp hu hv hκ hux hdux hvx hdvx hJu hKtu hdu hdv hgu hgv huF hvF hQu hQv huB hvB
  set S := ‖Qu‖ + ‖Qv‖
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  set r := 1 / (16 * S * Λ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hev, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨ξ, hξn, hξ⟩ ⟨⟨Q, hQR, hQn⟩, _, _, h₁, h₂⟩ hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ 8 (‖Q_u‖ + ‖Q_v‖)` and the coefficient bounds.
  have hsmall : 2 * ‖Q‖ * Λ * ‖y‖ ≤ 1 := by
    calc 2 * ‖Q‖ * Λ * ‖y‖ ≤ 2 * (8 * S) * Λ * r := by gcongr
      _ = 16 * S * Λ / (16 * S * Λ + 1) := by rw [hr]; ring
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the Floer section at `y`.
  obtain ⟨hJc, hGc, hJ'c, hG'c⟩ := glued_continuous ω hJu hKsu hKtu hJv hKsv hKtv h₁ h₂
  obtain ⟨hJC, hJd, hJ'K, hJ'L, hGd, hG'K, hG'L, hKs, hKt⟩ := glued_pointwise ω hJu hKsu hKtu hJv
    hKsv hKtv h₁ h₂ hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_fderiv_floerSection_of_mul_norm_le (ω := ω)
    (J' := fun z ↦ fderiv ℝ (Jg R z))
    (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z)) hp hpt hJc hGc hJ'c
    hG'c (hw R).1 (hw R).2 hJC hJd hJ'K hJ'L hGd hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _)
    hQR hsmall
  exact ⟨Q', hQ', by linarith⟩

/-- **Near the pre-glued map, the cylinders of domain-dependent data form a graph over the
kernel.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`,
there is `r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` of
the data `(J_R, K_s^R, K_t^R)` along the pre-glued map `w_R` has a right inverse `Q` of norm at most
`8 (‖Q_u‖ + ‖Q_v‖)` for which the weak solutions `w_R + ξ` of the Floer equation of these data with
`‖ξ‖ ≤ r` are parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. This is the local form of the surjectivity of the gluing map,
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add` and
`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq` applied to `w_R`. -/
theorem
  exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      (∀ ξ η : W1p V p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksg R z) (preglue x u v R z + continuousValue p ξ z) +
            Jg R z (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktg R z) (preglue x u v R z + continuousValue p ξ z)) =
            0) →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksg R z) (preglue x u v R z + continuousValue p η z) +
            Jg R z (preglue x u v R z + continuousValue p η z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktg R z) (preglue x u v R z + continuousValue p η z)) =
            0) →
        ‖ξ - η‖ ≤
          2 * ‖(ξ - Q (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) ξ)) -
            (η - Q (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) η))‖) ∧
      ∀ k : W1p V p, ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) k = 0 →
        ‖k‖ ≤ r / 2 →
        ∃ ξ : W1p V p, ‖ξ‖ ≤ r ∧
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksg R z) (preglue x u v R z + continuousValue p ξ z) +
            Jg R z (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktg R z) (preglue x u v R z + continuousValue p ξ z)) =
            0) ∧
          ξ - Q (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) ξ) = k := by
  -- Uniformly in `R`: right inverses of `D_{w_R}` of norm at most `Q₀ = 8 (‖Q_u‖ + ‖Q_v‖)`, a
  -- defect `O(e^{-κ R})` in `Lᵖ`, and a bound `B'` on `∂t w_R`.
  obtain ⟨Cd, B', hB', hw, hev⟩ :=
    exists_eventually_rightInverse_and_memLp_floerOperator_preglue_of_eventually_eq ω hJp hHp hx
      hxp hu hv hκ hux hdux hvx hdvx hJu hKtu hdu hdv hgu hgv huF hvF hQu hQv huB hvB
  set Q₀ := 8 * (‖Qu‖ + ‖Qv‖)
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`.
  set r := 1 / (2 * Q₀ * Λ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hQ₀ : 2 * Q₀ * Λ * r ≤ 1 := by
    rw [hr, mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop (8 * Q₀ * Cd) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hev, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨⟨Q, hQR, hQn⟩, hF, hc, h₁, h₂⟩ hRr
  obtain ⟨hJc, hGc, hJ'c, hG'c⟩ := glued_continuous ω hJu hKsu hKtu hJv hKsv hKtv h₁ h₂
  obtain ⟨hJC, hJd, hJ'K, hJ'L, hGd, hG'K, hG'L, hKs, hKt⟩ := glued_pointwise ω hJu hKsu hKtu hJv
    hKsv hKtv h₁ h₂ hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  have hQΛ : 2 * ‖Q‖ * Λ * r ≤ 1 := le_trans (by gcongr) hQ₀
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add (ω := ω)
      (J' := fun z ↦ fderiv ℝ (Jg R z))
      (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z)) hp hpt hJc hGc hJ'c
      hG'c (hw R).1 (hw R).2 hJC hJd hJ'K hJ'L hGd hG'K hG'L (fun z ↦ hKs z _)
      (fun z ↦ hKt z _) Q hξ hη ((ae_floer_add_iff ξ).2 hξF)
      ((ae_floer_add_iff η).2 hηF)
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hcr : 8 * ‖Q‖ * (eLpNorm (ω.floerOperator (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) p
        stripMeasure).toReal ≤ r :=
      calc _ ≤ 8 * Q₀ * (Cd * Real.exp (-(κ * R))) := by gcongr
        _ = 8 * Q₀ * Cd * Real.exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ := exists_norm_sub_le_ae_floer_add_and_sub_apply_eq (ω := ω)
      (J' := fun z ↦ fderiv ℝ (Jg R z))
      (G' := fun z ↦ fderiv ℝ (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z)) hp hpt hJc hGc hJ'c
      hG'c (hw R).1 (hw R).2 hJC hJd hJ'K hJ'L hGd hG'K hG'L (fun z ↦ hKs z _)
      (fun z ↦ hKt z _) hQR hF hk hkr (κ := r / 2) (ρ := r / 2) (by linarith)
      (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, (ae_floer_add_iff ξ).1 hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

/-- **Classical cylinders of domain-dependent data near the pre-glued map are determined by their
kernel components.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq`,
with `u` and `v` of period one in `t`, there is `r > 0` such that for every large gluing parameter
`R` the linearized operator `D_{w_R}` of the data `(J_R, K_s^R, K_t^R)` along the pre-glued map
`w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let
`u₁` and `u₂` be differentiable cylinders of period one in `t` solving the Floer equation of the
data `(J_R, K_s^R, K_t^R)` on the strip, and let `ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of
`u₁ - w_R` and `u₂ - w_R` almost everywhere, with `‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components
`ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then `u₁ = u₂`. The radius `r` does not depend on
`R`. -/
theorem
  exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (Jg R) (Ksg R) (Ktg R) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (Jg R) (Ksg R) (Ktg R) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) ξ₂) →
        u₁ = u₂ := by
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq
    hp hpt hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx hJu hKsu hKtu hJv hKsv hKtv hdu hdv hgu hgv
    huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with R ⟨Q, hQR, hQn, hinj, _⟩
  refine ⟨Q, hQR, hQn, fun u₁ u₂ ξ₁ ξ₂ hu₁ hu₂ hp₁ hp₂ hF₁ hF₂ hξ₁ hξ₂ hr₁ hr₂ hk ↦ ?_⟩
  -- The pre-glued map is differentiable and of period one in `t`, as `x`, `u` and `v` are.
  have hw : Differentiable ℝ (preglue x u v R) :=
    differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)
  have hwp (s t : ℝ) : preglue x u v R (s, t + 1) = preglue x u v R (s, t) :=
    periodic_preglue hxp (fun s t ↦ hup s t) (fun s t ↦ hvp s t) s t
  -- Both are weak solutions `w_R + ξ_i`; the injectivity estimate bounds `‖ξ₁ - ξ₂‖` by `0`.
  have h : ξ₁ = ξ₂ := by
    have hle := hinj ξ₁ ξ₂ hr₁ hr₂
      (ae_floer_add_of_floerOperator_eq_zero ω hp hpt hw hu₁ hwp hp₁ hF₁ hξ₁)
      (ae_floer_add_of_floerOperator_eq_zero ω hp hpt hw hu₂ hwp hp₂ hF₂ hξ₂)
    simp only [hk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  -- Equal elements of `W^{1,p}` have equal continuous representatives `u_i - w_R`.
  have hcv {u' : ℝ × ℝ → V} {ξ : CylinderSobolev.W1p V p} (hu' : Differentiable ℝ u')
      (hp' : ∀ s t, u' (s, t + 1) = u' (s, t))
      (hξ : (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u' - preglue x u v R)) :
      ⇑(continuousValue p ξ) = u' - preglue x u v R :=
    coe_continuousValue_eq_of_ae_eq_jet hp hpt (hu'.continuous.sub hw.continuous)
      (fun s t ↦ by simp only [Pi.sub_apply, hp', hwp]) ξ hξ
  exact sub_left_injective ((hcv hu₁ hp₁ hξ₁).symm.trans (h ▸ hcv hu₂ hp₂ hξ₂))

/-! ### The negative end of domain-dependent data -/

/-- **The cylinders glued to the negative end of domain-dependent data are transversal.** Let
`2 < p < ∞`. Let `J` be a family of endomorphisms and `H` a Hamiltonian, both of period one in `t`,
and `x` an orbit of `X_{H_t}` of period one. Let `u` be a Floer cylinder of the datum
`K = H_t dt` and `v` a solution of the Floer equation of data `D = (J_v, K_s^v, K_t^v)` that are
the cylindrical data `(J_t, 0, H_t)` for large `-s`, with `J_v` jointly `C¹` and `K_s^v`, `K_t^v`
jointly `C²`. Suppose that `u` and `v` are `C¹`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`,
`u` as `s → +∞` and `v` as `s → -∞`, have bounded `t`-derivatives, and that their linearized
operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`,
`Q_v`. Suppose that `J_v` is bounded, with derivatives `J'_v` of `J_v` and `G'_v` of the
zeroth-order term `G_v = -X_{K_s^v} - J_v X_{K_t^v}` in the target point that are bounded and
Lipschitz. Then there are `C'` and `r > 0` such that for every large `R`, for the Floer section
`S_R` of the translated data `D(s - R, t)` around the pre-glued map `w_R`
(`TauCeti.SymplecticForm.floerSection`):

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation of the translated data. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K)
    (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z)) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ Jv (z - (R, 0)))
              (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)) y).comp Q =
            ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksv (z - (R, 0)))
                (preglue x u v R z + continuousValue p ξ z) +
            Jv (z - (R, 0)) (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktv (z - (R, 0)))
                  (preglue x u v R z + continuousValue p ξ z)) =
            0 := by
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdv
  obtain ⟨hJuC, hJu'K, hJv'K, hJu'L, hJv'L, hGu'K, hGv'K, hGu'L, hGv'L⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdv hJvC hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL
  -- Along `w_R` the translated data `D(s - R, t)` are the cylindrical data on `s < 0`.
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq
    hp hpt (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (Jg := fun R z ↦ Jv (z - (R, 0))) (Ksg := fun R z ↦ Ksv (z - (R, 0)))
    (Ktg := fun R z ↦ Ktv (z - (R, 0))) hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx
    (hJ hJv).uncurry_comp_snd contDiff_const (hH hKtv).uncurry_comp_snd hJv hKsv hKtv
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K
    hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L

/-- **Classical cylinders glued to the negative end of domain-dependent data are determined by
their kernel components.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub`, with
`u` and `v` of period one in `t`, there is `r > 0` such that for every large gluing parameter `R`
the linearized operator `D_{w_R}` of the translated data `D(s - R, t)` along the pre-glued map
`w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let
`u₁` and `u₂` be differentiable cylinders of period one in `t` solving the Floer equation of the
translated data on the strip, and let `ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of `u₁ - w_R`
and `u₂ - w_R` almost everywhere, with `‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components
`ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then `u₁ = u₂`. -/
theorem exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K)
    (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
            (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
            (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R) ξ₂) →
        u₁ = u₂ := by
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdv
  obtain ⟨hJuC, hJu'K, hJv'K, hJu'L, hJv'L, hGu'K, hGv'K, hGu'L, hGv'L⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdv hJvC hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL
  -- Along `w_R` the translated data `D(s - R, t)` are the cylindrical data on `s < 0`.
  exact
    ω.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq
    hp hpt (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (Jg := fun R z ↦ Jv (z - (R, 0))) (Ksg := fun R z ↦ Ksv (z - (R, 0)))
    (Ktg := fun R z ↦ Ktv (z - (R, 0))) hJp hHp hx hxp hu hv hup hvp hκ hux hdux hvx hdvx
    (hJ hJv).uncurry_comp_snd contDiff_const (hH hKtv).uncurry_comp_snd hJv hKsv hKtv
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K
    hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L

end TauCeti.SymplecticForm
