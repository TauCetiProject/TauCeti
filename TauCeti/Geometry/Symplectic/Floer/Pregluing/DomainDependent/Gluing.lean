/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity

/-!
# Gluing cylinders with domain-dependent Floer data

Let `(V, ω)` be a finite-dimensional symplectic vector space, `J_t` a family of endomorphisms and
`H_t` a Hamiltonian, both of period one in `t`, and let `x` be a one-periodic orbit of `X_{H_t}`.
Let `u` and `v` be maps of the cylinder converging to `x` at `+∞` and at `-∞` respectively, with
Floer data `(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)` depending on the domain point, which are
the cylindrical data `(J_t, 0, H_t)` for large `s` along `u` and for large `-s` along `v`. Such are
continuation cylinders, and the pair of pants capped at one input by a PSS plane and read on the
cylinder (`TauCeti.Floer.cappedCylinderComponent`). Along the pre-glued map
`w_R = TauCeti.Floer.preglue x u v R`, which is `u(s + R, t)` for `s ≤ -1` and `v(s - R, t)` for
`s ≥ 1`, take data `(J_R, K_s^R, K_t^R)` which are those of `u` translated by `R` on `s < 0` and
those of `v` translated by `-R` on `s ≥ 0`. The linear theory of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic` gives right inverses of the
linearized operators `D_{w_R}` bounded independently of `R`. This file supplies the two other
inputs of the gluing theorem and assembles it.

* **The pre-gluing error.** If `u` and `v` solve the Floer equations of their data, then for every
  large `R` the Floer operator of `w_R` for the data `(J_R, K_s^R, K_t^R)` vanishes off the neck
  `[-1, 1] × [0, 1]`, where `w_R` is a translate of `u` or of `v` with the translated data, and on
  the neck it is the Floer operator of `w_R` for the cylindrical datum `K = H_t dt`, since there
  the data are cylindrical
  (`TauCeti.SymplecticForm.eventually_forall_floerOperator_preglue_eq_indicator_of_eventually_eq`).
  So the error estimate of the cylindrical datum on the neck
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le`) bounds it: when `u`
  and `v` converge to `x` exponentially in `C¹`, at the rate `κ`, the error is `O(e^{-κ R})` in
  `Lᵖ` of the strip, uniformly in `1 ≤ p ≤ ∞` (`TauCeti.SymplecticForm.`
  `exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq`).
* **Gluing.** For an exponent `2 < p < ∞`, if `D_u` and `D_v` have bounded right inverses on
  `W^{1,p}`, and the data along `w_R` satisfy the bounds of the Newton iteration
  `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add` with constants independent of `R`,
  then for every large `R` some `ξ ∈ W^{1,p}` of norm `O(e^{-κ R})` makes `w_R + ξ` a weak solution
  of the Floer equation of the data `(J_R, K_s^R, K_t^R)`
  (`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`).
  When moreover `u`, `v` and the data are `C^ℓ` and of period one in `t`, and `J_R` is almost
  complex, elliptic regularity makes `w_R + ξ` a `C^ℓ` Floer cylinder for these data, within
  `O(e^{-κ R})` of `w_R` at every point (`TauCeti.SymplecticForm.`
  `exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq`).
  The continuity hypotheses of the Newton iteration then follow from the smoothness of the data.
* **A Floer cylinder glued to the negative end of domain-dependent data.** When `u` is a Floer
  cylinder of the datum `H_t dt` and `v` carries data `D` that are cylindrical for large `-s`, the
  data along `w_R` can be taken to be the translate `D(s - R, t)`. Then the hypotheses on the data
  along `w_R` are those on `D`, and the glued Floer cylinders exist under hypotheses on `u`, `v`
  and `D` alone
  (`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub`). This
  is the gluing of a Floer cylinder to the output end of a continuation cylinder, or of the capped
  pair of pants read on the cylinder.

The theorems for the cylindrical datum `K = H_t dt` are the case of constant data: the error
estimate `TauCeti.SymplecticForm.`
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero` in this
file, and `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add` and
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue` in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Gluing`. The uniqueness of
the glued solutions near `w_R`, and the identification of every solution near the broken
configuration with one of them, are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the Newton iteration and the gluing theorem.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ}

/-! ### The pre-gluing error -/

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
          (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) z := by
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 hdu
  obtain ⟨Sv, hSv⟩ := eventually_atBot.1 hdv
  filter_upwards [hgu, hgv, eventually_ge_atTop (Su + 1), eventually_ge_atTop (1 - Sv)]
    with R hRu hRv hR₁ hR₂ z hz
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  rcases lt_or_ge z.1 (-1) with h₁ | h₁
  · -- Left of the neck, `w_R` is the translate of the solution `u`, with the translated data.
    obtain ⟨hJ, hKs, hKt⟩ := hRu z (by linarith)
    have h := huF (z + (R, 0)) ⟨mem_univ _, by simpa using hz.2⟩
    rw [indicator_of_notMem fun h ↦ by linarith [h.1.1]]
    rw [floerOperator_def] at h ⊢
    rwa [fderiv_preglue_of_lt_neg_one h₁, preglue_of_le_neg_one h₁.le, hJ, hKs, hKt]
  rcases lt_or_ge 1 z.1 with h₂ | h₂
  · -- Right of the neck, `w_R` is the translate of the solution `v`, with the translated data.
    obtain ⟨hJ, hKs, hKt⟩ := hRv z (by linarith)
    have h := hvF (z - (R, 0)) ⟨mem_univ _, by simpa using hz.2⟩
    rw [indicator_of_notMem fun h ↦ by linarith [h.1.2]]
    rw [floerOperator_def] at h ⊢
    rwa [fderiv_preglue_of_one_lt h₂, preglue_of_one_le h₂.le, hJ, hKs, hKt]
  -- On the neck the data are cylindrical, for `u` at `s + R` and for `v` at `s - R`.
  have hzN : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨⟨h₁, h₂⟩, hz.2⟩
  rw [indicator_of_mem hzN]
  have hD : Jg R z = J z.2 ∧ Ksg R z = 0 ∧ Ktg R z = H z.2 := by
    rcases lt_or_ge z.1 0 with h | h
    · obtain ⟨hJ, hKs, hKt⟩ := hRu z h
      rw [hJ, hKs, hKt, hzu]
      exact hSu (z.1 + R) (by linarith) z.2
    · obtain ⟨hJ, hKs, hKt⟩ := hRv z h
      rw [hJ, hKs, hKt, hzv]
      exact hSv (z.1 - R) (by linarith) z.2
  exact ω.floerOperator_congr_data _ hD.1 hD.2.1 hD.2.2

/-- **The pre-gluing error for domain-dependent data is exponentially small in `Lᵖ`.** Let `H` be
a `C²` Hamiltonian, `J_t(y)` a continuous family of endomorphisms and `x` an orbit of `X_{H_t}`.
Let `u` and `v` be continuous maps converging to `x` in `C¹` at the exponential rate `κ > 0`, as
`s → +∞` and as `s → -∞` respectively, which solve on `ℝ × [0, 1]` the Floer equations of data
`(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)` that are the cylindrical data `(J_t, 0, H_t)` for
large `s` along `u` and for large `-s` along `v`. Let the data `(J_R, K_s^R, K_t^R)` along the
pre-glued map `w_R` be those of `u` translated by `R` on `s < 0` and those of `v` translated by
`-R` on `s ≥ 0`, for large `R`. Then for every large gluing parameter `R` the Floer operator of
`w_R` for these data lies in `Lᵖ` of the strip `ℝ × [0, 1]`, with norm at most `C' e^{-κ R}`, for
every `1 ≤ p ≤ ∞` with the same constant. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq
    (ω : SymplecticForm V) {C κ : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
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
  -- The error of the cylindrical datum on the neck is `O(e^{-κ R})` in `Lᵖ`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_eLpNorm_indicator_floerOperator_preglue_le hH hJ hx hκ
    huc hvc hud hux hdux hvd hvx hdvx
  refine ⟨max C' 0, ?_⟩
  filter_upwards [hC', eventually_forall_floerOperator_preglue_eq_indicator_of_eventually_eq
    (x := x) hdu hdv hgu hgv huF hvF] with R hR hEq p hp
  have hle := (eLpNorm_congr_ae (ae_restrict_of_forall_mem
    (MeasurableSet.univ.prod measurableSet_Icc) hEq)).trans_le ((hR p hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C' 0)
        (Real.exp_pos _).le)))
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩

/-- **The pre-gluing error lies in `Lᵖ`.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`, for every large
gluing parameter `R` and every `1 ≤ p ≤ ∞` the Floer operator of the pre-glued map `w_R` lies in
`Lᵖ` of the strip `ℝ × [0, 1]`, with `‖F(w_R)‖_{Lᵖ} ≤ C' e^{-κ R}`. This is the case of constant
data of `TauCeti.SymplecticForm.`
`exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero
    (ω : SymplecticForm V) {C κ : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (huc : Continuous u) (hvc : Continuous v)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ p : ℝ≥0∞, 1 ≤ p →
      MemLp (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) p
          (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) ∧
        (eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)) p (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1))).toReal ≤
        C' * Real.exp (-(κ * R)) :=
  ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2) (Jv := fun p ↦ J p.2)
    (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2) (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0)
    (Ktg := fun _ p ↦ H p.2) hH hJ hx hκ huc hvc hud hu hdu hvd hv hdv
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    huF hvF

/-! ### Gluing -/

section Gluing

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Gluing cylinders with domain-dependent data, weakly.** Let `2 < p < ∞`. Let `J` be a `C¹`
family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an
orbit of `X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹` at the
rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, with bounded `t`-derivatives, which solve
on `ℝ × [0, 1]` the Floer equations of data `(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)` that are
the cylindrical data `(J_t, 0, H_t)` for large `s` along `u` and for large `-s` along `v`, and
whose linearized operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right
inverses. Let the data `(J_R, K_s^R, K_t^R)` along the pre-glued map `w_R` be those of `u`
translated by `R` on `s < 0` and those of `v` translated by `-R` on `s ≥ 0`, and suppose that for
large `R` they satisfy the hypotheses of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add` with constants independent of `R`:
`J_R` and the zeroth-order term `G_R = -X_{K_s^R} - J_R X_{K_t^R}` are jointly continuous, with
jointly continuous derivatives `J'_R` and `G'_R` in the target point that are bounded and
Lipschitz, `J_R` is bounded, and the Hamiltonian vector fields of `K_s^R` and `K_t^R` are
differentiable. Then there is `C'` such that for every large `R` some `ξ ∈ W^{1,p}` of norm at most
`C' e^{-κ R}` makes `w_R + ξ` a weak solution of the Floer equation of the data
`(J_R, K_s^R, K_t^R)`: with the continuous value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`,
almost everywhere on the strip,
`∂s w_R + ξ_s - X_{K_s^R}(w_R + ξ) + J_R(w_R + ξ) (∂t w_R + ξ_t - X_{K_t^R}(w_R + ξ)) = 0`. -/
theorem exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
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
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'g : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'g : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hgc : ∀ᶠ R in atTop, Continuous (uncurry (Jg R)) ∧
      Continuous (uncurry (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R))) ∧
        Continuous (uncurry (J'g R)) ∧ Continuous (uncurry (G'g R)))
    (hgJ : ∀ᶠ R in atTop, ∀ z y, ‖Jg R z y‖ ≤ C₀ ∧ HasFDerivAt (Jg R z) (J'g R z y) y ∧
      ‖J'g R z y‖ ≤ K)
    (hgJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J'g R z))
    (hgG : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z) (G'g R z y) y ∧ ‖G'g R z y‖ ≤ L)
    (hgG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G'g R z))
    (hgK : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ksg R z)) y ∧
      DifferentiableAt ℝ (ω.hamiltonianVectorField (Ktg R z)) y) :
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
  obtain ⟨hux', hdux', hvx', hdvx'⟩ := tendstoUniformly_ends_of_exp hκ hux hdux hvx hdvx
  obtain ⟨Cd, hCd⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_eventually_eq hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _) (hux.mono fun _ h t _ ↦ h t)
      (hdux.mono fun _ h t _ ↦ h t) (.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _)
      (hvx.mono fun _ h t _ ↦ h t) (hdvx.mono fun _ h t _ ↦ h t) hdu hdv hgu hgv huF hvF
  obtain ⟨B', hB'⟩ := ω.exists_forall_norm_fderiv_preglue_apply_le (hH.of_le (by norm_num)) hx hxp
    (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) huB hvB
  have hxd : Differentiable ℝ x := fun t ↦ (hx t).differentiableAt
  set Q₀ := 8 * (‖Qu‖ + ‖Qv‖)
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 0)
  have hΛ : 0 ≤ ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N) := by positivity
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * B' + N)
  -- For large `R` the defect is small against these constants, and the Newton iteration applies.
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop (2 * Q₀ ^ 2 * Λ * Cd) hκ
  refine ⟨2 * Q₀ * Cd, ?_⟩
  filter_upwards [ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
      hJ hH hJp hHp hx hxp hu hv hux' hdux' hvx' hdvx' hdu hdv hgu hgv hQu hQv, hCd,
    hexp.eventually_lt_const one_pos, hgc, hgJ, hgJ'L, hgG, hgG'L, hgK]
    with R ⟨Q, hQR, hQn⟩ hF hRs ⟨hJc, hGc, hJ'c, hG'c⟩ hJR hJ'L hGR hG'L hKR
  obtain ⟨hFm, hFn⟩ := hF p Fact.out
  obtain ⟨ξ, -, hξn, hξ⟩ := exists_mem_range_norm_le_ae_floer_add (ω := ω) (J := Jg R)
    (Ks := Ksg R) (Kt := Ktg R) (J' := J'g R) (G' := G'g R) hp hpt hJc hGc hJ'c hG'c
    (differentiable_preglue hxd (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)).continuous.aestronglyMeasurable (hB' R)
    (fun z y ↦ (hJR z y).1) (fun z y ↦ (hJR z y).2.1) (fun z y ↦ (hJR z y).2.2) hJ'L
    (fun z y ↦ (hGR z y).1) (fun z y ↦ (hGR z y).2) hG'L (fun z ↦ (hKR z _).1)
    (fun z ↦ (hKR z _).2) hQR hFm
    (calc _ ≤ 2 * Q₀ ^ 2 * Λ * (Cd * Real.exp (-(κ * R))) := by gcongr
      _ = 2 * Q₀ ^ 2 * Λ * Cd * Real.exp (-(κ * R)) := by ring
      _ < 1 := hRs)
  refine ⟨ξ, hξn.trans ?_, hξ.mono fun z hz ↦ ?_⟩
  · calc _ ≤ 2 * Q₀ * (Cd * Real.exp (-(κ * R))) := by gcongr
      _ = _ := by ring
  · rw [← hz, floerZerothOrder_def, map_sub]
    abel

/-- The continuity hypotheses of the Newton iteration hold for data `(J, K_s, K_t)` with `J` jointly
`C^ℓ` and `K_s`, `K_t` jointly `C^(ℓ+1)`, `1 ≤ ℓ`, whose derivatives in the target point are `J'`
and, for the zeroth-order term, `G'`; so does the differentiability of their Hamiltonian vector
fields. -/
private theorem newton_hypotheses_of_contDiff (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ContDiff ℝ ℓ fun y : (ℝ × ℝ) × V ↦ J y.1 y.2)
    (hKs : ContDiff ℝ (ℓ + 1) (uncurry Ks)) (hKt : ContDiff ℝ (ℓ + 1) (uncurry Kt))
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y) :
    (Continuous (uncurry J) ∧ Continuous (uncurry (ω.floerZerothOrder J Ks Kt)) ∧
      Continuous (uncurry J') ∧ Continuous (uncurry G')) ∧
    ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y ∧
      DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (ℓ : WithTop ℕ∞) + 1 := add_le_add_left hℓ' 1
  have hJ1 : ContDiff ℝ 1 fun y : (ℝ × ℝ) × V ↦ J y.1 y.2 := hJ.of_le hℓ'
  have hXs := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hKs.of_le h2)
  have hXt := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hKt.of_le h2)
  have hG1 := ω.contDiff_uncurry_floerZerothOrder (n := 1) hJ1 (hKs.of_le h2) (hKt.of_le h2)
  refine ⟨⟨hJ1.continuous, hG1.continuous, ?_, ?_⟩, fun z y ↦ ⟨?_, ?_⟩⟩
  · simpa only [uncurry_def, fun z y ↦ (hJ' z y).fderiv] using continuous_fderiv_slice_right hJ1
  · simpa only [uncurry_def, fun z y ↦ (hG' z y).fderiv] using continuous_fderiv_slice_right hG1
  · exact (hXs.differentiable one_ne_zero).comp ((differentiable_const z).prodMk
      differentiable_id) y
  · exact (hXt.differentiable one_ne_zero).comp ((differentiable_const z).prodMk
      differentiable_id) y

/-- **Gluing cylinders with domain-dependent data.** Let `2 < p < ∞` and `1 ≤ ℓ`. Let `J` be a
`C^ℓ` family of endomorphisms and `H` a `C^(ℓ+1)` Hamiltonian, both of period one in `t`, and let
`x` be an orbit of `X_{H_t}` of period one. Let `u` and `v` be `C^ℓ` maps of period one in `t`,
converging to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, with
bounded `t`-derivatives, which solve the Floer equations of data `(J_u, K_s^u, K_t^u)` and
`(J_v, K_s^v, K_t^v)` that are the cylindrical data `(J_t, 0, H_t)` for large `s` along `u` and for
large `-s` along `v`, and whose linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses. Let the data
`(J_R, K_s^R, K_t^R)` along the pre-glued map `w_R` be those of `u` translated by `R` on `s < 0`
and those of `v` translated by `-R` on `s ≥ 0`, and suppose that for large `R` they are of period
one in `t`, `J_R` is a jointly `C^ℓ` family of almost complex structures and `K_s^R`, `K_t^R` are
jointly `C^(ℓ+1)`, and that they satisfy the bounds of the Newton iteration of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`
with constants independent of `R`. Then there is `C'` such that for every large `R` there is a
`C^ℓ` cylinder of period one in `t` solving the Floer equation of the data `(J_R, K_s^R, K_t^R)`
everywhere, within `C' e^{-κ R}` of `w_R` at every point. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {C κ : ℝ}
    (hJ : ContDiff ℝ ℓ (uncurry J)) (hH : ContDiff ℝ (ℓ + 1) (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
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
    (hgs : ∀ᶠ R in atTop, ContDiff ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ Jg R y.1 y.2) ∧
      ContDiff ℝ (ℓ + 1) (uncurry (Ksg R)) ∧ ContDiff ℝ (ℓ + 1) (uncurry (Ktg R)))
    (hgp : ∀ᶠ R in atTop, ∀ s t, Jg R (s, t + 1) = Jg R (s, t) ∧
      Ksg R (s, t + 1) = Ksg R (s, t) ∧ Ktg R (s, t + 1) = Ktg R (s, t))
    (hgJ2 : ∀ᶠ R in atTop, ∀ z y, Jg R z y * Jg R z y = -1)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'g : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'g : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hgJ : ∀ᶠ R in atTop, ∀ z y, ‖Jg R z y‖ ≤ C₀ ∧ HasFDerivAt (Jg R z) (J'g R z y) y ∧
      ‖J'g R z y‖ ≤ K)
    (hgJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J'g R z))
    (hgG : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (ω.floerZerothOrder (Jg R) (Ksg R) (Ktg R) z) (G'g R z y) y ∧ ‖G'g R z y‖ ≤ L)
    (hgG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G'g R z)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (Jg R) (Ksg R) (Ktg R) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : WithTop ℕ∞) ≤ ℓ + 1 := by
    calc (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 := by norm_num
      _ ≤ _ := add_le_add_left hℓ' 1
  -- The continuity hypotheses of the Newton iteration follow from the smoothness of the data.
  have hN := (hgs.and (hgJ.and hgG)).mono fun R ⟨⟨hJs, hKs, hKt⟩, hJR, hGR⟩ ↦
    newton_hypotheses_of_contDiff ω hℓ hJs hKs hKt (fun z y ↦ (hJR z y).2.1)
      (fun z y ↦ (hGR z y).1)
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq hp
    hpt (hJ.of_le hℓ') (hH.of_le h2) hJp hHp hx hxp (hu.of_le hℓ') (hv.of_le hℓ') hκ hux hdux hvx
    hdvx huB hvB hdu hdv hgu hgv huF hvF hQu hQv (hN.mono fun _ h ↦ h.1) hgJ hgJ'L hgG hgG'L
    (hN.mono fun _ h ↦ h.2)
  refine ⟨‖continuousValue (V := V) p‖ * C', (hC'.and (hgs.and (hgp.and hgJ2))).mono
    fun R ⟨⟨ξ, hξn, hξ⟩, ⟨hJs, hKs, hKt⟩, hper, hJ2⟩ ↦ ?_⟩
  -- The pre-glued map is `C^ℓ` and of period one in `t`, as `x`, `u` and `v` are.
  have hw : ContDiff ℝ ℓ (preglue x u v R) := contDiff_preglue
    ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField hH hx).of_le le_self_add) hu hv
  have hwp (s t : ℝ) : preglue x u v R (s, t + 1) = preglue x u v R (s, t) :=
    periodic_preglue hxp (fun s t ↦ hup s t) (fun s t ↦ hvp s t) s t
  -- Elliptic regularity: the weak solution `w_R + ξ` is a `C^ℓ` solution.
  refine ⟨fun z ↦ preglue x u v R z + continuousValue p ξ z,
    ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ hJs hKs hKt (fun s t ↦ (hper s t).1)
      (fun s t ↦ (hper s t).2.1) (fun s t ↦ (hper s t).2.2) hw hwp ξ
      (.of_forall fun z ↦ hJ2 z _) hξ,
    fun s t ↦ by simp only [hwp, continuousValue_add_one hp hpt],
    ω.floerOperator_add_continuousValue_eq_zero_of_ae_floer hp hpt hℓ hJs hKs hKt
      (fun s t ↦ (hper s t).1) (fun s t ↦ (hper s t).2.1) (fun s t ↦ (hper s t).2.2) hw hwp ξ
      (.of_forall fun z ↦ hJ2 z _) hξ,
    fun z ↦ ?_⟩
  rw [add_sub_cancel_left]
  calc ‖continuousValue p ξ z‖ ≤ ‖continuousValue p ξ‖ := (continuousValue p ξ).norm_coe_le_norm z
    _ ≤ ‖continuousValue (V := V) p‖ * ‖ξ‖ := (continuousValue p).le_opNorm ξ
    _ ≤ ‖continuousValue (V := V) p‖ * (C' * Real.exp (-(κ * R))) := by gcongr
    _ = _ := by ring

/-- **Gluing a Floer cylinder to the negative end of domain-dependent data.** Let `2 < p < ∞` and
`1 ≤ ℓ`. Let `J` be a `C^ℓ` family of endomorphisms and `H` a `C^(ℓ+1)` Hamiltonian, both of
period one in `t`, and let `x` be an orbit of `X_{H_t}` of period one. Let `u` be a Floer
cylinder of the datum `K = H_t dt` and `v` a solution of the Floer equation of data
`D = (J_v, K_s^v, K_t^v)` that are the cylindrical data `(J_t, 0, H_t)` for large `-s`, such as a
continuation cylinder or the capped pair of pants read on the cylinder. Suppose that `u` and `v`
are `C^ℓ` and of period one in `t`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as
`s → +∞` and `v` as `s → -∞`, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses. Suppose that `D` is
of period one in `t`, `J_v` is a jointly `C^ℓ` family of almost complex structures and `K_s^v`,
`K_t^v` are jointly `C^(ℓ+1)`, and that `J_v` is bounded, with derivatives `J'_v` of `J_v` and
`G'_v` of the zeroth-order term `G_v = -X_{K_s^v} - J_v X_{K_t^v}` in the target point that are
bounded and Lipschitz. Then there is `C'` such that for every large `R` there is a `C^ℓ` cylinder of
period one in `t` solving the Floer equation of the translated data `D(s - R, t)` everywhere,
within `C' e^{-κ R}` of the pre-glued map `w_R` at every point. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {C κ : ℝ}
    (hJ : ContDiff ℝ ℓ (uncurry J)) (hH : ContDiff ℝ (ℓ + 1) (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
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
  -- The translated data inherit the hypotheses from `D`; their zeroth-order term is the translate
  -- of that of `D`.
  have hG (R : ℝ) (z : ℝ × ℝ) : ω.floerZerothOrder (fun z ↦ Jv (z - (R, 0)))
      (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) z =
        ω.floerZerothOrder Jv Ksv Ktv (z - (R, 0)) :=
    funext fun y ↦ by simp only [floerZerothOrder_def]
  refine ω.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq hp hpt hℓ
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (J'g := fun R z ↦ J'v (z - (R, 0))) (G'g := fun R z ↦ G'v (z - (R, 0))) hJ hH hJp hHp hx hxp
    hu hv hup hvp hκ hux hdux hvx hdvx huB hvB (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv
    (eventually_forall_lt_zero_comp_sub_eq hdv) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF
    hQu hQv (.of_forall fun R ↦ ?_) (.of_forall fun R s t ↦ ?_)
    (.of_forall fun _ _ y ↦ hJv2 _ y) (.of_forall fun _ _ y ↦ ⟨hJvC _ y, hJv' _ y, hJ'vK _ y⟩)
    (.of_forall fun _ _ ↦ hJ'vL _) (.of_forall fun R z y ↦ ⟨hG R z ▸ hGv' _ y, hG'vK _ y⟩)
    (.of_forall fun _ _ ↦ hG'vL _)
  · -- Translation in the domain is smooth.
    have hsub : ContDiff ℝ ⊤ fun q : (ℝ × ℝ) × V ↦ (q.1 - (R, 0), q.2) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    exact ⟨hJvs.comp (hsub.of_le le_top), hKsv.comp (hsub.of_le le_top),
      hKtv.comp (hsub.of_le le_top)⟩
  · simpa only [Prod.mk_sub_mk, sub_zero] using hDvp (s - R) t

end Gluing

end TauCeti.SymplecticForm
