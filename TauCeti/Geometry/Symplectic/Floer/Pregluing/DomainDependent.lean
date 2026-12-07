/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Analysis.Sobolev.Strip.Glued.Index
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Linear gluing of cylinders with domain-dependent Floer data

Let `(V, ω)` be a symplectic vector space, `J_t` a family of endomorphisms and `H_t` a
Hamiltonian, both of period one in `t`, and let `x` be a one-periodic orbit of `X_{H_t}`. The
linear gluing theorems of `TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization` glue two
Floer cylinders `u` and `v` of the same cylindrical datum `K = H_t dt`, broken at `x`. Many of the
cylinders that break in the one-dimensional moduli spaces of Floer theory carry domain-dependent
data instead: a continuation cylinder from `H₋` to `H₊`, or the pair of pants capped at one input
by a PSS plane, read on the cylinder (`TauCeti.Floer.cappedCylinderComponent`). Such data
`(J', K_s, K_t)` depend on `(s, t)`, and are cylindrical only near the ends of the cylinder. This
file proves the linear gluing theorems when `u` and `v` carry data `(J_u, K_s^u, K_t^u)` and
`(J_v, K_s^v, K_t^v)` which are the cylindrical data `(J_t, 0, H_t)` near the glued ends: for `s`
large along `u` and for `-s` large along `v`.

The pre-glued map `w_R` (`TauCeti.Floer.preglue`) is `u(s + R, t)` for `s ≤ -1` and
`v(s - R, t)` for `s ≥ 1`. Along it the linearized operator is that of data `(J_R, K_s^R, K_t^R)`
equal to the data of `u` translated by `R` on `s < 0` and to the data of `v` translated by `-R` on
`s ≥ 0`, for every large `R`; for instance, for a Floer cylinder `u` of `H_t dt` and a cylinder
`v` with data `D`, the translate `D(s - R, t)` of the data of `v`.

* **The coefficients.** For every large `R` the coefficient field on jets of the linearized
  operator along `w_R` differs from the glued coefficient field `TauCeti.gluedCoeff` of the
  operators along `u` and `v` exactly as it does for the cylindrical datum: where the data are
  cylindrical both differences are those of the cylindrical datum, and elsewhere `w_R` is a
  translate of `u` or of `v` and both differences vanish. So the estimates of the cylindrical case
  carry over: for every `ε > 0` and every large `R` the difference is at most `ε` everywhere
  (`eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`), the coefficients along
  `w_R` are essentially bounded (`eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`), and
  the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the operator along `w_R` is within `ε`
  of that of the glued coefficient field
  (`eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`).
* **Uniformly bounded right inverses.** On the ends the coefficient fields along `u` and `v`
  converge to that of the stationary cylinder over `x`, since there the data are cylindrical. With
  stabilizers as in the cylindrical case, the stabilized operator along `w_R` has right inverses
  of norm at most `8 (‖Q₁‖ + ‖Q₂‖)`
  (`eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq`), and if
  `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v`, then `D_{w_R}` has right inverses
  of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq`) and is onto
  (`eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq`).
* **Additivity of the index.** For a finite exponent `q`, if `D_u` and `D_v` are Fredholm, then
  for every large `R` so is `D_{w_R}`, with `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq`); if `D_u` and
  `D_v` have bounded right inverses and finite-dimensional kernels, then the kernel of `D_{w_R}`
  has dimension `dim ker D_u + dim ker D_v`
  (`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq`).

* **A Floer cylinder glued to domain-dependent data.** When `u` has the cylindrical datum
  `H_t dt` and `v` data `D` that are cylindrical for large `-s`, the data along `w_R` can be taken
  to be the translate `D(s - R, t)`, and the right inverses and the index are those of the pieces
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub`,
  `eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_sub`).

Neither `u` nor `v` needs to solve the Floer equation. These are the linear estimates on which the
gluing of a Floer cylinder to a continuation cylinder, or to the capped pair of pants, rests.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve and its uniformly bounded right inverse.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure memLp_uncurry_gluedCoeff aestronglyMeasurable_uncurry_gluedCoeff
  gluedStabilizer uncurry_gluedCoeff_of_neg uncurry_gluedCoeff_of_nonneg
  exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff
  exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ}

/-! ### The coefficient field along the pre-glued map -/

/-- Where the data `(J', K_s, K_t)` are the cylindrical data `(J_t, 0, H_t)`, the coefficient field
on jets along `w` is that of the cylindrical datum `K = H_t dt`. -/
private theorem floerJetCoeff_eq_of_cylindrical {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} (w : ℝ × ℝ → V) {z : ℝ × ℝ}
    (h : J' z = J z.2 ∧ Ks z = 0 ∧ Kt z = H z.2) :
    ω.floerJetCoeff J' Ks Kt w z =
      ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z :=
  ω.floerJetCoeff_congr_data w h.1 h.2.1 h.2.2

/-- For `s < -1`, where the pre-glued map is the translate of `u`, its coefficient field for data
agreeing at `z` with the data of `u` translated by `R` is that along `u` at `z + (R, 0)`. -/
private theorem floerJetCoeff_preglue_of_lt_neg_one {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ} {z : ℝ × ℝ} (hz : z.1 < -1)
    (h : J' z = Ju (z + (R, 0)) ∧ Ks z = Ksu (z + (R, 0)) ∧ Kt z = Ktu (z + (R, 0))) :
    ω.floerJetCoeff J' Ks Kt (preglue x u v R) z = ω.floerJetCoeff Ju Ksu Ktu u (z + (R, 0)) := by
  -- Near `z` the pre-glued map is the translate of `u`.
  have hw := preglue_eventuallyEq_of_lt_neg_one (x := x) (u := u) (v := v) (R := R) hz
  have hu : ω.floerJetCoeff J' Ks Kt (preglue x u v R) z =
      ω.floerJetCoeff J' Ks Kt (fun p ↦ u (p + (R, 0))) z := by
    rw [floerJetCoeff_def, floerJetCoeff_def, hw.eq_of_nhds,
      ω.floerLinearizationCoeff_congr_of_eventuallyEq J' Ks Kt hw]
  rw [hu, ← ω.floerJetCoeff_comp_add_right]
  exact ω.floerJetCoeff_congr_data _ h.1 h.2.1 h.2.2

/-- For `s > 1`, where the pre-glued map is the translate of `v`, its coefficient field for data
agreeing at `z` with the data of `v` translated by `-R` is that along `v` at `z - (R, 0)`. -/
private theorem floerJetCoeff_preglue_of_one_lt {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ} {z : ℝ × ℝ} (hz : 1 < z.1)
    (h : J' z = Jv (z - (R, 0)) ∧ Ks z = Ksv (z - (R, 0)) ∧ Kt z = Ktv (z - (R, 0))) :
    ω.floerJetCoeff J' Ks Kt (preglue x u v R) z = ω.floerJetCoeff Jv Ksv Ktv v (z - (R, 0)) := by
  have hR : ∀ p : ℝ × ℝ, p - (R, 0) = p + (-R, 0) := fun p ↦ by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  -- Near `z` the pre-glued map is the translate of `v`.
  have hw := preglue_eventuallyEq_of_one_lt (x := x) (u := u) (v := v) (R := R) hz
  have hv : ω.floerJetCoeff J' Ks Kt (preglue x u v R) z =
      ω.floerJetCoeff J' Ks Kt (fun p ↦ v (p - (R, 0))) z := by
    rw [floerJetCoeff_def, floerJetCoeff_def, hw.eq_of_nhds,
      ω.floerLinearizationCoeff_congr_of_eventuallyEq J' Ks Kt hw]
  rw [hv, hR, ← ω.floerJetCoeff_comp_add_right]
  simp only [← hR]
  exact ω.floerJetCoeff_congr_data _ h.1 h.2.1 h.2.2

/-- **The coefficients along the pre-glued map differ from the glued ones as in the cylindrical
case.** Suppose that the data of `u` are the cylindrical data `(J_t, 0, H_t)` for large `s`, those
of `v` for large `-s`, and that for every large `R` the data `(J_R, K_s^R, K_t^R)` are those of `u`
translated by `R` on `s < 0` and those of `v` translated by `-R` on `s ≥ 0`. Then for every large
`R`, at every point, the coefficient field along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)` minus the glued coefficient field of the operators along `u` and `v` is the
same difference for the cylindrical datum `K = H_t dt`. -/
private theorem eventually_floerJetCoeff_preglue_sub_eq
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0))) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) z -
          uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
            (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R) z =
        ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z -
          uncurry (gluedCoeff
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R) z := by
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 hdu
  obtain ⟨Sv, hSv⟩ := eventually_atBot.1 hdv
  filter_upwards [hgu, hgv, eventually_ge_atTop (Su + 1), eventually_ge_atTop (1 - Sv)]
    with R hRu hRv hR₁ hR₂ z
  rcases lt_or_ge z.1 0 with hs | hs
  · rw [uncurry_gluedCoeff_of_neg _ _ _ hs, uncurry_gluedCoeff_of_neg _ _ _ hs]
    by_cases hsu : Su ≤ z.1 + R
    · -- Near the neck the data of `u` at `z + (R, 0)`, and so those at `z`, are cylindrical.
      have hc := hSu _ hsu z.2
      have hz : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
      obtain ⟨h₁, h₂, h₃⟩ := hRu z hs
      rw [hz] at h₁ h₂ h₃ ⊢
      rw [floerJetCoeff_eq_of_cylindrical _ ⟨h₁.trans hc.1, h₂.trans hc.2.1, h₃.trans hc.2.2⟩,
        floerJetCoeff_eq_of_cylindrical (z := (z.1 + R, z.2)) u hc]
    · -- Far from the neck `w_R` is the translate of `u`, and both differences vanish.
      have hz : z.1 < -1 := by linarith
      rw [floerJetCoeff_preglue_of_lt_neg_one hz (hRu z hs),
        floerJetCoeff_preglue_of_lt_neg_one (J' := fun p ↦ J p.2) (Ks := fun _ _ ↦ 0)
          (Kt := fun p ↦ H p.2) (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0)
          (Ktu := fun p ↦ H p.2) hz ⟨by simp, rfl, by simp⟩, sub_self, sub_self]
  · rw [uncurry_gluedCoeff_of_nonneg _ _ _ hs, uncurry_gluedCoeff_of_nonneg _ _ _ hs]
    by_cases hsv : z.1 - R ≤ Sv
    · -- Near the neck the data of `v` at `z - (R, 0)`, and so those at `z`, are cylindrical.
      have hc := hSv _ hsv z.2
      have hz : z + (-R, 0) = (z.1 - R, z.2) := by ext <;> simp [sub_eq_add_neg]
      have hz' : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
      obtain ⟨h₁, h₂, h₃⟩ := hRv z hs
      rw [hz'] at h₁ h₂ h₃
      rw [hz, floerJetCoeff_eq_of_cylindrical _ ⟨h₁.trans hc.1, h₂.trans hc.2.1, h₃.trans hc.2.2⟩,
        floerJetCoeff_eq_of_cylindrical (z := (z.1 - R, z.2)) v hc]
    · -- Far from the neck `w_R` is the translate of `v`, and both differences vanish.
      have hz : 1 < z.1 := by linarith
      have hz' : z + (-R, 0) = z - (R, 0) := by ext <;> simp [sub_eq_add_neg]
      rw [hz', floerJetCoeff_preglue_of_one_lt hz (hRv z hs),
        floerJetCoeff_preglue_of_one_lt (J' := fun p ↦ J p.2) (Ks := fun _ _ ↦ 0)
          (Kt := fun p ↦ H p.2) (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0)
          (Ktv := fun p ↦ H p.2) hz ⟨by simp, rfl, by simp⟩, sub_self, sub_self]

/-- **The coefficients along the pre-glued map are close to the glued ones.** Let `J` be a `C¹`
family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an
orbit of `X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly
in `t`, as `s → +∞` and as `s → -∞` respectively. Let the data `(J_u, K_s^u, K_t^u)` of `u` be the
cylindrical data `(J_t, 0, H_t)` for large `s`, those `(J_v, K_s^v, K_t^v)` of `v` for large `-s`,
and for every large `R` let the data `(J_R, K_s^R, K_t^R)` be those of `u` translated by `R` on
`s < 0` and those of `v` translated by `-R` on `s ≥ 0`. Then for every `ε > 0` and every large `R`,
at every point of the cylinder, the coefficient field on jets of the linearized operator along the
pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)` is within `ε` of the glued coefficient field
`TauCeti.gluedCoeff` of the linearized operators along `u` and `v` for their data. -/
theorem eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      ‖ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) z -
        uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
          (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R) z‖ ≤ ε := by
  filter_upwards [eventually_floerJetCoeff_preglue_sub_eq (ω := ω) (x := x) hdu hdv hgu hgv,
    ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
      (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
      (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx hε] with R hid hR z
  rw [hid z]
  exact hR z

/-- **The coefficients along the pre-glued map are bounded.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`, if
the coefficients of the linearized operators along `u` and `v` for their data are essentially
bounded, then for every large `R` so are those along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)`. -/
theorem eventually_memLp_floerJetCoeff_preglue_of_eventually_eq (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure) :
    ∀ᶠ R in atTop, MemLp (ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) ∞
      stripMeasure := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx
  filter_upwards [eventually_floerJetCoeff_preglue_sub_eq (ω := ω) (x := x) hdu hdv hgu hgv,
    ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
      (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
      (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx one_pos]
    with R hid hR
  -- The coefficient field is the glued one plus the difference of the cylindrical datum, which is
  -- continuous minus a glued field of continuous fields, and bounded by `1`.
  have hsplit : ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) =
      uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
          (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R) +
        (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) -
          uncurry (gluedCoeff
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R)) :=
    funext fun z ↦ by rw [Pi.add_apply, Pi.sub_apply, ← hid z, add_sub_cancel]
  rw [hsplit]
  refine (memLp_uncurry_gluedCoeff hMu hMv R).1.add (memLp_top_of_bound ?_ 1
    (Eventually.of_forall hR))
  exact (continuous_floerJetCoeff_snd ω hJ hH
    (contDiff_preglue hx₁ hu hv)).aestronglyMeasurable.sub
    (aestronglyMeasurable_uncurry_gluedCoeff
      (continuous_floerJetCoeff_snd ω hJ hH hu).aestronglyMeasurable
      (continuous_floerJetCoeff_snd ω hJ hH hv).aestronglyMeasurable R)

/-- The coefficient field along `u` for data that are the cylindrical data `(J_t, 0, H_t)` for
large `s` converges, as `s → +∞` and uniformly in `t ∈ [0, 1]`, to that along the stationary
cylinder over `x`, and likewise along `v` as `s → -∞`. -/
private theorem tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq
    {Ju : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    {l : Filter ℝ} (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l)
    (hdu : ∀ᶠ s in l, ∀ t, Ju (s, t) = J t ∧ Ks (s, t) = 0 ∧ Kt (s, t) = H t) :
    TendstoUniformlyOn (curry (ω.floerJetCoeff Ju Ks Kt u))
      (fun t ↦ ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun p ↦ x p.2)
        (0, t)) l (Icc 0 1) :=
  (ω.tendstoUniformlyOn_curry_floerJetCoeff hJ hH hJp hHp hx hxp hux hdux).congr
    (hdu.mono fun s hs t _ ↦ (floerJetCoeff_eq_of_cylindrical (z := (s, t)) u (hs t)).symm)

section Exponent

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The linearized operator along the pre-glued map is close to the glued operator.** Under the
hypotheses of `TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`,
for every `ε > 0` and every large `R`, the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the
linearized operator along the pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)`, for any
exponent `1 ≤ q`, is within `ε` in operator norm of the realization of the first-order operator of
the glued coefficient field of the linearized operators along `u` and `v` for their data. -/
theorem eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      ‖ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R) -
        (jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v))
          R))).comp (W1p V q).subtypeL‖ ≤ ε := by
  filter_upwards [ω.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv,
    ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hε]
    with R hM hR
  have hG := (memLp_uncurry_gluedCoeff hMu hMv R).1
  -- The operators differ by at most the essential supremum of the difference of the coefficients.
  have hsup : (eLpNorm (ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) -
      uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
        (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R)) ∞ stripMeasure).toReal ≤ ε := by
    rw [eLpNorm_exponent_top (hM.sub hG).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hR))
  rw [floerSobolevOperator_def, ← ContinuousLinearMap.sub_comp]
  refine (opNorm_comp_le _ _).trans ?_
  calc _ ≤ ε * 1 := mul_le_mul ((norm_jetOperator_sub_le hM hG).trans hsup)
          (Submodule.norm_subtypeL_le _) (by positivity) hε.le
    _ = ε := mul_one ε

/-- **Uniformly bounded right inverses of the stabilized operator along the pre-glued map.** Under
the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`, stabilize the
realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for their data, from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for an exponent `1 ≤ q`, by maps `ιᵢ : Sᵢ → L^q` whose
sections vanish for `s > T` and for `s < -T` respectively, so that `(ξ, σ) ↦ D_u ξ + ι₁ σ` and
`(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded linear right inverses `Q₁` and `Q₂`. Then for every large
gluing parameter `R`, the stabilized operator `(ξ, σ₁, σ₂) ↦ D_{w_R} ξ + j_R (σ₁, σ₂)` along the
pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)`, with the stabilizers translated to the two
ends of the neck (`j_R = TauCeti.StripSobolev.gluedStabilizer ι₁ ι₂ R`), has a bounded linear right
inverse of norm at most `8 (‖Q₁‖ + ‖Q₂‖)`, independent of `R`. -/
theorem eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
    [NormedSpace ℝ S₂] {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}
    {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂),
      ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).coprod
          (gluedStabilizer ι₁ ι₂ R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Q₁‖ + ‖Q₂‖) := by
  -- The stabilized operators of the glued coefficient fields have right inverses bounded by `4 K`.
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hMu hMv
    (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hux hdux hdu)
    (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hvx hdvx hdv)
    hι₁ hι₂ (by rw [← floerSobolevOperator_def ω q]; exact hQ₁)
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₂)
  obtain ⟨K, hK⟩ : ∃ K, K = ‖Q₁‖ + ‖Q₂‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop R₀,
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv
      (by positivity : 0 < 1 / (8 * (K + 1)))] with R hR hS
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R hR
  rw [← hK] at hQn
  -- The stabilized operators differ by `D_{w_R}` minus the glued operator on the first factor,
  -- and a Neumann series corrects `Q`.
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_of_norm_sub_mul_le_half hQ _ (by
    calc _ ≤ 1 / (8 * (K + 1)) * (4 * K) :=
          mul_le_mul ((opNorm_coprod_sub_coprod_le _ _ _).trans hS) hQn (opNorm_nonneg _)
            (by positivity)
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith)
  exact ⟨Q', hQ', hK ▸ hQ'n.trans (by linarith)⟩

/-- **Uniformly bounded right inverses along the pre-glued map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`,
suppose that the realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for
their data, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for an exponent `1 ≤ q`, have bounded
linear right inverses `Q_u` and `Q_v`. Then for every large gluing parameter `R`, the realization
of the linearized operator `D_{w_R}` along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)` has a bounded linear right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`,
independent of `R`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) := by
  -- If `L^q` is trivial, so is every operator into it.
  rcases subsingleton_or_nontrivial (Lp V q stripMeasure) with hL | hL
  · exact Eventually.of_forall fun R ↦ ⟨0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      (norm_zero (E := Lp V q stripMeasure →L[ℝ] W1p V q)).trans_le (by positivity)⟩
  -- This is the case of the zero stabilizers on the zero space.
  exact (ω.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv
    (memLp_floerJetCoeff_of_comp_eq_id ω hQu) (memLp_floerJetCoeff_of_comp_eq_id ω hQv) (T := 0)
    (ι₁ := (0 : Unit →L[ℝ] Lp V q stripMeasure)) (ι₂ := (0 : Unit →L[ℝ] Lp V q stripMeasure))
    StripSobolev.ae_zero_apply_eq_zero StripSobolev.ae_zero_apply_eq_zero
    (Q₁ := Qu.prod 0) (Q₂ := Qv.prod 0) (by rw [coprod_zero_comp_prod_zero, hQu])
    (by rw [coprod_zero_comp_prod_zero, hQv])).mono fun _ ↦
      StripSobolev.exists_rightInverse_of_coprod_gluedStabilizer_zero

/-- **The linearized operator along the pre-glued map is onto.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq`, for every large
gluing parameter `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the
linearized operator along the pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)` is onto. -/
theorem eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop,
      Surjective (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) := by
  filter_upwards [ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hQu hQv] with R ⟨Q, hQ, _⟩
  exact surjective_of_comp_eq_id hQ

/-- **The index along the pre-glued map is additive.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`, if the
realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for their data, from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, are Fredholm, then for
every large gluing parameter `R` the realization `D_{w_R}` along the pre-glued map `w_R` for the
data `(J_R, K_s^R, K_t^R)` is Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    (hDu : (ω.floerSobolevOperator q Ju Ksu Ktu u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q Jv Ksv Ktv v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).index =
          (ω.floerSobolevOperator q Ju Ksu Ktu u).index +
            (ω.floerSobolevOperator q Jv Ksv Ktv v).index := by
  rw [floerSobolevOperator_def] at hDu hDv
  -- Every operator within `ε` of the glued operators has the sum of the indices, for long necks.
  obtain ⟨ε, hε, R₀, hR₀⟩ :=
    exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
      hq hMu hMv
      (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hux hdux hdu)
      (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hvx hdvx hdv)
      hDu hDv
  filter_upwards [eventually_ge_atTop R₀,
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv hε] with R hR hS
  simpa only [floerSobolevOperator_def] using hR₀ R hR _ hS

/-- **The kernel along the pre-glued map of regular pieces.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`,
suppose that the realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for
their data, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, have
bounded linear right inverses and finite-dimensional kernels. Then for every large gluing parameter
`R` the kernel of the realization `D_{w_R}` along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)` is finite-dimensional, and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ
          (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).ker ∧
        Module.finrank ℝ
            (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu : Surjective (ω.floerSobolevOperator q Ju Ksu Ktu u) := surjective_of_comp_eq_id hQu
  have hsv : Surjective (ω.floerSobolevOperator q Jv Ksv Ktv v) := surjective_of_comp_eq_id hQv
  filter_upwards [ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq
    hq hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv
    (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv),
    ω.eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hQu hQv]
    with R ⟨hF, hind⟩ hs
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hF.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ hs, index_of_surjective _ hsu, index_of_surjective _ hsv] at hind
  exact_mod_cast hind

end Exponent

/-! ### A Floer cylinder glued to the negative end of domain-dependent data -/

omit [FiniteDimensional ℝ V] in
/-- The data `D(s - R, t)` of `v` translated by `-R` are, on `s < 0` and for large `R`, the
cylindrical data `(J_t, 0, H_t)` when `D` is for large `-s`. -/
private theorem eventually_forall_lt_zero_comp_sub_eq
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jv (z - (R, 0)) = J (z + (R, 0)).2 ∧ Ksv (z - (R, 0)) = 0 ∧
        Ktv (z - (R, 0)) = H (z + (R, 0)).2 := by
  obtain ⟨Sv, hSv⟩ := eventually_atBot.1 hdv
  filter_upwards [eventually_ge_atTop (-Sv)] with R hR z hz
  have hz' : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  simpa [hz'] using hSv (z.1 - R) (by linarith) z.2

/-- **Uniformly bounded right inverses along a Floer cylinder glued to domain-dependent data.** Let
`u` be a map of the cylinder converging to the orbit `x` at `+∞`, with the cylindrical datum
`K = H_t dt`, and `v` a map converging to `x` at `-∞`, with data `(J_v, K_s^v, K_t^v)` that are the
cylindrical data `(J_t, 0, H_t)` for large `-s`, such as a continuation cylinder or the capped pair
of pants read on the cylinder. If the realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to
`L^q(ℝ × S¹, V)` have bounded linear right inverses `Q_u` and `Q_v`, then for every large `R` the
realization along the pre-glued map `w_R` for the translated data `(J_v, K_s^v, K_t^v)(s - R, t)`
has a bounded linear right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) :=
  ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hQu hQv

/-- **The index of a Floer cylinder glued to domain-dependent data is additive.** Under the
hypotheses of `eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub` on `u` and `v`,
if the coefficients of the linearized operators along `u` and `v` are essentially bounded and their
realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`, for a finite exponent
`1 ≤ q`, are Fredholm, then for every large `R` the realization along the pre-glued map `w_R` for
the translated data `(J_v, K_s^v, K_t^v)(s - R, t)` is Fredholm of index `ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_sub
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    (hDu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q Jv Ksv Ktv v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
            (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).index =
          (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index +
            (ω.floerSobolevOperator q Jv Ksv Ktv v).index :=
  ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq hq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv hDu hDv

end TauCeti.SymplecticForm
