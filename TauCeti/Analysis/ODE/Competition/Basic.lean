/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# The two-species competition system

The two coordinates satisfy logistic equations with an additional term from the other
coordinate. The multiplicative form preserves each axis and each open half-plane.
Comparison with the scalar logistic equation keeps solutions from the closed quadrant
in a compact rectangle. This gives global forward existence, including initial points
on either axis.

The zero set consists of the three axial equilibria and the simultaneous solutions of
the two linear equations. In the singular case the lines can coincide.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- Two-species competition with growth rates `r₁, r₂`, capacities `K₁, K₂` and
competition coefficients `a, b`. -/
def competitionField (r₁ r₂ K₁ K₂ a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (r₁ * z.1 * (1 - (z.1 + a * z.2) / K₁), r₂ * z.2 * (1 - (z.2 + b * z.1) / K₂))

@[simp]
theorem competitionField_fst (r₁ r₂ K₁ K₂ a b : ℝ) (z : ℝ × ℝ) :
    (competitionField r₁ r₂ K₁ K₂ a b z).1 = r₁ * z.1 * (1 - (z.1 + a * z.2) / K₁) := (rfl)

@[simp]
theorem competitionField_snd (r₁ r₂ K₁ K₂ a b : ℝ) (z : ℝ × ℝ) :
    (competitionField r₁ r₂ K₁ K₂ a b z).2 = r₂ * z.2 * (1 - (z.2 + b * z.1) / K₂) := (rfl)

variable {r₁ r₂ K₁ K₂ a b : ℝ}

/-- The field is smooth for all parameter values. -/
theorem contDiff_competitionField {n : WithTop ℕ∞} :
    ContDiff ℝ n (competitionField r₁ r₂ K₁ K₂ a b) := by
  unfold competitionField
  fun_prop

/-- Classification of the equilibria, without restricting the coordinates to the quadrant. -/
theorem competitionField_eq_zero_iff (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (p : ℝ × ℝ) :
    competitionField r₁ r₂ K₁ K₂ a b p = 0 ↔
      p = (0, 0) ∨ p = (K₁, 0) ∨ p = (0, K₂) ∨
        p.1 + a * p.2 = K₁ ∧ p.2 + b * p.1 = K₂ := by
  obtain ⟨x, y⟩ := p
  simp only [Prod.ext_iff, competitionField_fst, competitionField_snd, Prod.fst_zero,
    Prod.snd_zero, mul_eq_zero, hr₁, hr₂, false_or, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    div_eq_one_iff_eq hK₁, div_eq_one_iff_eq hK₂]
  grind

/-- When the two lines are transverse their unique intersection has explicit coordinates. -/
theorem competition_intersection_iff_of_mul_ne_one (hab : a * b ≠ 1) (p : ℝ × ℝ) :
    p.1 + a * p.2 = K₁ ∧ p.2 + b * p.1 = K₂ ↔
      p = ((K₁ - a * K₂) / (1 - a * b), (K₂ - b * K₁) / (1 - a * b)) := by
  have hd := sub_ne_zero.mpr (Ne.symm hab)
  constructor
  · rintro ⟨rfl, rfl⟩
    ext <;> simp only [eq_div_iff hd] <;> ring
  · rintro rfl
    constructor <;> dsimp <;> rw [← mul_div_assoc, ← add_div, div_eq_iff hd] <;> ring

/-- In the parallel case the two linear constraints agree precisely when
`K₁ = a * K₂`. Intersecting the common line with the quadrant gives the equilibrium segment
for positive parameters. -/
theorem competition_intersection_iff_of_mul_eq_one (hab : a * b = 1) (p : ℝ × ℝ) :
    p.1 + a * p.2 = K₁ ∧ p.2 + b * p.1 = K₂ ↔
      K₁ = a * K₂ ∧ p.1 + a * p.2 = K₁ := by
  constructor
  · rintro ⟨rfl, rfl⟩
    rw [mul_add, ← mul_assoc, hab, one_mul, add_comm]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨hx, by linear_combination b * hx + (K₂ - p.2) * hab⟩

variable {z : ℝ → ℝ × ℝ} {s : Set ℝ} {t t₀ : ℝ}

/-- The first population satisfies its scalar equation even at a boundary time. -/
theorem hasDerivWithinAt_competition_fst
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ (z u).1)
      (r₁ * (z t).1 * (1 - ((z t).1 + a * (z t).2) / K₁)) s t :=
  (hasFDerivAt_fst.comp_hasDerivWithinAt t (hz t ht)).congr_deriv (by simp)

/-- The second population satisfies its scalar equation even at a boundary time. -/
theorem hasDerivWithinAt_competition_snd
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ (z u).2)
      (r₂ * (z t).2 * (1 - ((z t).2 + b * (z t).1) / K₂)) s t :=
  (hasFDerivAt_snd.comp_hasDerivWithinAt t (hz t ht)).congr_deriv (by simp)

/-- Swapping coordinates and parameters interchanges the two equations. -/
theorem isIntegralCurveOn_competition_swap
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) :
    IsIntegralCurveOn (fun u ↦ (z u).swap) (fun _ ↦ competitionField r₂ r₁ K₂ K₁ b a) s :=
  fun _ ht ↦ (hasDerivWithinAt_competition_snd hz ht).prodMk
    (hasDerivWithinAt_competition_fst hz ht)

/-- Exponential representation of the first coordinate along any solution interval. -/
theorem competition_fst_eq_exp (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) :
    (z t).1 = Real.exp (∫ u in t₀..t, r₁ * (1 - ((z u).1 + a * (z u).2) / K₁)) * (z t₀).1 := by
  have h := eq_exp_integral_smul_of_hasDerivWithinAt_smul hs
    (g := fun u ↦ r₁ * (1 - ((z u).1 + a * (z u).2) / K₁))
    (by have := hz.continuousOn; fun_prop)
    (fun u hu ↦ (hasDerivWithinAt_competition_fst hz hu).congr_deriv
      (by simp only [smul_eq_mul]; ring)) ht₀ ht
  rwa [smul_eq_mul] at h

/-- Positive initial coordinates stay positive throughout the solution interval. -/
theorem competition_pos (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) (ht₀ : t₀ ∈ s)
    (hx : 0 < (z t₀).1) (hy : 0 < (z t₀).2) (ht : t ∈ s) :
    0 < (z t).1 ∧ 0 < (z t).2 := by
  constructor
  · rw [competition_fst_eq_exp hs hz ht₀ ht]
    exact mul_pos (Real.exp_pos _) hx
  · change 0 < (z t).swap.1
    rw [competition_fst_eq_exp hs (isIntegralCurveOn_competition_swap hz) ht₀ ht]
    exact mul_pos (Real.exp_pos _) hy

/-- A trajectory starting in the closed quadrant remains there. -/
theorem competition_nonneg (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) (ht₀ : t₀ ∈ s)
    (h : 0 ≤ z t₀) (ht : t ∈ s) : 0 ≤ z t := by
  constructor
  · rw [competition_fst_eq_exp hs hz ht₀ ht]
    exact mul_nonneg (Real.exp_pos _).le h.1
  · change 0 ≤ (z t).swap.1
    rw [competition_fst_eq_exp hs (isIntegralCurveOn_competition_swap hz) ht₀ ht]
    exact mul_nonneg (Real.exp_pos _).le h.2

/-- The first coordinate is bounded by the larger of the starting value and its capacity.
No assumptions on the second equation are needed. -/
theorem competition_fst_le_max (hr₁ : 0 ≤ r₁) (hK₁ : 0 < K₁) (ha : 0 ≤ a)
    (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s)
    (ht₀ : t₀ ∈ s) (h : 0 ≤ z t₀) (ht : t ∈ s) (hle : t₀ ≤ t) :
    (z t).1 ≤ max (z t₀).1 K₁ := by
  let M := max (z t₀).1 K₁
  let q (u : ℝ) := -(r₁ * (z u).1 / K₁)
  have hsub : Icc t₀ t ⊆ s := hs.out ht₀ ht
  have hx := continuous_fst.comp_continuousOn (hz.continuousOn.mono hsub)
  have hq : ContinuousOn q (Icc t₀ t) := ((continuousOn_const.mul hx).div_const K₁).neg
  have hb := le_mul_exp_integral_of_deriv_le_mul hle
    (f := fun u ↦ (z u).1 - M)
    (f' := fun u ↦ r₁ * (z u).1 * (1 - ((z u).1 + a * (z u).2) / K₁))
    (hx.sub continuousOn_const) (hq.mono Ioo_subset_Icc_self)
    (hq.intervalIntegrable_of_Icc hle)
    (fun u hu ↦ ((hasDerivWithinAt_competition_fst hz (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds hu.1 hu.2) hsub)).sub_const M)
  apply sub_nonpos.mp
  refine (hb ?_).trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_max_left _ _)) (Real.exp_pos _).le)
  intro u hu
  have hp := competition_nonneg hs hz ht₀ h (hsub (Ioo_subset_Icc_self hu))
  have h₁ : 0 ≤ (z u).1 := hp.1
  have h₂ : 0 ≤ (z u).2 := hp.2
  have hM : K₁ ≤ M := le_max_right _ _
  dsimp only [q]
  have hn := mul_nonneg (div_nonneg (mul_nonneg hr₁ h₁) hK₁.le)
    (add_nonneg (sub_nonneg.mpr hM) (mul_nonneg ha h₂))
  field_simp at hn ⊢
  linarith only [hn]

/-- Every forward segment stays in the rectangle determined by the initial condition
and the two carrying capacities. -/
theorem competition_mem_Icc (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s)
    (ht₀ : t₀ ∈ s) (h : 0 ≤ z t₀) (ht : t ∈ s) (hle : t₀ ≤ t) :
    z t ∈ Icc 0 (z t₀ ⊔ (K₁, K₂)) :=
  ⟨competition_nonneg hs hz ht₀ h ht, competition_fst_le_max hr₁ hK₁ ha hs hz ht₀ h ht hle,
    competition_fst_le_max hr₂ hK₂ hb hs (isIntegralCurveOn_competition_swap hz)
      ht₀ ⟨h.2, h.1⟩ ht hle⟩

/-- Global forward existence and uniqueness from the closed quadrant. Uniqueness is on the
time half-line, allowing arbitrary extensions of the curve to negative arguments. -/
theorem exists_isIntegralCurveOn_Ici_competitionField (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℝ × ℝ} (hp : 0 ≤ p) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = p ∧
      IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0) ∧
      ∀ w : ℝ → ℝ × ℝ, w 0 = p →
        IsIntegralCurveOn w (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0) →
        EqOn w z (Ici 0) := by
  have hc : ContDiff ℝ 1 (competitionField r₁ r₂ K₁ K₂ a b) := contDiff_competitionField
  obtain ⟨w, hw0, hw⟩ := hc.exists_isIntegralCurveOn_Ici_of_isCompact (x₀ := p)
    (isCompact_Icc (a := 0) (b := p ⊔ (K₁, K₂))) (by
      intro T hT v hv hv0 u hu
      subst p
      exact competition_mem_Icc hr₁ hr₂ hK₁ hK₂ ha hb ordConnected_Ico hv
        ⟨le_rfl, hT⟩ hp hu hu.1)
  exact ⟨w, hw0, hw, fun v hv0 hv ↦ IsIntegralCurveOn.eqOn_of_contDiffAt hv hw
    isPreconnected_Ici (fun _ _ ↦ hc.contDiffAt) (mem_Ici.mpr le_rfl) (hv0.trans hw0.symm)⟩

end TauCeti
