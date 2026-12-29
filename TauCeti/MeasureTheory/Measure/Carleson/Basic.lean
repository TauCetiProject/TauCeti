/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Carleson measures

Let `X` be a pseudometric space with a measure `μ`. We use `X × ℝ` as the ambient space for
the upper half-space `X × (0, ∞)`. The **Carleson box** over `B(x, r)` is
`S(B(x, r)) = B(x, r) × (0, r)` (`TauCeti.Carleson.carlesonBox`). The **Carleson norm** of a
measure `ν` on `X × ℝ` is `‖ν‖_C = sup_{x, r} ν(S(B(x, r))) / μ(B(x, r))`
(`MeasureTheory.Measure.carlesonNorm`), and `ν` is a **Carleson measure**
(`MeasureTheory.Measure.IsCarlesonMeasure`) when `‖ν‖_C < ∞`.

Carleson boxes only contain points at heights `0 < t`, so only the restriction of `ν` to
`X ×ˢ Ioi 0` enters `carlesonNorm`
(`MeasureTheory.Measure.carlesonNorm_restrict_univ_prod_Ioi`); all mass of `ν` at heights `t ≤ 0`
is ignored, and `IsCarlesonMeasure` says nothing about it. A Carleson measure on the upper
half-space in the usual sense corresponds to a measure `ν` with `IsCarlesonMeasure` and
`ν (univ ×ˢ Iic 0) = 0`.
Division is in `ℝ≥0∞`: a ball with `μ(B) = 0` under a box with `ν(S(B)) > 0` contributes `∞`,
while terms with `r ≤ 0` are `0 / 0 = 0`.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.Carleson

variable {X : Type*} [PseudoMetricSpace X]

/-- The **Carleson box** over the open ball `B(x, r)`: `S(B(x, r)) = B(x, r) × (0, r)`. -/
def carlesonBox (x : X) (r : ℝ) : Set (X × ℝ) :=
  ball x r ×ˢ Ioo 0 r

/-- Unfolding lemma for `TauCeti.Carleson.carlesonBox`. -/
theorem carlesonBox_def (x : X) (r : ℝ) : carlesonBox x r = ball x r ×ˢ Ioo 0 r := (rfl)

/-- Membership characterization for `TauCeti.Carleson.carlesonBox`. -/
@[simp]
theorem mem_carlesonBox {x : X} {r : ℝ} {p : X × ℝ} :
    p ∈ carlesonBox x r ↔ dist p.1 x < r ∧ 0 < p.2 ∧ p.2 < r := by
  simp [carlesonBox_def, mem_prod, mem_ball, mem_Ioo]

/-- A Carleson box of nonpositive radius is empty. -/
@[simp]
theorem carlesonBox_eq_empty_of_nonpos {x : X} {r : ℝ} (hr : r ≤ 0) : carlesonBox x r = ∅ := by
  simp [carlesonBox_def, Ioo_eq_empty_of_le hr]

/-- A Carleson box over a smaller ball and radius is contained in the larger Carleson box. -/
theorem carlesonBox_subset_carlesonBox {x y : X} {r R : ℝ} (hball : ball x r ⊆ ball y R)
    (hr : r ≤ R) : carlesonBox x r ⊆ carlesonBox y R :=
  prod_mono hball (Ioo_subset_Ioo_right hr)

/-- Carleson boxes are monotone in the radius. -/
@[gcongr]
theorem carlesonBox_mono {x : X} {r R : ℝ} (hr : r ≤ R) :
    carlesonBox x r ⊆ carlesonBox x R :=
  carlesonBox_subset_carlesonBox (ball_subset_ball hr) hr

/-- Carleson boxes are open. -/
@[simp]
theorem isOpen_carlesonBox (x : X) (r : ℝ) : IsOpen (carlesonBox x r) :=
  isOpen_ball.prod isOpen_Ioo

/-- Carleson boxes are measurable. -/
@[simp, measurability]
theorem measurableSet_carlesonBox [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) (r : ℝ) :
    MeasurableSet (carlesonBox x r) :=
  (isOpen_carlesonBox x r).measurableSet

end TauCeti.Carleson

namespace MeasureTheory.Measure

open TauCeti.Carleson
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **Carleson norm** of `ν` with respect to `μ`:
`‖ν‖_C = sup_{x, r} ν(S(B(x, r))) / μ(B(x, r))`. -/
noncomputable def carlesonNorm (ν : Measure (X × ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ), ν (carlesonBox x r) / μ (ball x r)

/-- Unfolding lemma for `MeasureTheory.Measure.carlesonNorm`. -/
theorem carlesonNorm_def (ν : Measure (X × ℝ)) (μ : Measure X) :
    ν.carlesonNorm μ = ⨆ (x : X) (r : ℝ), ν (carlesonBox x r) / μ (ball x r) := (rfl)

/-- Characterization of upper bounds for the Carleson norm. -/
theorem carlesonNorm_le_iff {ν : Measure (X × ℝ)} {μ : Measure X} {C : ℝ≥0∞} :
    ν.carlesonNorm μ ≤ C ↔ ∀ (x : X) (r : ℝ), ν (carlesonBox x r) / μ (ball x r) ≤ C := by
  simp [carlesonNorm_def]

/-- Each box ratio `ν (carlesonBox x r) / μ (ball x r)` is at most the Carleson norm. -/
theorem measure_carlesonBox_div_le_carlesonNorm (ν : Measure (X × ℝ)) (μ : Measure X) (x : X)
    (r : ℝ) : ν (carlesonBox x r) / μ (ball x r) ≤ ν.carlesonNorm μ :=
  le_iSup₂_of_le x r le_rfl

/-- Box measure bound from the Carleson norm when `0 < μ(B(x, r)) < ∞`. -/
theorem measure_carlesonBox_le_carlesonNorm_mul (ν : Measure (X × ℝ)) (μ : Measure X)
    {x : X} {r : ℝ} (hpos : μ (ball x r) ≠ 0) (hfin : μ (ball x r) ≠ ∞) :
    ν (carlesonBox x r) ≤ ν.carlesonNorm μ * μ (ball x r) :=
  (ENNReal.div_le_iff hpos hfin).1 (measure_carlesonBox_div_le_carlesonNorm ν μ x r)

/-- The Carleson norm of the zero measure is zero. -/
@[simp]
theorem carlesonNorm_zero (μ : Measure X) : (0 : Measure (X × ℝ)).carlesonNorm μ = 0 := by
  simp [carlesonNorm_def]

/-- The Carleson norm is monotone in `ν`. -/
@[gcongr]
theorem carlesonNorm_mono {ν₁ ν₂ : Measure (X × ℝ)} {μ : Measure X} (h : ν₁ ≤ ν₂) :
    ν₁.carlesonNorm μ ≤ ν₂.carlesonNorm μ :=
  carlesonNorm_le_iff.2 fun x r => (ENNReal.div_le_div_right (h (carlesonBox x r)) _).trans
    (measure_carlesonBox_div_le_carlesonNorm ν₂ μ x r)

/-- Scaling `ν` by `c` scales its Carleson norm by `c`. -/
@[simp]
theorem carlesonNorm_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (c : R) (ν : Measure (X × ℝ)) (μ : Measure X) :
    (c • ν).carlesonNorm μ = c • ν.carlesonNorm μ := by
  simp_rw [carlesonNorm_def, smul_apply, smul_div_assoc, ENNReal.smul_iSup]

/-- The Carleson norm is subadditive. -/
theorem carlesonNorm_add_le (ν₁ ν₂ : Measure (X × ℝ)) (μ : Measure X) :
    (ν₁ + ν₂).carlesonNorm μ ≤ ν₁.carlesonNorm μ + ν₂.carlesonNorm μ := by
  refine carlesonNorm_le_iff.2 fun x r => ?_
  rw [add_apply, ENNReal.add_div]
  exact add_le_add (measure_carlesonBox_div_le_carlesonNorm ν₁ μ x r)
    (measure_carlesonBox_div_le_carlesonNorm ν₂ μ x r)

/-- The product of `μ` with a height measure `ρ` has Carleson norm at most `ρ (Ioi 0)`. -/
theorem carlesonNorm_prod_le (μ : Measure X) (ρ : Measure ℝ) :
    (μ.prod ρ).carlesonNorm μ ≤ ρ (Ioi 0) := by
  by_cases hρ : SFinite ρ
  · refine carlesonNorm_le_iff.2 fun x r => ENNReal.div_le_of_le_mul ?_
    rw [carlesonBox_def, prod_prod, mul_comm]
    exact mul_le_mul_left (measure_mono Ioo_subset_Ioi_self) _
  · simp [prod_eq_zero_of_not_sfinite hρ]

/-- The product of `μ` with a height measure `ρ` that is zero or a probability measure has
Carleson norm at most `1`. This covers a point mass `dirac t` in the height variable. -/
theorem carlesonNorm_prod_le_one (μ : Measure X) (ρ : Measure ℝ) [IsZeroOrProbabilityMeasure ρ] :
    (μ.prod ρ).carlesonNorm μ ≤ 1 :=
  (carlesonNorm_prod_le μ ρ).trans prob_le_one

/-- The measure `μ` placed at the height `t > 0` has Carleson norm exactly `1`, if some ball of
radius `r > t` has measure neither `0` nor `∞`. -/
theorem carlesonNorm_prod_dirac {μ : Measure X} {t r : ℝ} {x : X} (ht : 0 < t) (htr : t < r)
    (h₀ : μ (ball x r) ≠ 0) (htop : μ (ball x r) ≠ ∞) :
    (μ.prod (dirac t)).carlesonNorm μ = 1 := by
  refine (carlesonNorm_prod_le_one μ (dirac t)).antisymm ?_
  calc 1 = (μ.prod (dirac t)) (carlesonBox x r) / μ (ball x r) := by
        rw [carlesonBox_def, prod_prod, dirac_apply_of_mem (mem_Ioo.2 ⟨ht, htr⟩), mul_one,
          ENNReal.div_self h₀ htop]
    _ ≤ (μ.prod (dirac t)).carlesonNorm μ := measure_carlesonBox_div_le_carlesonNorm _ μ x r

/-- The Carleson norm of `ν` is that of its restriction to the upper half-space `X × (0, ∞)`. -/
@[simp]
theorem carlesonNorm_restrict_univ_prod_Ioi (ν : Measure (X × ℝ)) (μ : Measure X) :
    (ν.restrict (univ ×ˢ Ioi 0)).carlesonNorm μ = ν.carlesonNorm μ := by
  have h (x : X) (r : ℝ) :
      ν.restrict (univ ×ˢ Ioi 0) (carlesonBox x r) = ν (carlesonBox x r) := by
    rw [carlesonBox_def]
    exact restrict_eq_self ν (Set.prod_mono (subset_univ _) Ioo_subset_Ioi_self)
  simp_rw [carlesonNorm_def, h]

/-- `ν` is a **Carleson measure** with respect to `μ` if its Carleson norm is finite. -/
def IsCarlesonMeasure (ν : Measure (X × ℝ)) (μ : Measure X) : Prop :=
  ν.carlesonNorm μ < ∞

/-- Unfolding lemma for `MeasureTheory.Measure.IsCarlesonMeasure`. -/
theorem isCarlesonMeasure_iff {ν : Measure (X × ℝ)} {μ : Measure X} :
    ν.IsCarlesonMeasure μ ↔ ν.carlesonNorm μ < ∞ := Iff.rfl

/-- `ν` is a Carleson measure if and only if its restriction to the upper half-space `X × (0, ∞)`
is one. -/
@[simp]
theorem isCarlesonMeasure_restrict_univ_prod_Ioi {ν : Measure (X × ℝ)} {μ : Measure X} :
    (ν.restrict (univ ×ˢ Ioi 0)).IsCarlesonMeasure μ ↔ ν.IsCarlesonMeasure μ := by
  rw [isCarlesonMeasure_iff, carlesonNorm_restrict_univ_prod_Ioi, isCarlesonMeasure_iff]

/-- The zero measure is a Carleson measure. -/
@[simp]
theorem isCarlesonMeasure_zero (μ : Measure X) : (0 : Measure (X × ℝ)).IsCarlesonMeasure μ := by
  rw [isCarlesonMeasure_iff, carlesonNorm_zero]
  exact ENNReal.zero_lt_top

/-- The product of `μ` with a height measure `ρ` giving finite mass to `(0, ∞)` is a Carleson
measure. -/
theorem isCarlesonMeasure_prod (μ : Measure X) (ρ : Measure ℝ) (hρ : ρ (Ioi 0) ≠ ∞) :
    (μ.prod ρ).IsCarlesonMeasure μ :=
  (carlesonNorm_prod_le μ ρ).trans_lt hρ.lt_top

/-- A measure dominated by a Carleson measure is a Carleson measure. -/
theorem IsCarlesonMeasure.mono {ν₁ ν₂ : Measure (X × ℝ)} {μ : Measure X}
    (hν : ν₂.IsCarlesonMeasure μ) (h : ν₁ ≤ ν₂) : ν₁.IsCarlesonMeasure μ :=
  (carlesonNorm_mono h).trans_lt hν

/-- A finite scalar multiple of a Carleson measure is a Carleson measure. -/
theorem IsCarlesonMeasure.smul {ν : Measure (X × ℝ)} {μ : Measure X} {c : ℝ≥0∞}
    (hν : ν.IsCarlesonMeasure μ) (hc : c ≠ ∞) : (c • ν).IsCarlesonMeasure μ := by
  rw [isCarlesonMeasure_iff, carlesonNorm_smul, smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top hν

/-- The sum of two Carleson measures is a Carleson measure. -/
theorem IsCarlesonMeasure.add {ν₁ ν₂ : Measure (X × ℝ)} {μ : Measure X}
    (h₁ : ν₁.IsCarlesonMeasure μ) (h₂ : ν₂.IsCarlesonMeasure μ) : (ν₁ + ν₂).IsCarlesonMeasure μ :=
  (carlesonNorm_add_le ν₁ ν₂ μ).trans_lt (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)

end MeasureTheory.Measure
