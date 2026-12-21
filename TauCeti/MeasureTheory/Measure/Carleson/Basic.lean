/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Carleson measures and Carleson's embedding theorem

Let `(X, d, μ)` be a space of homogeneous type, that is, a pseudometric space equipped with a
locally finite, open-positive doubling measure `μ` with doubling constant `D`
(`TauCeti.IsDoubling μ D`). We model the upper half-space over `X` as `X × ℝ` together with a
measure `ν` on `X × ℝ` giving no mass to `{p | p.2 ≤ 0}`.

For a ball `B(x, r)` in `X`, the **Carleson box** over `B(x, r)` is
`S(B(x, r)) = B(x, r) × (0, r)` (`TauCeti.Carleson.carlesonBox`). The **aperture-1 nontangential
cone**
at `x ∈ X` is `Γ(x) = {(y, t) | dist y x < t}` (`TauCeti.Carleson.nontangentialCone`), the **tent**
over
a set `O ⊆ X` is `T(O) = {(y, t) | 0 < t ∧ B(y, t) ⊆ O}` (`TauCeti.Carleson.tent`), and the
**nontangential maximal function** of `F : X × ℝ → E` is
`N F(x) = sup_{p ∈ Γ(x)} ‖F p‖ₑ` (`TauCeti.Carleson.nontangentialMaximal`).

The **Carleson norm** of `ν` with respect to `μ` is
`‖ν‖_C = sup_{x, r} ν(S(B(x, r))) / μ(B(x, r))` (`TauCeti.Carleson.carlesonNorm`), and `ν` is a
**Carleson measure** (`TauCeti.Carleson.IsCarlesonMeasure`) when `‖ν‖_C < ∞`.

## Main results

* `TauCeti.Carleson.lowerSemicontinuous_nontangentialMaximal` and
  `TauCeti.Carleson.measurable_nontangentialMaximal`: the nontangential maximal function is lower
  semicontinuous, hence Borel measurable, without any measurability hypothesis on `F`.
* `TauCeti.Carleson.measure_tent_le_carlesonNorm_mul`: for any `O ⊆ X`,
  `ν(T(O)) ≤ D² ‖ν‖_C μ(O)`, proved by applying Vitali's covering lemma to the truncated tents
  `T(O) ∩ {p | p.2 ≤ N}` and taking the monotone limit as `N → ∞`.
* `TauCeti.Carleson.lintegral_enorm_le_carlesonNorm_mul_lintegral_nontangentialMaximal`:
  **Carleson's
  embedding theorem** (Carleson 1962),
  `∫⁻ p, ‖F p‖ₑ ∂ν ≤ D² ‖ν‖_C ∫⁻ x, N F(x) ∂μ`,
  for any `ν` supported on `{p | 0 < p.2}` and any `F` with `‖F ·‖ₑ` a.e. measurable.
* `TauCeti.Carleson.lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_nontangentialMaximal_rpow`:
  the `L^p` form of Carleson's embedding for every exponent `0 ≤ r`.
* `TauCeti.Carleson.carlesonNorm_prod_dirac` and
  `TauCeti.Carleson.carlesonNorm_prod_volume_Ioo_le`: the
  canonical examples `μ ⊗ δ_{t₀}` (norm `1`) and `μ ⊗ (volume|_{ (0, 1) })` (norm at most `1`).

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §3.3.
-/

public section

namespace TauCeti.Carleson

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Geometry

variable {X : Type*} [PseudoMetricSpace X]

/-- The **Carleson box** over the open ball `B(x, r)`: `S(B(x, r)) = B(x, r) × (0, r)`. -/
def carlesonBox (x : X) (r : ℝ) : Set (X × ℝ) :=
  ball x r ×ˢ Ioo 0 r

/-- Unfolding lemma for `TauCeti.Carleson.carlesonBox`. -/
theorem carlesonBox_def (x : X) (r : ℝ) :
    carlesonBox x r = ball x r ×ˢ Ioo 0 r := (rfl)

/-- Membership characterization for `TauCeti.Carleson.carlesonBox`. -/
@[simp]
theorem mem_carlesonBox {x : X} {r : ℝ} {p : X × ℝ} :
    p ∈ carlesonBox x r ↔ dist p.1 x < r ∧ 0 < p.2 ∧ p.2 < r := by
  simp [carlesonBox_def, mem_prod, mem_ball, mem_Ioo]

/-- A Carleson box of nonpositive radius is empty. -/
@[simp]
theorem carlesonBox_eq_empty_of_nonpos {x : X} {r : ℝ} (hr : r ≤ 0) :
    carlesonBox x r = ∅ := by
  simp [carlesonBox_def, Ioo_eq_empty_of_le hr]

/-- Carleson boxes are open. -/
theorem isOpen_carlesonBox (x : X) (r : ℝ) : IsOpen (carlesonBox x r) :=
  isOpen_ball.prod isOpen_Ioo

/-- Carleson boxes are measurable. -/
theorem measurableSet_carlesonBox [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) (r : ℝ) :
    MeasurableSet (carlesonBox x r) :=
  (isOpen_carlesonBox x r).measurableSet

/-- Carleson boxes are monotone in the radius. -/
theorem carlesonBox_subset_carlesonBox {x : X} {r s : ℝ} (hrs : r ≤ s) :
    carlesonBox x r ⊆ carlesonBox x s :=
  prod_mono (ball_subset_ball hrs) (Ioo_subset_Ioo_right hrs)

/-- The **nontangential cone** of aperture `1` with vertex `x`:
`Γ(x) = {(y, t) | dist y x < t}`. -/
def nontangentialCone (x : X) : Set (X × ℝ) :=
  {p : X × ℝ | dist p.1 x < p.2}

/-- Unfolding lemma for `TauCeti.Carleson.nontangentialCone`. -/
theorem nontangentialCone_def (x : X) :
    nontangentialCone x = {p : X × ℝ | dist p.1 x < p.2} := (rfl)

/-- Membership characterization for `TauCeti.Carleson.nontangentialCone`. -/
@[simp]
theorem mem_nontangentialCone {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone x ↔ dist p.1 x < p.2 := Iff.rfl

/-- Points of a nontangential cone have positive height. -/
theorem snd_pos_of_mem_nontangentialCone {x : X} {p : X × ℝ} (hp : p ∈ nontangentialCone x) :
    0 < p.2 :=
  dist_nonneg.trans_lt hp

/-- `p` lies in the cone at `x` iff `x ∈ ball p.1 p.2`. -/
theorem mem_nontangentialCone_iff_mem_ball {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone x ↔ x ∈ ball p.1 p.2 := by
  rw [mem_nontangentialCone, mem_ball, dist_comm]

/-- Nontangential cones are open. -/
theorem isOpen_nontangentialCone (x : X) : IsOpen (nontangentialCone x) :=
  isOpen_lt (continuous_fst.dist continuous_const) continuous_snd

/-- Nontangential cones are measurable. -/
theorem measurableSet_nontangentialCone [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) :
    MeasurableSet (nontangentialCone x) :=
  (isOpen_nontangentialCone x).measurableSet

/-- The **tent** over a set `O ⊆ X`: `T(O) = {(y, t) | 0 < t ∧ B(y, t) ⊆ O}`. -/
def tent (O : Set X) : Set (X × ℝ) :=
  {p : X × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ O}

/-- Unfolding lemma for `TauCeti.Carleson.tent`. -/
theorem tent_def (O : Set X) :
    tent O = {p : X × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ O} := (rfl)

/-- Membership characterization for `TauCeti.Carleson.tent`. -/
@[simp]
theorem mem_tent {O : Set X} {p : X × ℝ} :
    p ∈ tent O ↔ 0 < p.2 ∧ ball p.1 p.2 ⊆ O := Iff.rfl

/-- The tent over the empty set is empty. -/
@[simp]
theorem tent_empty : tent (∅ : Set X) = ∅ := by
  ext p
  simp only [mem_tent, subset_empty_iff, mem_empty_iff_false, iff_false, not_and]
  intro hp hball
  exact (nonempty_ball.2 hp).ne_empty hball

/-- The tent over `univ` is the open upper half-space `univ ×ˢ Ioi 0`. -/
@[simp]
theorem tent_univ : tent (univ : Set X) = univ ×ˢ Ioi 0 := by
  ext p
  simp [mem_tent]

/-- For every set `O ⊆ X`, the tent `T(O)` is Borel measurable (as the intersection of the
open upper half-space with a closed set). -/
theorem measurableSet_tent [MeasurableSpace X] [OpensMeasurableSpace X] (O : Set X) :
    MeasurableSet (tent O) := by
  have hclosed : IsClosed {p : X × ℝ | ball p.1 p.2 ⊆ O} := by
    rw [← isOpen_compl_iff]
    have hEq : {p : X × ℝ | ball p.1 p.2 ⊆ O}ᶜ =
        ⋃ (z : X) (_ : z ∉ O), {p : X × ℝ | dist z p.1 < p.2} := by
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, not_subset, mem_ball, mem_iUnion, exists_prop]
      exact ⟨fun ⟨z, hz1, hz2⟩ => ⟨z, hz2, hz1⟩, fun ⟨z, hz2, hz1⟩ => ⟨z, hz1, hz2⟩⟩
    rw [hEq]
    exact isOpen_iUnion fun z => isOpen_iUnion fun _ =>
      isOpen_lt (continuous_const.dist continuous_fst) continuous_snd
  have hEq : tent O = (univ ×ˢ Ioi (0 : ℝ)) ∩ {p : X × ℝ | ball p.1 p.2 ⊆ O} := by
    ext p; simp [tent_def]
  rw [hEq]
  exact (MeasurableSet.univ.prod measurableSet_Ioi).inter hclosed.measurableSet

/-- Tents are monotone in the base set. -/
theorem tent_mono {O₁ O₂ : Set X} (h : O₁ ⊆ O₂) : tent O₁ ⊆ tent O₂ :=
  fun _ hp => ⟨hp.1, hp.2.trans h⟩

/-- The Carleson box `carlesonBox x r` lies in the tent over `ball x (2 * r)`. -/
theorem carlesonBox_subset_tent_ball (x : X) (r : ℝ) :
    carlesonBox x r ⊆ tent (ball x (2 * r)) := by
  intro p hp
  rw [mem_carlesonBox] at hp
  refine ⟨hp.2.1, fun z hz => ?_⟩
  rw [mem_ball] at hz ⊢
  linarith [dist_triangle z p.1 x]

end Geometry

section NontangentialMaximal

variable {X E : Type*} [PseudoMetricSpace X] [ENorm E]

/-- The **nontangential maximal function** of `F : X × ℝ → E`:
`N F(x) = sup_{p ∈ Γ(x)} ‖F p‖ₑ`. -/
noncomputable def nontangentialMaximal (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  ⨆ p ∈ nontangentialCone x, ‖F p‖ₑ

/-- Unfolding lemma for `TauCeti.Carleson.nontangentialMaximal`. -/
theorem nontangentialMaximal_def (F : X × ℝ → E) (x : X) :
    nontangentialMaximal F x = ⨆ p ∈ nontangentialCone x, ‖F p‖ₑ := (rfl)

/-- A value at a point of the cone at `x` is at most the nontangential maximal function at `x`. -/
theorem enorm_le_nontangentialMaximal (F : X × ℝ → E) {x : X} {p : X × ℝ}
    (hp : p ∈ nontangentialCone x) :
    ‖F p‖ₑ ≤ nontangentialMaximal F x :=
  le_biSup (fun q => ‖F q‖ₑ) hp

/-- Characterization of upper bounds for the nontangential maximal function. -/
theorem nontangentialMaximal_le_iff {F : X × ℝ → E} {x : X} {c : ℝ≥0∞} :
    nontangentialMaximal F x ≤ c ↔ ∀ p ∈ nontangentialCone x, ‖F p‖ₑ ≤ c := by
  simp [nontangentialMaximal_def]

/-- Characterization of strict lower bounds for the nontangential maximal function. -/
theorem lt_nontangentialMaximal_iff {F : X × ℝ → E} {x : X} {c : ℝ≥0∞} :
    c < nontangentialMaximal F x ↔ ∃ p ∈ nontangentialCone x, c < ‖F p‖ₑ := by
  simp [nontangentialMaximal_def, lt_iSup_iff]

/-- The nontangential maximal function of the zero function is zero. -/
@[simp]
theorem nontangentialMaximal_zero {E' : Type*} [SeminormedAddCommGroup E'] (x : X) :
    nontangentialMaximal (0 : X × ℝ → E') x = 0 := by
  simp [nontangentialMaximal_def]

/-- The nontangential maximal function is monotone in the pointwise norm. -/
theorem nontangentialMaximal_mono {E' : Type*} [ENorm E'] {F : X × ℝ → E} {G : X × ℝ → E'}
    (h : ∀ p, 0 < p.2 → ‖F p‖ₑ ≤ ‖G p‖ₑ) (x : X) :
    nontangentialMaximal F x ≤ nontangentialMaximal G x :=
  nontangentialMaximal_le_iff.2 fun p hp =>
    (h p (snd_pos_of_mem_nontangentialCone hp)).trans (enorm_le_nontangentialMaximal G hp)

/-- If `s ≤ ‖F p‖ₑ`, then `s ≤ nontangentialMaximal F` on `ball p.1 p.2`. -/
theorem ball_subset_setOf_le_nontangentialMaximal (F : X × ℝ → E) {p : X × ℝ} {s : ℝ≥0∞}
    (hp : s ≤ ‖F p‖ₑ) :
    ball p.1 p.2 ⊆ {x | s ≤ nontangentialMaximal F x} :=
  fun _ hx => hp.trans (enorm_le_nontangentialMaximal F (mem_nontangentialCone_iff_mem_ball.2 hx))

/-- If `s < ‖F p‖ₑ`, then `s < nontangentialMaximal F` on `ball p.1 p.2`. -/
theorem ball_subset_setOf_lt_nontangentialMaximal (F : X × ℝ → E) {p : X × ℝ} {s : ℝ≥0∞}
    (hp : s < ‖F p‖ₑ) :
    ball p.1 p.2 ⊆ {x | s < nontangentialMaximal F x} :=
  fun _ hx => hp.trans_le
    (enorm_le_nontangentialMaximal F (mem_nontangentialCone_iff_mem_ball.2 hx))

/-- The nontangential maximal function is lower semicontinuous for every `F`. -/
theorem lowerSemicontinuous_nontangentialMaximal (F : X × ℝ → E) :
    LowerSemicontinuous (nontangentialMaximal F) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro s
  have hEq : nontangentialMaximal F ⁻¹' Ioi s = ⋃ (p : X × ℝ) (_ : s < ‖F p‖ₑ), ball p.1 p.2 := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_nontangentialMaximal_iff, mem_iUnion, exists_prop,
      mem_nontangentialCone_iff_mem_ball, and_comm]
  rw [hEq]
  exact isOpen_iUnion fun (p : X × ℝ) => isOpen_iUnion fun _ => isOpen_ball

/-- The nontangential maximal function is Borel measurable for every `F`. -/
theorem measurable_nontangentialMaximal [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : X × ℝ → E) :
    Measurable (nontangentialMaximal F) :=
  (lowerSemicontinuous_nontangentialMaximal F).measurable

end NontangentialMaximal

section CarlesonNorm

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **Carleson norm** of a measure `ν` on `X × ℝ` with respect to `μ` on `X`:
`‖ν‖_C = sup_{x, r} ν(S(B(x, r))) / μ(B(x, r))`. -/
noncomputable def carlesonNorm (ν : Measure (X × ℝ)) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ), ν (carlesonBox x r) / μ (ball x r)

/-- Unfolding lemma for `TauCeti.Carleson.carlesonNorm`. -/
theorem carlesonNorm_def (ν : Measure (X × ℝ)) (μ : Measure X) :
    carlesonNorm ν μ = ⨆ (x : X) (r : ℝ), ν (carlesonBox x r) / μ (ball x r) := (rfl)

/-- Characterization of upper bounds for the Carleson norm. -/
theorem carlesonNorm_le_iff {ν : Measure (X × ℝ)} {μ : Measure X} {C : ℝ≥0∞} :
    carlesonNorm ν μ ≤ C ↔ ∀ (x : X) (r : ℝ), ν (carlesonBox x r) / μ (ball x r) ≤ C := by
  simp [carlesonNorm_def]

/-- Each box ratio `ν (carlesonBox x r) / μ (ball x r)` is at most the Carleson norm. -/
theorem div_measure_ball_le_carlesonNorm (ν : Measure (X × ℝ)) (μ : Measure X) (x : X) (r : ℝ) :
    ν (carlesonBox x r) / μ (ball x r) ≤ carlesonNorm ν μ :=
  le_iSup₂_of_le x r le_rfl

/-- Box measure bound from the Carleson norm when `0 < μ(B(x, r)) < ∞`. -/
theorem measure_carlesonBox_le_carlesonNorm_mul (ν : Measure (X × ℝ)) (μ : Measure X)
    {x : X} {r : ℝ} (hpos : μ (ball x r) ≠ 0) (hfin : μ (ball x r) ≠ ∞) :
    ν (carlesonBox x r) ≤ carlesonNorm ν μ * μ (ball x r) :=
  (ENNReal.div_le_iff hpos hfin).1 (div_measure_ball_le_carlesonNorm ν μ x r)

/-- The Carleson norm of the zero measure is zero. -/
@[simp]
theorem carlesonNorm_zero (μ : Measure X) : carlesonNorm (0 : Measure (X × ℝ)) μ = 0 := by
  simp [carlesonNorm_def]

/-- The Carleson norm is monotone in the measure. -/
theorem carlesonNorm_mono {ν₁ ν₂ : Measure (X × ℝ)} {μ : Measure X} (h : ν₁ ≤ ν₂) :
    carlesonNorm ν₁ μ ≤ carlesonNorm ν₂ μ :=
  carlesonNorm_le_iff.2 fun x r =>
    (ENNReal.div_le_div_right (h (carlesonBox x r)) _).trans
      (div_measure_ball_le_carlesonNorm ν₂ μ x r)

/-- The Carleson norm is subadditive. -/
theorem carlesonNorm_add_le (ν₁ ν₂ : Measure (X × ℝ)) (μ : Measure X) :
    carlesonNorm (ν₁ + ν₂) μ ≤ carlesonNorm ν₁ μ + carlesonNorm ν₂ μ := by
  refine carlesonNorm_le_iff.2 fun x r => ?_
  rw [add_apply, ENNReal.add_div]
  exact add_le_add (div_measure_ball_le_carlesonNorm ν₁ μ x r)
    (div_measure_ball_le_carlesonNorm ν₂ μ x r)

/-- Scaling a measure by `c : ℝ≥0` scales its Carleson norm by `c`. -/
@[simp]
theorem carlesonNorm_smul (c : ℝ≥0) (ν : Measure (X × ℝ)) (μ : Measure X) :
    carlesonNorm (c • ν) μ = (c : ℝ≥0∞) * carlesonNorm ν μ := by
  simp only [carlesonNorm_def, smul_apply, ENNReal.smul_def, smul_eq_mul, div_eq_mul_inv,
    mul_assoc, ENNReal.mul_iSup]

/-- A measure `ν` on `X × ℝ` is a **Carleson measure** with respect to `μ` if its Carleson
norm is finite. -/
def IsCarlesonMeasure (ν : Measure (X × ℝ)) (μ : Measure X) : Prop :=
  carlesonNorm ν μ < ∞

/-- Unfolding lemma for `TauCeti.Carleson.IsCarlesonMeasure`. -/
theorem isCarlesonMeasure_iff {ν : Measure (X × ℝ)} {μ : Measure X} :
    IsCarlesonMeasure ν μ ↔ carlesonNorm ν μ < ∞ := Iff.rfl

/-- A Carleson measure has finite Carleson norm. -/
theorem IsCarlesonMeasure.carlesonNorm_ne_top {ν : Measure (X × ℝ)} {μ : Measure X}
    (hν : IsCarlesonMeasure ν μ) : carlesonNorm ν μ ≠ ∞ :=
  hν.ne

/-- The zero measure is a Carleson measure. -/
@[simp]
theorem isCarlesonMeasure_zero (μ : Measure X) :
    IsCarlesonMeasure (0 : Measure (X × ℝ)) μ := by
  simp [IsCarlesonMeasure]

/-- A measure dominated by a Carleson measure is a Carleson measure. -/
theorem IsCarlesonMeasure.mono {ν₁ ν₂ : Measure (X × ℝ)} {μ : Measure X}
    (hν : IsCarlesonMeasure ν₂ μ) (h : ν₁ ≤ ν₂) : IsCarlesonMeasure ν₁ μ :=
  (carlesonNorm_mono h).trans_lt hν

/-- The sum of two Carleson measures is a Carleson measure. -/
theorem IsCarlesonMeasure.add {ν₁ ν₂ : Measure (X × ℝ)} {μ : Measure X}
    (h₁ : IsCarlesonMeasure ν₁ μ) (h₂ : IsCarlesonMeasure ν₂ μ) :
    IsCarlesonMeasure (ν₁ + ν₂) μ :=
  (carlesonNorm_add_le ν₁ ν₂ μ).trans_lt (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)

/-- For `c : ℝ≥0`, `c • ν` is Carleson when `ν` is. -/
theorem IsCarlesonMeasure.smul {ν : Measure (X × ℝ)} {μ : Measure X} (c : ℝ≥0)
    (hν : IsCarlesonMeasure ν μ) : IsCarlesonMeasure (c • ν) μ := by
  rw [IsCarlesonMeasure, carlesonNorm_smul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν

end CarlesonNorm

section TentAndEmbedding

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

/-- **Tent bound for Carleson measures.** On a space of homogeneous type `(X, d, μ)` with
doubling constant `D`, every measure `ν` on `X × ℝ` and every set `O ⊆ X` satisfy
`ν(T(O)) ≤ D² ‖ν‖_C μ(O)`. -/
theorem measure_tent_le_carlesonNorm_mul [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (ν : Measure (X × ℝ)) (O : Set X) :
    ν (tent O) ≤ (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ * μ O := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  -- Truncate the tent to heights `p.2 ≤ N` so that radii are bounded for Vitali's lemma.
  let T : ℕ → Set (X × ℝ) := fun N => {p ∈ tent O | p.2 ≤ (N : ℝ)}
  have hT_mono : Monotone T := fun m n hmn p hp =>
    ⟨hp.1, hp.2.trans (by exact_mod_cast hmn)⟩
  have hT_union : (⋃ N : ℕ, T N) = tent O := by
    ext p; simp only [mem_iUnion, T, mem_ofPred_eq]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => let ⟨N, hN⟩ := exists_nat_ge p.2; ⟨N, hp, hN⟩⟩
  rw [← hT_union, hT_mono.measure_iUnion]
  refine iSup_le fun N => ?_
  -- Apply Vitali's covering lemma to the balls `B(p.1, p.2)` for `p ∈ T N` with factor `τ = 2`.
  obtain ⟨u, huT, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : X × ℝ => ball p.1 p.2) (T N) Prod.snd (2 : ℝ) one_lt_two
    (fun p hp => hp.1.1.le) (N : ℝ) (fun p hp => hp.2)
    (fun p hp => ⟨p.1, mem_ball_self hp.1.1⟩)
  -- The disjoint open balls `B(q.1, q.property)` for `q ∈ u` form a countable family.
  have hucount : u.Countable := hudisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun q hq => nonempty_ball.2 (huT hq).1.1)
  have : Countable u := hucount.to_subtype
  -- Every `p ∈ T N` lies in `carlesonBox q.1 (4 * q.property)`
  -- for the Vitali representative `q ∈ u`.
  have hcover : T N ⊆ ⋃ q : u, carlesonBox q.val.1 (4 * q.val.2) := by
    intro p hp
    obtain ⟨q, hqu, hne, hrad⟩ := hucov p hp
    refine mem_iUnion.2 ⟨⟨q, hqu⟩, ?_⟩
    have hqpos : 0 < q.2 := (huT hqu).1.1
    have hdist : dist p.1 q.1 < p.2 + q.2 := dist_lt_add_of_nonempty_ball_inter_ball hne
    rw [mem_carlesonBox]
    exact ⟨by linarith, hp.1.1, by linarith⟩
  -- Sum the Carleson box bounds over the countable disjoint family `u`.
  calc ν (T N) ≤ ν (⋃ q : u, carlesonBox q.val.1 (4 * q.val.2)) := measure_mono hcover
    _ ≤ ∑' q : u, ν (carlesonBox q.val.1 (4 * q.val.2)) := measure_iUnion_le _
    _ ≤ ∑' q : u, carlesonNorm ν μ * μ (ball q.val.1 (4 * q.val.2)) := by
        refine tsum_le_tsum fun q => ?_
        have h4pos : 0 < 4 * q.val.2 := by linarith [(huT q.property).1.1]
        exact measure_carlesonBox_le_carlesonNorm_mul ν μ
          (measure_ball_pos μ q.val.1 h4pos).ne' (hD.measure_ball_ne_top q.val.1 (4 * q.val.2))
    _ ≤ ∑' q : u, carlesonNorm ν μ * ((D : ℝ≥0∞) ^ 2 * μ (ball q.val.1 q.val.2)) :=
        tsum_le_tsum fun q => by
          gcongr; have h2 : (4 : ℝ) * q.val.2 = 2 ^ 2 * q.val.2 := by ring
          rw [h2]; exact hD.measure_ball_two_pow_mul_le q.val.1 q.val.2 2
    _ = (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ * ∑' q : u, μ (ball q.val.1 q.val.2) := by
        rw [← ENNReal.tsum_mul_left]; congr 1; ext q; ring
    _ = (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ * μ (⋃ q : u, ball q.val.1 q.val.2) := by
        congr 1; symm; exact measure_iUnion
          (fun q₁ q₂ hne => hudisj q₁.property q₂.property (Subtype.coe_ne_coe.2 hne))
          (fun _ => measurableSet_ball)
    _ ≤ (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ * μ O := by
        gcongr
        exact iUnion_subset fun q => (huT q.property).1.2

/-- **Carleson's embedding theorem** (Carleson 1962). Let `(X, d, μ)` be a space of homogeneous
type with doubling constant `D`, and let `ν` be a measure on `X × ℝ` supported on the upper
half-space `{p | 0 < p.2}`. For any `F : X × ℝ → E` with `‖F ·‖ₑ` a.e. measurable,
`∫⁻ p, ‖F p‖ₑ ∂ν ≤ D² ‖ν‖_C ∫⁻ x, N F(x) ∂μ`. -/
theorem lintegral_enorm_le_carlesonNorm_mul_lintegral_nontangentialMaximal
    {E : Type*} [ENorm E] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {ν : Measure (X × ℝ)} (hν : ν {p : X × ℝ | p.2 ≤ 0} = 0)
    {F : X × ℝ → E} (hF : AEMeasurable (fun p => ‖F p‖ₑ) ν) :
    ∫⁻ p, ‖F p‖ₑ ∂ν ≤
      (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ * ∫⁻ x, nontangentialMaximal F x ∂μ := by
  rw [lintegral_eq_lintegral_measure_ofReal_le ν hF,
    lintegral_eq_lintegral_measure_ofReal_le μ (measurable_nontangentialMaximal F).aemeasurable]
  calc ∫⁻ s in Ioi (0 : ℝ), ν {p : X × ℝ | ENNReal.ofReal s ≤ ‖F p‖ₑ}
      ≤ ∫⁻ s in Ioi (0 : ℝ), (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ *
          μ {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x} := by
        refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
        have hsub : {p : X × ℝ | ENNReal.ofReal s ≤ ‖F p‖ₑ} ⊆
            tent {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x} ∪
              {p : X × ℝ | p.2 ≤ 0} := by
          intro p hp
          rcases lt_or_ge 0 p.2 with hpos | hnonpos
          · exact Or.inl ⟨hpos, ball_subset_setOf_le_nontangentialMaximal F hp⟩
          · exact Or.inr hnonpos
        calc ν {p : X × ℝ | ENNReal.ofReal s ≤ ‖F p‖ₑ}
            ≤ ν (tent {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x} ∪
                {p | p.2 ≤ 0}) := measure_mono hsub
          _ ≤ ν (tent {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x}) +
                ν {p | p.2 ≤ 0} := measure_union_le _ _
          _ = ν (tent {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x}) := by
                rw [hν, add_zero]
          _ ≤ (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ *
                μ {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x} :=
              measure_tent_le_carlesonNorm_mul hD ν _
    _ = (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ *
          ∫⁻ s in Ioi (0 : ℝ), μ {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x} := by
        have hant : Antitone fun s : ℝ =>
          μ {x : X | ENNReal.ofReal s ≤ nontangentialMaximal F x} :=
          fun _ _ h => measure_mono fun _ hx => (ENNReal.ofReal_le_ofReal h).trans hx
        rw [lintegral_const_mul _ hant.measurable]

/-- **`L^p` Carleson embedding.** For any exponent `0 ≤ r`,
`∫⁻ p, ‖F p‖ₑ ^ r ∂ν ≤ D² ‖ν‖_C ∫⁻ x, (N F(x)) ^ r ∂μ`. -/
theorem lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_nontangentialMaximal_rpow
    {E : Type*} [ENorm E] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {ν : Measure (X × ℝ)} (hν : ν {p : X × ℝ | p.2 ≤ 0} = 0)
    {F : X × ℝ → E} (hF : AEMeasurable (fun p => ‖F p‖ₑ) ν) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ p, ‖F p‖ₑ ^ r ∂ν ≤
      (D : ℝ≥0∞) ^ 2 * carlesonNorm ν μ * ∫⁻ x, nontangentialMaximal F x ^ r ∂μ := by
  have h1 := lintegral_enorm_le_carlesonNorm_mul_lintegral_nontangentialMaximal hD hν
    (F := fun p => ‖F p‖ₑ ^ r) (hF.pow_const r)
  refine h1.trans ?_
  gcongr with x
  refine nontangentialMaximal_le_iff.2 fun p hp => ?_
  simpa using ENNReal.rpow_le_rpow (enorm_le_nontangentialMaximal F hp) hr

end TentAndEmbedding

section Examples

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- The product measure `μ ⊗ δ_{t₀}` on the hyperplane `t = t₀` has Carleson norm at most
`1`. -/
theorem carlesonNorm_prod_dirac_le (t₀ : ℝ) :
    carlesonNorm (μ.prod (Measure.dirac t₀)) μ ≤ 1 := by
  refine carlesonNorm_le_iff.2 fun x r => ?_
  rw [carlesonBox_def, Measure.prod_prod]
  have hdir : Measure.dirac t₀ (Ioo 0 r) ≤ 1 := prob_le_one
  calc μ (ball x r) * Measure.dirac t₀ (Ioo 0 r) / μ (ball x r)
      ≤ μ (ball x r) * 1 / μ (ball x r) := by gcongr
    _ = μ (ball x r) / μ (ball x r) := by rw [mul_one]
    _ ≤ 1 := ENNReal.div_self_le_one

/-- On a nonempty space with an open-positive measure that is finite on balls,
`μ ⊗ δ_{t₀}` for `t₀ > 0` has Carleson norm equal to `1`. -/
theorem carlesonNorm_prod_dirac [μ.IsOpenPosMeasure]
    [Nonempty X] {t₀ : ℝ} (ht₀ : 0 < t₀) (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) :
    carlesonNorm (μ.prod (Measure.dirac t₀)) μ = 1 := by
  refine le_antisymm (carlesonNorm_prod_dirac_le t₀) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  have hmem : t₀ ∈ Ioo 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hpos : μ (ball x (t₀ + 1)) ≠ 0 := (measure_ball_pos μ x (by linarith)).ne'
  have hne : μ (ball x (t₀ + 1)) ≠ ∞ := hfin x (t₀ + 1)
  have hval : (μ.prod (Measure.dirac t₀)) (carlesonBox x (t₀ + 1)) / μ (ball x (t₀ + 1)) = 1 := by
    rw [carlesonBox_def, Measure.prod_prod, Measure.dirac_apply' _ measurableSet_Ioo,
      indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.div_self hpos hne]
  rw [← hval]
  exact div_measure_ball_le_carlesonNorm _ _ x (t₀ + 1)

/-- Lebesgue measure on the strip `X × (0, 1)` has Carleson norm at most `1`. -/
theorem carlesonNorm_prod_volume_Ioo_le :
    carlesonNorm (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))) μ ≤ 1 := by
  refine carlesonNorm_le_iff.2 fun x r => ?_
  rw [carlesonBox_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo]
  have hvol : volume (Ioo (0 : ℝ) r ∩ Ioo 0 1) ≤ 1 := by
    calc volume (Ioo (0 : ℝ) r ∩ Ioo 0 1) ≤ volume (Ioo (0 : ℝ) 1) :=
          measure_mono inter_subset_right
      _ = 1 := by simp [Real.volume_Ioo]
  calc μ (ball x r) * volume (Ioo 0 r ∩ Ioo 0 1) / μ (ball x r)
      ≤ μ (ball x r) * 1 / μ (ball x r) := by gcongr
    _ = μ (ball x r) / μ (ball x r) := by rw [mul_one]
    _ ≤ 1 := ENNReal.div_self_le_one

end Examples

end TauCeti.Carleson
