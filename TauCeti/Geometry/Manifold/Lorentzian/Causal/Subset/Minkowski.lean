/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Subset.TimeFunction
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Inextendible.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Graph
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Minkowski

/-!
# Domains of dependence in Minkowski space and in a half-space

Let initial data be given on a set `A ⊆ E`, placed in the slice `{t = 0}` of Minkowski space `ℝ × E`
with the time orientation `[∂_t]`. The future domain of dependence of `{0} × A` consists of the
points `(t, x)` with `t ≥ 0` such that the closed ball of radius `t` about `x` is contained in `A`.
It is the same in all of Minkowski space and in the closed half-space `{t ≥ 0}`, for different
reasons: in Minkowski space the past-inextendible causal curves run down to `t = -∞` and cross the
slice, and in the half-space they start on the slice, one-point curves included.

The time orientation enters through any timelike vector field `T` representing it; the future causal
curves do not depend on the choice.

## Main results

In the namespace `TauCeti.Manifold`:

* `isTimeFunction_fst_of_mk_eq_minkowskiTimeOrientation`: the time coordinate is a time function on
  every subset of Minkowski space.
* `exists_isLeast_of_isPastInextendibleIn_minkowski`: past-inextendible future causal curves in the
  half-space `{t ≥ 0}` start on the slice `{t = 0}`.
* `futureDomainOfDependenceIn_univ_zero_prod_minkowski` and
  `futureDomainOfDependenceIn_halfSpace_zero_prod_minkowski`: the future domain of dependence of
  `{0} × A` in Minkowski space and in the half-space `{t ≥ 0}`.
-/

public section

open Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric TimeOrientedLorentzianFieldOn
open LorentzianMetric.TimeOrientation hiding IsFutureCausal IsFutureTimelike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {T : (minkowskiMetric E k).TimelikeVectorField} {D : Set (ℝ × E)} {γ : ℝ → ℝ × E}
  {J : Set ℝ} {b : ℝ}

/-- **The time coordinate is a time function** on every subset of Minkowski space. -/
theorem isTimeFunction_fst_of_mk_eq_minkowskiTimeOrientation
    (hT : mk T = minkowskiTimeOrientation E k) :
    (ofTimelikeVectorField T D).IsTimeFunction Prod.fst where
  continuousOn := continuous_fst.continuousOn
  strictMonoOn_comp γ J hγ a ha b hb hab := by
    have h := (isFutureCausalCurveIn_ofTimelikeVectorField_iff.1 hγ).2.2
    rw [hT, isFutureCausalCurveOn_iff] at h
    exact fst_lt_fst_of_isFutureCausalCurve_minkowskiTimeOrientation (h a ha b hb hab)

/-- A line `s ↦ p + s • v` with values in `D` on an interval `J` is a future causal curve in `D` if
`v = (t, x)` is nonzero and satisfies `‖x‖ ≤ t`. -/
theorem isFutureCausalCurveIn_add_smul_minkowski (hT : mk T = minkowskiTimeOrientation E k)
    (hJ : J.OrdConnected) {p v : ℝ × E} (hv : ‖v.2‖ ≤ v.1) (hv₀ : v ≠ 0)
    (hD : ∀ s ∈ J, p + s • v ∈ D) :
    (ofTimelikeVectorField T D).IsFutureCausalCurveIn (fun s ↦ p + s • v) J := by
  rw [isFutureCausalCurveIn_ofTimelikeVectorField_iff, hT, isFutureCausalCurveOn_iff]
  exact ⟨hJ, hD, fun _ _ _ _ hcd ↦
    (isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff hcd p v).2 ⟨hv, hv₀⟩⟩

/-- **Past-inextendible curves in the half-space `{t ≥ 0}` start on the initial slice.** The
parameter interval of a past-inextendible future causal curve in the half-space `{t ≥ 0}` of
Minkowski space has a least element, and the time coordinate vanishes there. -/
theorem exists_isLeast_of_isPastInextendibleIn_minkowski
    (hT : mk T = minkowskiTimeOrientation E k)
    (hγ : (ofTimelikeVectorField T {p : ℝ × E | 0 ≤ p.1}).IsFutureCausalCurveIn γ J)
    (hinext : (ofTimelikeVectorField T {p : ℝ × E | 0 ≤ p.1}).IsPastInextendibleIn γ J) :
    ∃ a, IsLeast J a ∧ (γ a).1 = 0 := by
  have hγ' := (isFutureCausalCurveIn_ofTimelikeVectorField_iff.1 hγ).2.2
  rw [hT] at hγ'
  by_cases hleast : ∃ a, IsLeast J a
  · obtain ⟨a, ha⟩ := hleast
    refine ⟨a, ha, le_antisymm (not_lt.1 fun hpos ↦ ?_) (hγ.mapsTo ha.1)⟩
    -- Otherwise the vertical segment from the initial slice up to `γ a` extends the curve.
    refine hinext.not_exists_of_isLeast a ha ((exists_isFutureCausalCurveIn_Icc_iff 0 a).1
      ⟨fun s ↦ γ a + s • (1, 0), -(γ a).1, neg_lt_zero.2 hpos,
        isFutureCausalCurveIn_add_smul_minkowski hT ordConnected_Icc (by simp) (by simp)
          fun s hs ↦ ?_, by simp⟩)
    simpa [← neg_le_iff_add_nonneg'] using hs.1
  · -- The time coordinate is bounded below, so the curve has a past endpoint, in the half-space.
    have hbdd : BddBelow ((fun s ↦ (γ s).1) '' J) :=
      ⟨0, forall_mem_image.2 fun _ hs ↦ hγ.mapsTo hs⟩
    obtain ⟨p, hp⟩ : ∃ p, HasPastEndpoint γ J p := by
      rw [← not_not (a := ∃ p, _), ← isPastInextendible_iff,
        isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation hγ']
      exact not_not.2 hbdd
    have hJ : J.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      exact hinext.not_hasPastEndpoint hleast (0, 0) (mem_ofPred_eq.to_iff.2 le_rfl)
        (hasPastEndpoint_empty γ _)
    have := hJ.to_subtype
    exact (hinext.not_hasPastEndpoint hleast p ((isClosed_le continuous_const continuous_fst)
      |>.mem_of_tendsto (hasPastEndpoint_iff.1 hp) (.of_forall fun s ↦ hγ.mapsTo s.property))
        hp).elim

/-- Past-inextendible future causal curves in Minkowski space take every time up to that of any of
their points. -/
theorem exists_fst_eq_of_isPastInextendibleIn_minkowski
    (hT : mk T = minkowskiTimeOrientation E k)
    (hγ : (ofTimelikeVectorField T univ).IsFutureCausalCurveIn γ J)
    (hinext : (ofTimelikeVectorField T univ).IsPastInextendibleIn γ J) (hb : b ∈ J) {c : ℝ}
    (hc : c ≤ (γ b).1) : ∃ s ∈ J, (γ s).1 = c := by
  have hγ' := (isFutureCausalCurveIn_ofTimelikeVectorField_iff.1 hγ).2.2
  rw [hT] at hγ'
  rw [isPastInextendibleIn_univ_iff,
    isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation hγ',
    not_bddBelow_iff] at hinext
  obtain ⟨_, ⟨s, hs, rfl⟩, hsc⟩ := hinext c
  exact (hγ.ordConnected.isPreconnected.image _
    (continuous_fst.comp_continuousOn hγ.continuousOn)).ordConnected.out
      (mem_image_of_mem _ hs) (mem_image_of_mem _ hb) ⟨hsc.le, hc⟩

/-- If a future causal curve in Minkowski space passes through the slice `{t = 0}` and ends at `p`,
it passes through `{0} × A` for every `A` containing the closed ball of radius `p.1` about `p.2`. -/
private theorem mem_zero_prod_of_closedBall_subset (hT : mk T = minkowskiTimeOrientation E k)
    (hγ : (ofTimelikeVectorField T D).IsFutureCausalCurveIn γ J) (hb : IsGreatest J b) {s : ℝ}
    (hs : s ∈ J) (hs₀ : (γ s).1 = 0) {A : Set E} (hA : closedBall (γ b).2 (γ b).1 ⊆ A) :
    γ s ∈ ({0} ×ˢ A : Set (ℝ × E)) := by
  have hγ' := (isFutureCausalCurveIn_ofTimelikeVectorField_iff.1 hγ).2.2
  rw [hT] at hγ'
  have hle := norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation hγ' hs hb.1
    (hb.2 hs)
  rw [hs₀, sub_zero, ← dist_eq_norm] at hle
  exact ⟨hs₀, hA (mem_closedBall'.2 hle)⟩

omit [FiniteDimensional ℝ E] in
/-- Every point `(0, y)` with `dist x y ≤ t` is joined to `(t, x)` by a line `s ↦ (0, y) + s • v`
whose direction `v` is future-directed causal with time component `1`. -/
private theorem exists_direction {t : ℝ} {x y : E} (h : dist x y ≤ t) :
    ∃ v : ℝ × E, v.1 = 1 ∧ ‖v.2‖ ≤ v.1 ∧ v ≠ 0 ∧ ((0 : ℝ), y) + t • v = (t, x) := by
  have ht : 0 ≤ t := dist_nonneg.trans h
  refine ⟨(1, t⁻¹ • (x - y)), rfl, ?_, by simp, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg ht, ← dist_eq_norm]
    exact inv_mul_le_one_of_le₀ h ht
  · rcases ht.eq_or_lt with rfl | ht
    · simp [dist_le_zero.1 h]
    · simp [smul_smul, ht.ne']

/-- **Domains of dependence in Minkowski space.** In Minkowski space the future domain of dependence
of `{0} × A` consists of the points `(t, x)` with `t ≥ 0` such that `A` contains the closed ball of
radius `t` about `x`. -/
theorem futureDomainOfDependenceIn_univ_zero_prod_minkowski
    (hT : mk T = minkowskiTimeOrientation E k) (A : Set E) :
    (ofTimelikeVectorField T univ).futureDomainOfDependenceIn ({0} ×ˢ A) =
      {p | 0 ≤ p.1 ∧ closedBall p.2 p.1 ⊆ A} := by
  -- A line with future-directed causal direction is past-inextendible on `(-∞, t]`.
  have hline {p q v : ℝ × E} {t : ℝ} (hp : p ∈
      (ofTimelikeVectorField T univ).futureDomainOfDependenceIn ({0} ×ˢ A)) (hv₁ : v.1 = 1)
      (hv : ‖v.2‖ ≤ v.1) (hv₀ : v ≠ 0) (hpq : q + t • v = p) :
      ∃ s ≤ t, q + s • v ∈ ({0} ×ˢ A : Set (ℝ × E)) := by
    have hcurve := isFutureCausalCurveIn_add_smul_minkowski (D := univ) hT
      (ordConnected_Iic (a := t)) (p := q) hv hv₀ fun _ _ ↦ mem_univ _
    have hcurve' := (isFutureCausalCurveIn_ofTimelikeVectorField_iff.1 hcurve).2.2
    rw [hT] at hcurve'
    refine (mem_futureDomainOfDependenceIn_iff.1 hp).2 _ _ t isGreatest_Iic hpq hcurve ?_
    rw [isPastInextendibleIn_univ_iff,
      isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation hcurve',
      not_bddBelow_iff]
    refine fun c ↦ ⟨_, mem_image_of_mem _ (mem_Iic.2 (min_le_left t (c - q.1 - 1))), ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, hv₁, smul_eq_mul, mul_one]
    linarith [min_le_right t (c - q.1 - 1)]
  ext p
  refine ⟨fun hp ↦ ?_, fun ⟨hp₀, hpA⟩ ↦ mem_futureDomainOfDependenceIn_iff.2
    ⟨mem_univ p, fun γ J b hb hγb hγ hinext ↦ ?_⟩⟩
  · have hp₀ : 0 ≤ p.1 := by
      obtain ⟨s, hs, hsA⟩ := hline (q := p) (v := (1, 0)) (t := 0) hp rfl (by simp) (by simp)
        (by simp)
      have hsum : p.1 + s = 0 := by simpa using hsA.1
      linarith
    refine ⟨hp₀, fun y hy ↦ ?_⟩
    obtain ⟨v, hv₁, hv, hv₀, hvp⟩ := exists_direction (mem_closedBall'.1 hy)
    obtain ⟨s, -, hs⟩ := hline hp hv₁ hv hv₀ hvp
    obtain rfl : s = 0 := by simpa [hv₁] using hs.1
    simpa using hs.2
  · subst hγb
    obtain ⟨s, hs, hs₀⟩ :=
      exists_fst_eq_of_isPastInextendibleIn_minkowski hT hγ hinext hb.1 hp₀
    exact ⟨s, hs, mem_zero_prod_of_closedBall_subset hT hγ hb hs hs₀ hpA⟩

/-- **Domains of dependence in a half-space of Minkowski space.** In the half-space `{t ≥ 0}`, the
future domain of dependence of `{0} × A` consists of the points `(t, x)` with `t ≥ 0` such that `A`
contains the closed ball of radius `t` about `x`. -/
theorem futureDomainOfDependenceIn_halfSpace_zero_prod_minkowski
    (hT : mk T = minkowskiTimeOrientation E k) (A : Set E) :
    (ofTimelikeVectorField T {p : ℝ × E | 0 ≤ p.1}).futureDomainOfDependenceIn ({0} ×ˢ A) =
      {p | 0 ≤ p.1 ∧ closedBall p.2 p.1 ⊆ A} := by
  ext p
  refine ⟨fun hp ↦ ?_, fun ⟨hp₀, hpA⟩ ↦ mem_futureDomainOfDependenceIn_iff.2
    ⟨hp₀, fun γ J b hb hγb hγ hinext ↦ ?_⟩⟩
  · have hp₀ : 0 ≤ p.1 := futureDomainOfDependenceIn_subset hp
    refine ⟨hp₀, fun y hy ↦ ?_⟩
    obtain ⟨v, hv₁, hv, hv₀, hvp⟩ := exists_direction (mem_closedBall'.1 hy)
    -- The segment from `(0, y)` to `p` meets the initial slice only at `(0, y)`.
    obtain ⟨s, -, hs⟩ := (mem_futureDomainOfDependenceIn_iff.1 hp).2
      (fun s ↦ ((0 : ℝ), y) + s • v) (Icc 0 p.1) p.1 (isGreatest_Icc hp₀) hvp
      (isFutureCausalCurveIn_add_smul_minkowski hT ordConnected_Icc hv hv₀ fun s hs ↦ by
        simpa [hv₁] using hs.1)
      ((isTimeFunction_fst_of_mk_eq_minkowskiTimeOrientation hT).isPastInextendibleIn
        (isLeast_Icc hp₀) fun q hq ↦ by simpa using hq)
    obtain rfl : s = 0 := by simpa [hv₁] using hs.1
    simpa using hs.2
  · subst hγb
    obtain ⟨a, ha, ha₀⟩ := exists_isLeast_of_isPastInextendibleIn_minkowski hT hγ hinext
    exact ⟨a, ha.1, mem_zero_prod_of_closedBall_subset hT hγ hb ha.1 ha₀ hpA⟩

end TauCeti.Manifold
