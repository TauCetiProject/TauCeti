/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometricCircleMethod.PrescribedGerm
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Shrinking phase and the escaping Fermat loop

Following Browning–Sawin (*A geometric version of the circle method*, §7), we construct the
shrinking-phase transition and the explicit based loop `fermatEscapingLoop` in the compact-open
prescribed-germ space `Hco` for the cubic Fermat hypersurface in `ℂ⁴⁰`.

## Main definitions and results

* `TauCeti.shrinkingClamp`, `TauCeti.shrinkingPhase`, `TauCeti.shrinkingPhaseLoop`: the
  piecewise-linear phase transition `σ(s, r) = exp(2πi max(0, min(1, (s - r) / r)))`, which is
  jointly continuous for `r ≠ 0`, equals `1` for `r → 0⁺` at each fixed `s`, equals `-1` at
  `s = 3r / 2`, and has circle degree `+1` (`TauCeti.degree_shrinkingPhaseLoop`).
* `TauCeti.fermatCubic`, `TauCeti.fermatCubicClosure`, `TauCeti.fermatLeadingVector`,
  `TauCeti.fermatRefMap`: the affine cubic Fermat hypersurface in `ℂ⁴⁰`, its projective closure,
  the leading vector `(1, ζ, 0, …, 0)`, and the polynomial reference basepoint in `Hco`.
* `TauCeti.escapingRadius`, `TauCeti.escapingCoeff`, `TauCeti.fermatEscapingLoop`: a based loop in
  `Hco` at `fermatRefMap` with an escaping phase transition `a_s(T) = T^d σ(s, 1 / (4 (1 + ‖T‖)))`.

## References

* T. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. **191**
  (2020), 893–948, §7, (7.1) and Lemma 7.2.
-/

public section

open Asymptotics Filter Set Topology
open scoped LinearAlgebra.Projectivization unitInterval

namespace TauCeti

/-! ### Shrinking phase -/

/-- The clamped piecewise-linear transition `max(0, min(1, (s - r) / r))` on `(s, r)`. -/
noncomputable def shrinkingClamp (s r : ℝ) : ℝ :=
  max 0 (min 1 ((s - r) / r))

/-- The shrinking-phase circle map `σ(s, r) = exp(2πi * shrinkingClamp s r)`. -/
noncomputable def shrinkingPhase (s r : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * shrinkingClamp s r)

theorem shrinkingClamp_eq_zero_of_le {s r : ℝ} (hr : 0 < r) (hsr : s ≤ r) :
    shrinkingClamp s r = 0 := by
  have hle : (s - r) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsr) hr.le
  simp [shrinkingClamp, min_eq_right (hle.trans zero_le_one), hle]

theorem shrinkingClamp_eq_one_of_two_mul_le {s r : ℝ} (hr : 0 < r) (hsr : 2 * r ≤ s) :
    shrinkingClamp s r = 1 := by
  have hge : 1 ≤ (s - r) / r := (one_le_div hr).2 (by linarith)
  simp [shrinkingClamp, min_eq_left hge]

theorem shrinkingClamp_zero (r : ℝ) : shrinkingClamp 0 r = 0 := by
  have hle : -r / r ≤ 0 := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [neg_div, div_self hr]
      norm_num
  rw [shrinkingClamp, zero_sub, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

theorem shrinkingClamp_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    shrinkingClamp 1 r = 1 :=
  shrinkingClamp_eq_one_of_two_mul_le hr (by linarith)

theorem shrinkingClamp_midpoint {r : ℝ} (hr : r ≠ 0) :
    shrinkingClamp (3 * r / 2) r = 1 / 2 := by
  have hdiv : (3 * r / 2 - r) / r = 1 / 2 := by
    field_simp [hr]
    ring
  rw [shrinkingClamp, hdiv]
  norm_num

@[simp]
theorem shrinkingPhase_eq_one_of_le {s r : ℝ} (hr : 0 < r) (hsr : s ≤ r) :
    shrinkingPhase s r = 1 := by
  simp [shrinkingPhase, shrinkingClamp_eq_zero_of_le hr hsr]

@[simp]
theorem shrinkingPhase_eq_one_of_two_mul_le {s r : ℝ} (hr : 0 < r) (hsr : 2 * r ≤ s) :
    shrinkingPhase s r = 1 := by
  simp [shrinkingPhase, shrinkingClamp_eq_one_of_two_mul_le hr hsr]

@[simp]
theorem shrinkingPhase_zero (r : ℝ) : shrinkingPhase 0 r = 1 := by
  simp [shrinkingPhase, shrinkingClamp_zero r]

theorem shrinkingPhase_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    shrinkingPhase 1 r = 1 :=
  shrinkingPhase_eq_one_of_two_mul_le hr (by linarith)

@[simp]
theorem shrinkingPhase_midpoint {r : ℝ} (hr : r ≠ 0) :
    shrinkingPhase (3 * r / 2) r = -1 := by
  rw [shrinkingPhase, shrinkingClamp_midpoint hr]
  have hmul : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [hmul]
  exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

theorem continuousOn_shrinkingClamp :
    ContinuousOn (fun p : ℝ × ℝ ↦ shrinkingClamp p.1 p.2) {p : ℝ × ℝ | p.2 ≠ 0} := by
  have hquot : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) / p.2) {p : ℝ × ℝ | p.2 ≠ 0} :=
    (continuous_fst.sub continuous_snd).continuousOn.div continuous_snd.continuousOn
      fun _ hp ↦ hp
  have hclamp : Continuous fun t : ℝ ↦ max (0 : ℝ) (min 1 t) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hclamp.continuousOn.comp hquot (Set.mapsTo_univ _ _)

theorem continuousOn_shrinkingPhase :
    ContinuousOn (fun p : ℝ × ℝ ↦ shrinkingPhase p.1 p.2) {p : ℝ × ℝ | p.2 ≠ 0} :=
  (by fun_prop : Continuous Circle.exp).continuousOn.comp
    (continuousOn_const.mul continuousOn_shrinkingClamp) (Set.mapsTo_univ _ _)

/-- For each fixed parameter `s ∈ I`, `shrinkingPhase s r = 1` for all sufficiently small `r > 0`,
even though no single threshold works uniformly in `s`. -/
theorem eventually_shrinkingPhase_eq_one (s : I) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), shrinkingPhase s.val r = 1 := by
  rcases s.property.1.eq_or_lt with hs0 | hspos
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact shrinkingPhase_eq_one_of_le hr (by linarith [hr.out])
  · have hmem : Set.Ioo (0 : ℝ) (s.val / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with r hr
    exact shrinkingPhase_eq_one_of_two_mul_le hr.1 (by linarith [hr.2])

/-- For `0 < r ≤ 1 / 2`, the shrinking phase on `[0, 1]` is a based loop at `1 : Circle`. -/
noncomputable def shrinkingPhaseLoop (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    Path (1 : Circle) 1 where
  toFun s := shrinkingPhase s.val r
  continuous_toFun := by
    have hc : Continuous fun s : I ↦ (s.val, r) := continuous_subtypeVal.prodMk continuous_const
    exact continuousOn_shrinkingPhase.comp_continuous hc fun _ ↦ hr.ne'
  source' := shrinkingPhase_zero r
  target' := shrinkingPhase_one hr hr1

@[simp]
theorem shrinkingPhaseLoop_apply (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) (s : I) :
    shrinkingPhaseLoop r hr hr1 s = shrinkingPhase s.val r :=
  (rfl)

/-- For any `0 < r ≤ 1 / 2`, the shrinking-phase loop has circle degree `+1`. -/
@[simp]
theorem degree_shrinkingPhaseLoop (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    Circle.degree (shrinkingPhaseLoop r hr hr1) = 1 := by
  let θ : I → ℝ := fun s ↦ 2 * Real.pi * shrinkingClamp s.val r
  have hθ : Continuous θ := by
    have hc : Continuous fun s : I ↦ (s.val, r) := continuous_subtypeVal.prodMk continuous_const
    exact continuous_const.mul (continuousOn_shrinkingClamp.comp_continuous hc fun _ ↦ hr.ne')
  refine Circle.degree_eq_of_sub_eq (shrinkingPhaseLoop r hr hr1) hθ (fun _ ↦ rfl) (n := 1) ?_
  simp [θ, shrinkingClamp_zero r, shrinkingClamp_one hr hr1]

/-! ### The cubic Fermat hypersurface and its polynomial reference map -/

/-- The affine cubic Fermat hypersurface `∑_{j=1}^{40} x_j³ = 1` in `ℂ⁴⁰`. -/
def fermatCubic : Set (Fin 40 → ℂ) :=
  {y | ∑ i, y i ^ 3 = 1}

/-- The projective closure `∑_{j=1}^{40} x_j³ = x₀³` of `fermatCubic` in `ℙ⁴⁰(ℂ)`, with
homogenizing coordinate `x₀`. -/
noncomputable def fermatCubicClosure : Set (Projectivization ℂ (Fin 41 → ℂ)) :=
  {p | ∑ i : Fin 40, p.rep i.succ ^ 3 = p.rep 0 ^ 3}

/-- The leading vector `(1, ζ, 0, …, 0)` of the Fermat reference map. -/
noncomputable def fermatLeadingVector (ζ : ℂ) : Fin 40 → ℂ :=
  Pi.single 0 1 + Pi.single 1 ζ

@[simp]
theorem mk_mem_fermatCubicClosure_iff (v : Fin 41 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ fermatCubicClosure ↔
      ∑ i : Fin 40, v i.succ ^ 3 = v 0 ^ 3 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have ha0 : (a : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 a.ne_zero
  simp only [fermatCubicClosure, Set.mem_ofPred_eq, ← ha, Pi.smul_apply, Units.smul_def,
    smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_right_inj' ha0

@[simp]
theorem fermatLeadingVector_apply_zero (ζ : ℂ) : fermatLeadingVector ζ 0 = 1 := by
  simp [fermatLeadingVector]

@[simp]
theorem fermatLeadingVector_apply_one (ζ : ℂ) : fermatLeadingVector ζ 1 = ζ := by
  simp [fermatLeadingVector]

theorem fermatLeadingVector_apply_of_two_le (ζ : ℂ) {j : Fin 40} (hj : 2 ≤ j.val) :
    fermatLeadingVector ζ j = 0 := by
  have hj0 : j ≠ 0 := by intro h; subst h; omega
  have hj1 : j ≠ 1 := by intro h; subst h; omega
  simp [fermatLeadingVector, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]

theorem fermatLeadingVector_ne_zero (ζ : ℂ) : fermatLeadingVector ζ ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

private lemma sum_cube_fin40_of_eq_zero {f : Fin 40 → ℂ} (hf : ∀ i : Fin 40, 2 < i.val → f i = 0) :
    ∑ i : Fin 40, f i ^ 3 = f 0 ^ 3 + f 1 ^ 3 + f 2 ^ 3 := by
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 40)), i ∉ ({0, 1, 2} : Finset (Fin 40)) →
      f i ^ 3 = 0 := by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi2 : 2 < i.val := by omega
    simp [hf i hi2]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (Fin 40))) hsub]
  have h01 : (0 : Fin 40) ∉ ({1, 2} : Finset (Fin 40)) := by decide
  have h12 : (1 : Fin 40) ∉ ({2} : Finset (Fin 40)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]

private def fermatRefCoeffs (d : ℕ) : Fin d × Fin 40 → ℂ :=
  fun p ↦ if p.1.val = 0 ∧ p.2 = 2 then 1 else 0

private lemma fixedLeadingProjVector_fermatRefCoeffs (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d)
    (u : Fin 2 → ℂ) :
    fixedLeadingProjVector d (fermatLeadingVector ζ) (fermatRefCoeffs d) u =
      Fin.cons (u 1 ^ d) fun j : Fin 40 ↦
        if j = 0 then u 0 ^ d
        else if j = 1 then ζ * u 0 ^ d
        else if j = 2 then u 1 ^ d
        else 0 := by
  ext k
  refine Fin.cases (by simp) (fun j ↦ ?_) k
  rw [fixedLeadingProjVector_succ, Fin.cons_succ]
  have hsum :
      (∑ i : Fin d, fermatRefCoeffs d (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)) =
        if j = 2 then u 1 ^ d else 0 := by
    by_cases hj2 : j = 2
    · subst hj2
      let i₀ : Fin d := ⟨0, hd⟩
      have hsingle :
          (∑ i : Fin d, fermatRefCoeffs d (i, 2) * u 0 ^ i.val * u 1 ^ (d - i.val)) =
            fermatRefCoeffs d (i₀, 2) * u 0 ^ i₀.val * u 1 ^ (d - i₀.val) := by
        refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)
        have hi0 : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        simp [fermatRefCoeffs, hi0]
      rw [hsingle]
      simp [fermatRefCoeffs, i₀]
    · rw [ite_eq_right (fun h ↦ (hj2 h).elim)]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [fermatRefCoeffs, hj2]
  rw [hsum]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj1 : j = 1
    · subst hj1; simp
    · by_cases hj2 : j = 2
      · subst hj2; simp [fermatLeadingVector_apply_of_two_le]
      · have hjle : 2 ≤ j.val := by omega
        simp [hj0, hj1, hj2, fermatLeadingVector_apply_of_two_le _ hjle]

private lemma fixedLeadingProjMap_fermatRef_mem_fermatCubicClosure (ζ : ℂ) (hζ : ζ ^ 3 = -1)
    (d : ℕ) (hd : 1 ≤ d) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    fixedLeadingProjMap d (fermatLeadingVector_ne_zero ζ) (fermatRefCoeffs d) p ∈
      fermatCubicClosure := by
  induction p using Projectivization.ind with | h u hu =>
  rw [fixedLeadingProjMap_mk, mk_mem_fermatCubicClosure_iff,
    fixedLeadingProjVector_fermatRefCoeffs ζ d hd u]
  let f : Fin 40 → ℂ := fun i ↦
    if i = 0 then u 0 ^ d else if i = 1 then ζ * u 0 ^ d else if i = 2 then u 1 ^ d else 0
  have hsum := sum_cube_fin40_of_eq_zero (f := f) fun i hi ↦ by
    have h0 : i ≠ 0 := fun h ↦ by subst h; omega
    have h1 : i ≠ 1 := fun h ↦ by subst h; omega
    have h2 : i ≠ 2 := fun h ↦ by subst h; omega
    simp [f, h0, h1, h2]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change ∑ i : Fin 40, f i ^ 3 = (u 1 ^ d) ^ 3
  rw [hsum]
  simp only [f, ite_true, Fin.reduceEq, ite_false]
  linear_combination (u 0 ^ d) ^ 3 * hζ

/-- The polynomial Fermat reference map `T ↦ [1 : T^d : ζ T^d : 1 : 0 : … : 0]` as a basepoint
of `Hco fermatCubicClosure d (fermatLeadingVector ζ)`. -/
noncomputable def fermatRefMap (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    Hco fermatCubicClosure d (fermatLeadingVector ζ) :=
  fixedLeadingPolyInclusion d (fermatLeadingVector_ne_zero ζ) fermatCubicClosure
    ⟨fermatRefCoeffs d, fixedLeadingProjMap_fermatRef_mem_fermatCubicClosure ζ hζ d hd⟩

@[simp]
theorem fermatRefMap_affineParam_one (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) (T : ℂ) :
    ((fermatRefMap ζ hζ d hd).val (ProjectiveLine.affineParam 1 T)).val =
      Projectivization.mk ℂ
        (Fin.cons (α := fun _ ↦ ℂ) 1 fun j : Fin 40 ↦
          if j = 0 then T ^ d else if j = 1 then ζ * T ^ d else if j = 2 then 1 else 0)
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inl one_ne_zero)) := by
  rw [fermatRefMap, fixedLeadingPolyInclusion_apply, ProjectiveLine.affineParam_eq,
    fixedLeadingProjMap_mk]
  refine Projectivization.mk_eq_mk_of_eq ?_
  rw [fixedLeadingProjVector_fermatRefCoeffs ζ d hd]
  simp

/-! ### Continuous loop with an escaping phase transition -/

/-- The shrinking radius `r(T) = 1 / (4 (1 + ‖T‖))` attached to `T : ℂ`. -/
noncomputable def escapingRadius (T : ℂ) : ℝ :=
  1 / (4 * (1 + ‖T‖))

theorem escapingRadius_pos (T : ℂ) : 0 < escapingRadius T := by
  unfold escapingRadius
  positivity

theorem escapingRadius_le (T : ℂ) : escapingRadius T ≤ 1 / 4 := by
  unfold escapingRadius
  have h1 : (4 : ℝ) ≤ 4 * (1 + ‖T‖) := by linarith [norm_nonneg T]
  exact one_div_le_one_div_of_le (by positivity) h1

/-- The phase-twisted coordinate `a_s(T) = T ^ d * σ(s, r(T))`. -/
noncomputable def escapingCoeff (d : ℕ) (s : I) (T : ℂ) : ℂ :=
  T ^ d * (shrinkingPhase s.val (escapingRadius T) : ℂ)

theorem escapingCoeff_def (d : ℕ) (s : I) (T : ℂ) :
    escapingCoeff d s T = T ^ d * (shrinkingPhase s.val (escapingRadius T) : ℂ) := by
  unfold escapingCoeff
  rfl

private noncomputable def escapingTuple (ζ : ℂ) (d : ℕ) (s : I) (T : ℂ) : Fin 40 → ℂ :=
  fun j ↦
    if j = 0 then escapingCoeff d s T
    else if j = 1 then ζ * escapingCoeff d s T
    else if j = 2 then 1
    else 0

private lemma escapingTuple_def (ζ : ℂ) (d : ℕ) (s : I) (T : ℂ) :
    escapingTuple ζ d s T = fun j ↦
      if j = 0 then escapingCoeff d s T
      else if j = 1 then ζ * escapingCoeff d s T
      else if j = 2 then 1
      else 0 :=
  rfl

private noncomputable def escapingPhaseAtInv (s : I) (z : ℂ) : ℂ :=
  if z = 0 then 1 else (shrinkingPhase s.val (escapingRadius z⁻¹) : ℂ)

private lemma norm_escapingPhaseAtInv (s : I) (z : ℂ) : ‖escapingPhaseAtInv s z‖ = 1 := by
  by_cases hz : z = 0
  · simp [escapingPhaseAtInv, hz]
  · simp [escapingPhaseAtInv, hz, Circle.norm_coe]

private noncomputable def escapingNearInfVec (ζ : ℂ) (d : ℕ) (s : I) (z : ℂ) : Fin 41 → ℂ :=
  Fin.cons (z ^ d * (escapingPhaseAtInv s z)⁻¹) fun j : Fin 40 ↦
    if j = 0 then 1
    else if j = 1 then ζ
    else if j = 2 then z ^ d * (escapingPhaseAtInv s z)⁻¹
    else 0

private lemma escapingNearInfVec_zero (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) (s : I) :
    escapingNearInfVec ζ d s 0 = Fin.cons 0 (fermatLeadingVector ζ) := by
  ext k
  refine Fin.cases (by simp [escapingNearInfVec, zero_pow (by omega : d ≠ 0)]) (fun j ↦ ?_) k
  simp only [escapingNearInfVec, Fin.cons_succ]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj1 : j = 1
    · subst hj1; simp
    · by_cases hj2 : j = 2
      · subst hj2; simp [fermatLeadingVector_apply_of_two_le, zero_pow (by omega : d ≠ 0)]
      · have hjle : 2 ≤ j.val := by omega
        simp [hj0, hj1, hj2, fermatLeadingVector_apply_of_two_le _ hjle]

private lemma escapingNearInfVec_ne_zero (ζ : ℂ) (d : ℕ) (s : I) (z : ℂ) :
    escapingNearInfVec ζ d s z ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [escapingNearInfVec] at this

open Classical in
private noncomputable def fermatEscapingRaw (ζ : ℂ) (d : ℕ) (s : I) :
    Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin 41 → ℂ) :=
  fun p ↦
    if h : p = ProjectiveLine.affineParam 0 0 then
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 0 (fermatLeadingVector ζ))
        (by
          simpa [Matrix.vecCons] using
            Matrix.cons_ne_zero_iff.2 (Or.inr (fermatLeadingVector_ne_zero ζ)))
    else
      let T := Classical.choose
        ((ProjectiveLine.eq_affineParam_zero_or_exists_affineParam
          (by decide : (1 : Fin 2) ≠ 0) p).resolve_left h)
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 1 (escapingTuple ζ d s T))
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inl one_ne_zero))

private lemma fermatEscapingRaw_affineParam_zero_zero (ζ : ℂ) (d : ℕ) (s : I) :
    fermatEscapingRaw ζ d s (ProjectiveLine.affineParam 0 0) =
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 0 (fermatLeadingVector ζ))
        (by
          simpa [Matrix.vecCons] using
            Matrix.cons_ne_zero_iff.2 (Or.inr (fermatLeadingVector_ne_zero ζ))) :=
  dite_eq_left rfl

private lemma fermatEscapingRaw_affineParam_one (ζ : ℂ) (d : ℕ) (s : I) (T : ℂ) :
    fermatEscapingRaw ζ d s (ProjectiveLine.affineParam 1 T) =
      Projectivization.mk ℂ (Fin.cons (α := fun _ ↦ ℂ) 1 (escapingTuple ζ d s T))
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inl one_ne_zero)) := by
  have hne : ProjectiveLine.affineParam 1 T ≠ ProjectiveLine.affineParam 0 0 :=
    ProjectiveLine.affineParam_ne_affineParam_zero (by decide) T
  rw [fermatEscapingRaw, dite_eq_right hne]
  have hT : Classical.choose
      ((ProjectiveLine.eq_affineParam_zero_or_exists_affineParam
        (by decide : (1 : Fin 2) ≠ 0) (ProjectiveLine.affineParam 1 T)).resolve_left hne) = T :=
    ProjectiveLine.affineParam_injective 1 (Classical.choose_spec
      ((ProjectiveLine.eq_affineParam_zero_or_exists_affineParam
        (by decide : (1 : Fin 2) ≠ 0) (ProjectiveLine.affineParam 1 T)).resolve_left hne)).symm
  refine Projectivization.mk_eq_mk_of_eq ?_
  rw [hT]

private lemma fermatEscapingRaw_affineParam_zero (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) (s : I) (z : ℂ) :
    fermatEscapingRaw ζ d s (ProjectiveLine.affineParam 0 z) =
      Projectivization.mk ℂ (escapingNearInfVec ζ d s z)
        (escapingNearInfVec_ne_zero ζ d s z) := by
  by_cases hz : z = 0
  · subst hz
    rw [fermatEscapingRaw_affineParam_zero_zero]
    exact Projectivization.mk_eq_mk_of_eq (escapingNearInfVec_zero ζ d hd s).symm
  · -- For `z ≠ 0`, rescale `[1 : escapingTuple ... z⁻¹]` by `z ^ d * (escapingPhaseAtInv s z)⁻¹`.
    rw [ProjectiveLine.affineParam_inv (by decide : (0 : Fin 2) ≠ 1) hz,
      fermatEscapingRaw_affineParam_one, eq_comm, Projectivization.mk_eq_mk_iff']
    refine ⟨z ^ d * (escapingPhaseAtInv s z)⁻¹, ?_⟩
    have hzd : z ^ d * (z⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    have hphase :
        (escapingPhaseAtInv s z)⁻¹ * (shrinkingPhase s.val (escapingRadius z⁻¹) : ℂ) = 1 := by
      simp [escapingPhaseAtInv, hz, Circle.coe_ne_zero]
    ext k
    refine Fin.cases (by simp [escapingNearInfVec]) (fun j ↦ ?_) k
    simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, escapingNearInfVec, escapingTuple,
      escapingCoeff]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      calc (z ^ d * (escapingPhaseAtInv s z)⁻¹) *
            ((z⁻¹) ^ d * (shrinkingPhase s.val (escapingRadius z⁻¹) : ℂ))
          = (z ^ d * (z⁻¹) ^ d) *
              ((escapingPhaseAtInv s z)⁻¹ *
                (shrinkingPhase s.val (escapingRadius z⁻¹) : ℂ)) := by ring
        _ = 1 := by rw [hzd, hphase, mul_one]
    · by_cases hj1 : j = 1
      · subst hj1
        have h10 : (1 : Fin 40) ≠ 0 := by decide
        simp only [h10, ite_false, ite_true]
        calc (z ^ d * (escapingPhaseAtInv s z)⁻¹) *
              (ζ * ((z⁻¹) ^ d * (shrinkingPhase s.val (escapingRadius z⁻¹) : ℂ)))
            = ζ * ((z ^ d * (z⁻¹) ^ d) *
                ((escapingPhaseAtInv s z)⁻¹ *
                  (shrinkingPhase s.val (escapingRadius z⁻¹) : ℂ))) := by ring
          _ = ζ := by rw [hzd, hphase, mul_one, mul_one]
      · by_cases hj2 : j = 2 <;> simp [hj0, hj1, hj2]

private lemma fermatEscapingRaw_mem_fermatCubicClosure (ζ : ℂ) (hζ : ζ ^ 3 = -1)
    (d : ℕ) (s : I) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    fermatEscapingRaw ζ d s p ∈ fermatCubicClosure := by
  rcases ProjectiveLine.eq_affineParam_zero_or_exists_affineParam
      (by decide : (1 : Fin 2) ≠ 0) p with rfl | ⟨T, rfl⟩
  · rw [fermatEscapingRaw_affineParam_zero_zero, mk_mem_fermatCubicClosure_iff]
    have hsum := sum_cube_fin40_of_eq_zero (f := fermatLeadingVector ζ) fun i hi ↦
      fermatLeadingVector_apply_of_two_le ζ (by omega)
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsum]
    simp only [fermatLeadingVector_apply_zero, fermatLeadingVector_apply_one,
      fermatLeadingVector_apply_of_two_le ζ (j := 2) (by decide)]
    linear_combination hζ
  · rw [fermatEscapingRaw_affineParam_one, mk_mem_fermatCubicClosure_iff]
    have hsum := sum_cube_fin40_of_eq_zero (f := escapingTuple ζ d s T) fun i hi ↦ by
      have h0 : i ≠ 0 := fun h ↦ by subst h; omega
      have h1 : i ≠ 1 := fun h ↦ by subst h; omega
      have h2 : i ≠ 2 := fun h ↦ by subst h; omega
      simp [escapingTuple, h0, h1, h2]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsum]
    simp only [escapingTuple, ite_true, Fin.reduceEq, ite_false]
    linear_combination (escapingCoeff d s T) ^ 3 * hζ

private lemma continuous_pow_mul_inv_escapingPhaseAtInv (d : ℕ) (hd : 1 ≤ d) :
    Continuous (fun q : I × ℂ ↦ q.2 ^ d * (escapingPhaseAtInv q.1 q.2)⁻¹) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, z₀⟩
  by_cases hz₀ : z₀ = 0
  · -- At `z₀ = 0`, `z ^ d → 0` while `(escapingPhaseAtInv s z)⁻¹` has unit norm.
    subst hz₀
    rw [ContinuousAt, zero_pow (by omega : d ≠ 0), zero_mul, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδpow⟩ : ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ‖z‖ ^ d < ε := by
      refine ⟨min 1 (ε / 2), lt_min zero_lt_one (by positivity), fun z hz ↦ ?_⟩
      calc ‖z‖ ^ d ≤ ‖z‖ ^ 1 :=
            pow_le_pow_of_le_one (norm_nonneg z) (hz.le.trans (min_le_left _ _)) hd
        _ = ‖z‖ := pow_one _
        _ < ε := (hz.trans_le (min_le_right _ _)).trans (by linarith)
    filter_upwards [Metric.ball_mem_nhds (s₀, (0 : ℂ)) hδ] with ⟨s, z⟩ hsz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hsz
    rw [dist_zero_right, norm_mul, norm_inv, norm_escapingPhaseAtInv, inv_one, mul_one, norm_pow]
    exact hδpow z (by simpa [dist_zero_right] using hsz.2)
  · -- Away from `z₀ = 0`, `escapingPhaseAtInv` agrees with the continuous shrinking phase at `z⁻¹`.
    have hU : IsOpen {q : I × ℂ | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    have hrad : ContinuousOn (fun q : I × ℂ ↦ (q.1.val, escapingRadius q.2⁻¹))
        {q : I × ℂ | q.2 ≠ 0} := by
      refine (continuous_subtypeVal.comp continuous_fst).continuousOn.prodMk ?_
      unfold escapingRadius
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add ?_))
        fun _ _ ↦ by positivity
      exact continuous_norm.continuousOn.comp
        (continuousOn_inv₀.comp continuous_snd.continuousOn fun _ h ↦ h) (Set.mapsTo_univ _ _)
    have hph : ContinuousOn (fun q : I × ℂ ↦
        (shrinkingPhase q.1.val (escapingRadius q.2⁻¹) : ℂ)) {q : I × ℂ | q.2 ≠ 0} :=
      continuous_subtypeVal.continuousOn.comp
        (continuousOn_shrinkingPhase.comp hrad fun q _ ↦ (escapingRadius_pos q.2⁻¹).ne')
        (Set.mapsTo_univ _ _)
    have hcU := (continuous_snd.pow d).continuousOn.mul (hph.inv₀ fun q _ ↦ Circle.coe_ne_zero _)
    have hcongr :
        (fun q : I × ℂ ↦ q.2 ^ d * (shrinkingPhase q.1.val (escapingRadius q.2⁻¹) : ℂ)⁻¹) =ᶠ[
            𝓝 (s₀, z₀)]
          (fun q : I × ℂ ↦ q.2 ^ d * (escapingPhaseAtInv q.1 q.2)⁻¹) := by
      filter_upwards [hU.mem_nhds hz₀] with q hq
      simp [escapingPhaseAtInv, hq]
    exact (hcU.continuousAt (hU.mem_nhds hz₀)).congr hcongr

private lemma continuous_escapingNearInfVec (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    Continuous (fun q : I × ℂ ↦ escapingNearInfVec ζ d q.1 q.2) := by
  have hg := continuous_pow_mul_inv_escapingPhaseAtInv d hd
  refine continuous_pi fun k ↦ Fin.cases hg (fun j ↦ ?_) k
  simp only [escapingNearInfVec, Fin.cons_succ]
  by_cases hj0 : j = 0
  · subst hj0; simp only [ite_true]; exact continuous_const
  · by_cases hj1 : j = 1
    · subst hj1; simp only [hj0, ite_false, ite_true]; exact continuous_const
    · by_cases hj2 : j = 2
      · subst hj2; simpa [hj0, hj1] using hg
      · simp only [hj0, hj1, hj2, ite_false]; exact continuous_const

private lemma continuous_uncurry_fermatEscapingRaw (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    Continuous (Function.uncurry (fermatEscapingRaw ζ d)) := by
  refine ProjectiveLine.continuous_uncurry_of_affineParam
      (by decide : (1 : Fin 2) ≠ 0) ?_ zero_lt_one ?_
  · have hvec : Continuous fun q : I × ℂ ↦
        Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) (escapingTuple ζ d q.1 q.2) := by
      have hcoeff : Continuous fun q : I × ℂ ↦ escapingCoeff d q.1 q.2 := by
        refine (continuous_snd.pow d).mul (continuous_subtypeVal.comp ?_)
        have hrad : Continuous fun q : I × ℂ ↦ (q.1.val, escapingRadius q.2) :=
          (continuous_subtypeVal.comp continuous_fst).prodMk (by
            unfold escapingRadius
            exact continuous_const.div (continuous_const.mul (continuous_const.add
              continuous_snd.norm)) fun _ ↦ by positivity)
        exact continuousOn_shrinkingPhase.comp_continuous hrad
          fun q ↦ (escapingRadius_pos q.2).ne'
      refine continuous_pi fun k ↦ Fin.cases continuous_const (fun j ↦ ?_) k
      simp only [Fin.cons_succ]
      by_cases hj0 : j = 0
      · subst hj0; simpa [escapingTuple] using hcoeff
      · by_cases hj1 : j = 1
        · subst hj1; simp only [escapingTuple, hj0, ite_false, ite_true]
          exact continuous_const.mul hcoeff
        · by_cases hj2 : j = 2
          · subst hj2; simp only [escapingTuple, hj0, hj1, ite_false, ite_true]
            exact continuous_const
          · simp only [escapingTuple, hj0, hj1, hj2, ite_false]; exact continuous_const
    exact (Projectivization.continuous_mk hvec fun _ ↦
      Matrix.cons_ne_zero_iff.2 (Or.inl one_ne_zero)).congr
      fun q ↦ (fermatEscapingRaw_affineParam_one ζ d q.1 q.2).symm
  · refine (Projectivization.continuous_mk (continuous_escapingNearInfVec ζ d hd)
      fun q ↦ escapingNearInfVec_ne_zero ζ d q.1 q.2).continuousOn.congr ?_
    intro q _
    exact fermatEscapingRaw_affineParam_zero ζ d hd q.1 q.2

private noncomputable def fermatEscapingSlice (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) : C(Projectivization ℂ (Fin 2 → ℂ), fermatCubicClosure) :=
  ⟨fun p ↦ ⟨fermatEscapingRaw ζ d s p, fermatEscapingRaw_mem_fermatCubicClosure ζ hζ d s p⟩,
    ((continuous_uncurry_fermatEscapingRaw ζ d hd).comp
      ((continuous_const (y := s)).prodMk continuous_id)).subtype_mk _⟩

@[simp]
private lemma fermatEscapingSlice_apply (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    (fermatEscapingSlice ζ hζ d hd s p).val = fermatEscapingRaw ζ d s p :=
  rfl

private lemma tendsto_escapingRadius_inv :
    Tendsto (fun z : ℂ ↦ escapingRadius z⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_,
    Eventually.of_forall fun z ↦ escapingRadius_pos z⁻¹⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε), self_mem_nhdsWithin]
    with z hz hzne
  have hnorm : ‖z‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hzne
  have hbound : escapingRadius z⁻¹ ≤ ‖z‖ := by
    unfold escapingRadius
    rw [norm_inv]
    calc 1 / (4 * (1 + ‖z‖⁻¹)) ≤ 1 / (1 * ‖z‖⁻¹) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [inv_nonneg.2 (norm_nonneg z)])
      _ = ‖z‖ := by field_simp [hnz.ne']
  rw [Real.dist_eq, sub_zero, abs_of_pos (escapingRadius_pos z⁻¹)]
  exact hbound.trans_lt hnorm

private lemma prescribedGerm_fermatEscapingSlice (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) :
    PrescribedGerm fermatCubicClosure d (fermatLeadingVector ζ)
      (fermatEscapingSlice ζ hζ d hd s) := by
  rw [prescribedGerm_iff]
  refine ⟨fun T ↦ ?_, ?_⟩
  · rw [fermatEscapingSlice_apply, fermatEscapingRaw_affineParam_one,
      Projectivization.mk_mem_affineOpen_iff]
    simp
  · let w : ℂ → Fin 41 → ℂ := fun z ↦
      Fin.cons (z ^ d) fun j : Fin 40 ↦
        if j = 0 then 1 else if j = 1 then ζ else if j = 2 then z ^ d else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), shrinkingPhase s.val (escapingRadius z⁻¹) = 1 :=
        tendsto_escapingRadius_inv.eventually (eventually_shrinkingPhase_eq_one s)
      have hphase : ∀ᶠ z in 𝓝[≠] (0 : ℂ), escapingPhaseAtInv s z = 1 :=
        hev.mono fun z hz ↦ by simp [escapingPhaseAtInv, hz]
      filter_upwards [hphase] with z hz
      refine ⟨Matrix.cons_ne_zero_iff.2 (Or.inr (fun h ↦ by simpa using congrFun h 0)), ?_⟩
      rw [fermatEscapingSlice_apply, fermatEscapingRaw_affineParam_zero ζ d hd s z]
      refine Projectivization.mk_eq_mk_of_eq ?_
      ext k
      refine Fin.cases (by simp [w, escapingNearInfVec, hz]) (fun j ↦ ?_) k
      simp only [w, escapingNearInfVec, Fin.cons_succ]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp [hj0]
        · by_cases hj2 : j = 2 <;> simp [hj0, hj1, hj2, hz]
    · intro i
      simp only [w, Fin.cons_succ]
      by_cases hi0 : i = 0
      · subst hi0; simpa [fermatLeadingVector] using
          Asymptotics.isBigO_zero (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ))
      · by_cases hi1 : i = 1
        · subst hi1; simpa [fermatLeadingVector] using
            Asymptotics.isBigO_zero (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ))
        · by_cases hi2 : i = 2
          · subst hi2
            simp only [fermatLeadingVector_apply_of_two_le ζ (j := 2) (by decide), sub_zero,
              hi0, hi1, ite_false, ite_true]
            have hk := (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℂ) hd).mono
              (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
            simp only [← norm_pow, pow_one] at hk
            exact Asymptotics.isBigO_norm_right.1 (Asymptotics.isBigO_norm_left.1 hk)
          · have hi2le : 2 ≤ i.val := by omega
            simpa [hi0, hi1, hi2, fermatLeadingVector_apply_of_two_le ζ hi2le] using
              Asymptotics.isBigO_zero (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ))
    · simpa [w] using Asymptotics.isBigO_zero (fun z : ℂ ↦ z ^ (d + 1)) (𝓝[≠] (0 : ℂ))

private noncomputable def fermatEscapingFamily (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    C(I, Hco fermatCubicClosure d (fermatLeadingVector ζ)) :=
  Hco.continuousMapOfCurry
    (fun s p ↦ ⟨fermatEscapingRaw ζ d s p, fermatEscapingRaw_mem_fermatCubicClosure ζ hζ d s p⟩)
    ((continuous_uncurry_fermatEscapingRaw ζ d hd).subtype_mk _)
    (fun s ↦ prescribedGerm_fermatEscapingSlice ζ hζ d hd s)

@[simp]
private lemma fermatEscapingFamily_apply (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ((fermatEscapingFamily ζ hζ d hd s).val p).val = fermatEscapingRaw ζ d s p :=
  congrArg Subtype.val (Hco.continuousMapOfCurry_apply _ _ _ s p)

private lemma fermatEscapingRaw_eq_fermatRefMap (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    {s : I} (hs : ∀ T : ℂ, shrinkingPhase s.val (escapingRadius T) = 1)
    (p : Projectivization ℂ (Fin 2 → ℂ)) :
    fermatEscapingRaw ζ d s p = ((fermatRefMap ζ hζ d hd).val p).val := by
  rcases ProjectiveLine.eq_affineParam_zero_or_exists_affineParam
      (by decide : (1 : Fin 2) ≠ 0) p with rfl | ⟨T, rfl⟩
  · rw [fermatEscapingRaw_affineParam_zero_zero, fermatRefMap, fixedLeadingPolyInclusion_apply,
      fixedLeadingProjMap_affineParam_zero_zero hd]
  · rw [fermatEscapingRaw_affineParam_one, fermatRefMap_affineParam_one]
    refine Projectivization.mk_eq_mk_of_eq ?_
    ext k
    refine Fin.cases (by simp) (fun j ↦ ?_) k
    simp [escapingTuple, escapingCoeff, hs T]

/-- The continuous family `I → Hco fermatCubicClosure d (fermatLeadingVector ζ)` carrying the
escaping phase transition `a_s(T) = T^d σ(s, 1 / (4(1 + ‖T‖)))`. -/
noncomputable def fermatEscapingLoop (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    Path (fermatRefMap ζ hζ d hd) (fermatRefMap ζ hζ d hd) where
  toContinuousMap := fermatEscapingFamily ζ hζ d hd
  source' := Subtype.ext (ContinuousMap.ext fun p ↦ Subtype.ext
    ((fermatEscapingFamily_apply ζ hζ d hd 0 p).trans
      (fermatEscapingRaw_eq_fermatRefMap ζ hζ d hd (fun T ↦ shrinkingPhase_zero _) p)))
  target' := Subtype.ext (ContinuousMap.ext fun p ↦ Subtype.ext
    ((fermatEscapingFamily_apply ζ hζ d hd 1 p).trans
      (fermatEscapingRaw_eq_fermatRefMap ζ hζ d hd
        (fun T ↦ shrinkingPhase_one (escapingRadius_pos T)
          ((escapingRadius_le T).trans (by norm_num)))
        p)))

@[simp]
theorem fermatEscapingLoop_affineParam_one (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) (T : ℂ) :
    ((fermatEscapingLoop ζ hζ d hd s).val (ProjectiveLine.affineParam 1 T)).val =
      Projectivization.mk ℂ
        (Fin.cons (α := fun _ ↦ ℂ) 1 fun j : Fin 40 ↦
          if j = 0 then escapingCoeff d s T
          else if j = 1 then ζ * escapingCoeff d s T
          else if j = 2 then 1
          else 0)
        (by simpa [Matrix.vecCons] using Matrix.cons_ne_zero_iff.2 (Or.inl one_ne_zero)) := by
  rw [fermatEscapingLoop, Path.coe_mk_mk, ContinuousMap.toFun_eq_coe,
    fermatEscapingFamily_apply, fermatEscapingRaw_affineParam_one]
  exact Projectivization.mk_eq_mk_of_eq (congrArg (Fin.cons 1) (escapingTuple_def ζ d s T))

end TauCeti
