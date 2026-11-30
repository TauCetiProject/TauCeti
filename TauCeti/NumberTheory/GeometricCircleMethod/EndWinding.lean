/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.NumberTheory.GeometricCircleMethod.PrescribedGerm
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Shrinking phase, escaping Fermat loop, and the end-winding homomorphism

Continuing the Layer 11 formalization of `ExponentialSumsAndCircleMethodPartII` (following
Browning–Sawin, *A geometric version of the circle method*, §7), we show that the compact-open
prescribed-germ space `Hco` for the cubic Fermat hypersurface in `ℂ⁴⁰` has an infinite-order
element in its fundamental group, constructed via an explicit escaping phase transition.

## Main definitions and results

* `TauCeti.shrinkingClamp`, `TauCeti.shrinkingPhase`, `TauCeti.shrinkingPhaseLoop`: the
  piecewise-linear phase transition `σ(s, r) = exp(2πi max(0, min(1, (s - r) / r)))`, which is
  jointly continuous for `r ≠ 0`, equals `1` for `r → 0⁺` at each fixed `s`, equals `-1` at
  `s = 3r / 2`, and has circle degree `+1` (`TauCeti.degree_shrinkingPhaseLoop`).
* `TauCeti.fermatCubic`, `TauCeti.fermatCubicClosure`, `TauCeti.fermatLeadingVector`,
  `TauCeti.fermatRefMap`: the affine cubic Fermat hypersurface in `ℂ⁴⁰`, its projective closure,
  the leading vector `(1, ζ, 0, …, 0)`, and the polynomial reference basepoint in `Hco`.
* `TauCeti.fermatEscapingLoop`: a based loop in `Hco` at `fermatRefMap` with an escaping phase
  transition `a_s(T) = T^d σ(s, 1 / (4 (1 + ‖T‖)))`.
* `TauCeti.exists_forall_mem_affineOpen_of_compact`: every compact parameter family `K → Hco`
  lands in a common projective chart `affineOpen i₀.succ` for all sufficiently large `‖T‖`.
* `TauCeti.endWind`: the group homomorphism `FundamentalGroup (Hco Y d x) g →* Multiplicative ℤ`
  measuring the winding number of the normalized chart coordinate at large positive `R`, shown to
  be independent of `R` and based homotopy, equal to `-1` on `fermatEscapingLoop`, and hence
  surjective onto `Multiplicative ℤ` (`TauCeti.surjective_endWind_fermat`).

## References

* T. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. **191**
  (2020), 893–948, §7, (7.1) and Lemma 7.2.
-/

public section

open Asymptotics Filter Set Topology
open scoped LinearAlgebra.Projectivization unitInterval

namespace TauCeti

/-! ### Shrinking phase (§§11.4–11.5) -/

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

theorem shrinkingClamp_eq_one_of_le {s r : ℝ} (hr : 0 < r) (hsr : 2 * r ≤ s) :
    shrinkingClamp s r = 1 := by
  have hge : 1 ≤ (s - r) / r := (one_le_div hr).2 (by linarith)
  simp [shrinkingClamp, min_eq_left hge]

theorem shrinkingClamp_zero {r : ℝ} (hr : 0 < r) : shrinkingClamp 0 r = 0 :=
  shrinkingClamp_eq_zero_of_le hr hr.le

theorem shrinkingClamp_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    shrinkingClamp 1 r = 1 :=
  shrinkingClamp_eq_one_of_le hr (by linarith)

theorem shrinkingClamp_midpoint {r : ℝ} (hr : 0 < r) :
    shrinkingClamp (3 * r / 2) r = 1 / 2 := by
  have hdiv : (3 * r / 2 - r) / r = 1 / 2 := by
    field_simp [hr.ne']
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
  simp [shrinkingPhase, shrinkingClamp_eq_one_of_le hr hsr]

@[simp]
theorem shrinkingPhase_zero {r : ℝ} (hr : 0 < r) : shrinkingPhase 0 r = 1 :=
  shrinkingPhase_eq_one_of_le hr hr.le

theorem shrinkingPhase_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    shrinkingPhase 1 r = 1 :=
  shrinkingPhase_eq_one_of_two_mul_le hr (by linarith)

@[simp]
theorem shrinkingPhase_midpoint {r : ℝ} (hr : 0 < r) :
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
  source' := shrinkingPhase_zero hr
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
  simp [θ, shrinkingClamp_zero hr, shrinkingClamp_one hr hr1]

/-! ### The cubic Fermat hypersurface and its polynomial reference map (§11.6) -/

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
  have hsum :
      (∑ i : Fin 40, (if i = 0 then u 0 ^ d else if i = 1 then ζ * u 0 ^ d
        else if i = 2 then u 1 ^ d else 0) ^ 3) =
        (u 0 ^ d) ^ 3 + (ζ * u 0 ^ d) ^ 3 + (u 1 ^ d) ^ 3 := by
    let f : Fin 40 → ℂ := fun i ↦
      (if i = 0 then u 0 ^ d else if i = 1 then ζ * u 0 ^ d else if i = 2 then u 1 ^ d else 0) ^ 3
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin 40)), i ∉ ({0, 1, 2} : Finset (Fin 40)) →
        f i = 0 := by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [f, hi.1, hi.2.1, hi.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (Fin 40))) hf]
    have h01 : (0 : Fin 40) ∉ ({1, 2} : Finset (Fin 40)) := by decide
    have h12 : (1 : Fin 40) ∉ ({2} : Finset (Fin 40)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp [f, add_assoc]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hsum]
  linear_combination (u 0 ^ d) ^ 3 * hζ

/-- The polynomial Fermat reference map `T ↦ [1 : T^d : ζ T^d : 1 : 0 : … : 0]` as a basepoint
of `Hco fermatCubicClosure d (fermatLeadingVector ζ)`. -/
noncomputable def fermatRefMap (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    Hco fermatCubicClosure d (fermatLeadingVector ζ) :=
  fixedLeadingPolyInclusion d (fermatLeadingVector_ne_zero ζ) fermatCubicClosure
    ⟨fermatRefCoeffs d, fixedLeadingProjMap_fermatRef_mem_fermatCubicClosure ζ hζ d hd⟩

@[simp]
theorem fermatRefMap_finitePoint (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) (T : ℂ) :
    ((fermatRefMap ζ hζ d hd).val (finitePoint T)).val =
      Projectivization.mk ℂ
        (Fin.cons 1 fun j : Fin 40 ↦
          if j = 0 then T ^ d else if j = 1 then ζ * T ^ d else if j = 2 then 1 else 0)
        (finCons_ne_zero_of_head one_ne_zero) := by
  rw [fermatRefMap, fixedLeadingPolyInclusion_apply,
    finitePoint_eq_mk _ (fun h ↦ by simpa using congrFun h 1), fixedLeadingProjMap_mk]
  refine Projectivization.mk_eq_mk_of_eq ?_
  rw [fixedLeadingProjVector_fermatRefCoeffs ζ d hd]
  simp

/-! ### Continuous loop with an escaping phase transition (§11.7) -/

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

private noncomputable def escapingTuple (ζ : ℂ) (d : ℕ) (s : I) (T : ℂ) : Fin 40 → ℂ :=
  fun j ↦
    if j = 0 then escapingCoeff d s T
    else if j = 1 then ζ * escapingCoeff d s T
    else if j = 2 then 1
    else 0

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

private lemma escapingNearInfVec_ne_zero (ζ : ℂ) (d : ℕ) (s : I) (z : ℂ) :
    escapingNearInfVec ζ d s z ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [escapingNearInfVec] at this

open Classical in
private noncomputable def fermatEscapingRaw (ζ : ℂ) (d : ℕ) (s : I) :
    Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin 41 → ℂ) :=
  fun p ↦
    if h : p = pointNearInfinity 0 then
      Projectivization.mk ℂ (Fin.cons 0 (fermatLeadingVector ζ))
        (finCons_ne_zero_of_tail 0 (fermatLeadingVector_ne_zero ζ))
    else
      let T := Classical.choose ((eq_pointNearInfinity_zero_or_exists_finitePoint p).resolve_left h)
      Projectivization.mk ℂ (Fin.cons 1 (escapingTuple ζ d s T))
        (finCons_ne_zero_of_head one_ne_zero)

private lemma fermatEscapingRaw_finitePoint (ζ : ℂ) (d : ℕ) (s : I) (T : ℂ) :
    fermatEscapingRaw ζ d s (finitePoint T) =
      Projectivization.mk ℂ (Fin.cons 1 (escapingTuple ζ d s T))
        (finCons_ne_zero_of_head one_ne_zero) := by
  have hne : finitePoint T ≠ pointNearInfinity 0 := finitePoint_ne_pointNearInfinity_zero T
  rw [fermatEscapingRaw, dite_eq_right hne]
  have hT : Classical.choose
      ((eq_pointNearInfinity_zero_or_exists_finitePoint (finitePoint T)).resolve_left hne) = T :=
    finitePoint_injective (Classical.choose_spec
      ((eq_pointNearInfinity_zero_or_exists_finitePoint (finitePoint T)).resolve_left hne)).symm
  refine Projectivization.mk_eq_mk_of_eq ?_
  rw [hT]

private lemma fermatEscapingRaw_pointNearInfinity (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) (s : I) (z : ℂ) :
    fermatEscapingRaw ζ d s (pointNearInfinity z) =
      Projectivization.mk ℂ (escapingNearInfVec ζ d s z)
        (escapingNearInfVec_ne_zero ζ d s z) := by
  by_cases hz : z = 0
  · subst hz
    rw [fermatEscapingRaw, dite_eq_left rfl]
    refine Projectivization.mk_eq_mk_of_eq ?_
    ext k
    refine Fin.cases (by simp [escapingNearInfVec, zero_pow (by omega : d ≠ 0)]) (fun j ↦ ?_) k
    simp only [escapingNearInfVec, Fin.cons_succ]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hj1 : j = 1
      · subst hj1; simp
      · by_cases hj2 : j = 2
        · subst hj2
          simp [fermatLeadingVector_apply_of_two_le, zero_pow (by omega : d ≠ 0)]
        · have hjle : 2 ≤ j.val := by omega
          simp [hj0, hj1, hj2, fermatLeadingVector_apply_of_two_le _ hjle]
  · rw [pointNearInfinity_eq_finitePoint_inv hz, fermatEscapingRaw_finitePoint,
      eq_comm, Projectivization.mk_eq_mk_iff']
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
      · by_cases hj2 : j = 2
        · subst hj2
          simp [hj0, hj1]
        · simp [hj0, hj1, hj2]

private lemma fermatEscapingRaw_mem_fermatCubicClosure (ζ : ℂ) (hζ : ζ ^ 3 = -1)
    (d : ℕ) (hd : 1 ≤ d) (s : I) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    fermatEscapingRaw ζ d s p ∈ fermatCubicClosure := by
  rcases eq_pointNearInfinity_zero_or_exists_finitePoint p with rfl | ⟨T, rfl⟩
  · rw [fermatEscapingRaw_pointNearInfinity ζ d hd s 0, mk_mem_fermatCubicClosure_iff]
    have hsum :
        (∑ i : Fin 40, (escapingNearInfVec ζ d s 0 i.succ) ^ 3) =
          1 ^ 3 + ζ ^ 3 + (escapingNearInfVec ζ d s 0 0) ^ 3 := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 40)), i ∉ ({0, 1, 2} : Finset (Fin 40)) →
          escapingNearInfVec ζ d s 0 i.succ ^ 3 = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [escapingNearInfVec, hi.1, hi.2.1, hi.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (Fin 40))) hsub]
      have h01 : (0 : Fin 40) ∉ ({1, 2} : Finset (Fin 40)) := by decide
      have h12 : (1 : Fin 40) ∉ ({2} : Finset (Fin 40)) := by decide
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      have h0 : escapingNearInfVec ζ d s 0 (0 : Fin 40).succ = 1 := by
        simp [escapingNearInfVec]
      have h1 : escapingNearInfVec ζ d s 0 (1 : Fin 40).succ = ζ := by
        rw [escapingNearInfVec, Fin.cons_succ]
        simp
      have h2 : escapingNearInfVec ζ d s 0 (2 : Fin 40).succ = escapingNearInfVec ζ d s 0 0 := by
        rw [escapingNearInfVec, Fin.cons_succ]
        simp
      rw [h0, h1, h2]
      ring
    rw [hsum, hζ]
    ring
  · rw [fermatEscapingRaw_finitePoint, mk_mem_fermatCubicClosure_iff]
    have hsum :
        (∑ i : Fin 40, escapingTuple ζ d s T i ^ 3) =
          escapingCoeff d s T ^ 3 + (ζ * escapingCoeff d s T) ^ 3 + 1 ^ 3 := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 40)), i ∉ ({0, 1, 2} : Finset (Fin 40)) →
          escapingTuple ζ d s T i ^ 3 = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [escapingTuple, hi.1, hi.2.1, hi.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (Fin 40))) hsub]
      have h01 : (0 : Fin 40) ∉ ({1, 2} : Finset (Fin 40)) := by decide
      have h12 : (1 : Fin 40) ∉ ({2} : Finset (Fin 40)) := by decide
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      simp [escapingTuple, add_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsum]
    linear_combination (escapingCoeff d s T) ^ 3 * hζ

private lemma continuous_escapingNearInfVec (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    Continuous (fun q : I × ℂ ↦ escapingNearInfVec ζ d q.1 q.2) := by
  have hg : Continuous (fun q : I × ℂ ↦ q.2 ^ d * (escapingPhaseAtInv q.1 q.2)⁻¹) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, z₀⟩
    by_cases hz₀ : z₀ = 0
    · subst hz₀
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
    · have hU : IsOpen {q : I × ℂ | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      have hcU : ContinuousOn (fun q : I × ℂ ↦
          q.2 ^ d * (shrinkingPhase q.1.val (escapingRadius q.2⁻¹) : ℂ)⁻¹)
          {q : I × ℂ | q.2 ≠ 0} := by
        have hrad : ContinuousOn (fun q : I × ℂ ↦ (q.1.val, escapingRadius q.2⁻¹))
            {q : I × ℂ | q.2 ≠ 0} := by
          refine (continuous_subtypeVal.comp continuous_fst).continuousOn.prodMk ?_
          unfold escapingRadius
          refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add ?_))
            fun _ _ ↦ by positivity
          exact continuous_norm.continuousOn.comp
            (continuousOn_inv₀.comp continuous_snd.continuousOn fun _ h ↦ h)
            (Set.mapsTo_univ _ _)
        have hph : ContinuousOn (fun q : I × ℂ ↦
            (shrinkingPhase q.1.val (escapingRadius q.2⁻¹) : ℂ)) {q : I × ℂ | q.2 ≠ 0} :=
          continuous_subtypeVal.continuousOn.comp
            (continuousOn_shrinkingPhase.comp hrad fun q _ ↦ (escapingRadius_pos q.2⁻¹).ne')
            (Set.mapsTo_univ _ _)
        exact (continuous_snd.pow d).continuousOn.mul
          (hph.inv₀ fun q _ ↦ Circle.coe_ne_zero _)
      have hcongr :
          (fun q : I × ℂ ↦ q.2 ^ d * (shrinkingPhase q.1.val (escapingRadius q.2⁻¹) : ℂ)⁻¹) =ᶠ[
              𝓝 (s₀, z₀)]
            (fun q : I × ℂ ↦ q.2 ^ d * (escapingPhaseAtInv q.1 q.2)⁻¹) := by
        filter_upwards [hU.mem_nhds hz₀] with q hq
        simp [escapingPhaseAtInv, hq]
      exact (hcU.continuousAt (hU.mem_nhds hz₀)).congr hcongr
  refine continuous_pi fun k ↦ Fin.cases hg (fun j ↦ ?_) k
  simp only [escapingNearInfVec, Fin.cons_succ]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [ite_true]
    exact continuous_const
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [hj0, ite_false, ite_true]
      exact continuous_const
    · by_cases hj2 : j = 2
      · subst hj2
        simpa [hj0, hj1] using hg
      · simp only [hj0, hj1, hj2, ite_false]
        exact continuous_const

private lemma continuous_uncurry_fermatEscapingRaw (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    Continuous (Function.uncurry (fermatEscapingRaw ζ d)) := by
  refine continuous_uncurry_of_finitePoint_pointNearInfinity ?_ zero_lt_one ?_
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
        · subst hj1
          simp only [escapingTuple, hj0, ite_false, ite_true]
          exact continuous_const.mul hcoeff
        · by_cases hj2 : j = 2
          · subst hj2
            simp only [escapingTuple, hj0, hj1, ite_false, ite_true]
            exact continuous_const
          · simp only [escapingTuple, hj0, hj1, hj2, ite_false]
            exact continuous_const
    exact (Projectivization.continuous_mk hvec fun _ ↦ finCons_ne_zero_of_head one_ne_zero).congr
      fun q ↦ (fermatEscapingRaw_finitePoint ζ d q.1 q.2).symm
  · refine (Projectivization.continuous_mk (continuous_escapingNearInfVec ζ d hd)
      fun q ↦ escapingNearInfVec_ne_zero ζ d q.1 q.2).continuousOn.congr ?_
    intro q _
    exact fermatEscapingRaw_pointNearInfinity ζ d hd q.1 q.2

private lemma continuous_fermatEscapingRaw (ζ : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    Continuous fun q : I × Projectivization ℂ (Fin 2 → ℂ) ↦ fermatEscapingRaw ζ d q.1 q.2 :=
  continuous_uncurry_fermatEscapingRaw ζ d hd

private noncomputable def fermatEscapingSlice (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) : C(Projectivization ℂ (Fin 2 → ℂ), fermatCubicClosure) :=
  ⟨fun p ↦ ⟨fermatEscapingRaw ζ d s p, fermatEscapingRaw_mem_fermatCubicClosure ζ hζ d hd s p⟩,
    ((continuous_fermatEscapingRaw ζ d hd).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

@[simp]
private lemma fermatEscapingSlice_apply (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    (fermatEscapingSlice ζ hζ d hd s p).val = fermatEscapingRaw ζ d s p :=
  rfl

private lemma prescribedGerm_fermatEscapingSlice (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) :
    PrescribedGerm fermatCubicClosure d (fermatLeadingVector ζ)
      (fermatEscapingSlice ζ hζ d hd s) := by
  rw [prescribedGerm_iff]
  refine ⟨fun T ↦ ?_, ?_⟩
  · rw [fermatEscapingSlice_apply, fermatEscapingRaw_finitePoint,
      Projectivization.mk_mem_affineOpen_iff]
    simp
  · let w : ℂ → Fin 41 → ℂ := fun z ↦
      Fin.cons (z ^ d) fun j : Fin 40 ↦
        if j = 0 then 1 else if j = 1 then ζ else if j = 2 then z ^ d else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · have hphase : ∀ᶠ z in 𝓝[≠] (0 : ℂ), escapingPhaseAtInv s z = 1 := by
        have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
            shrinkingPhase s.val (escapingRadius z⁻¹) = 1 := by
          rcases s.property.1.eq_or_lt with hs0 | hspos
          · filter_upwards [self_mem_nhdsWithin] with z _
            exact shrinkingPhase_eq_one_of_le (escapingRadius_pos z⁻¹)
              (by linarith [(escapingRadius_pos z⁻¹).le])
          · have hball : Metric.ball (0 : ℂ) s.val ∈ 𝓝[≠] (0 : ℂ) :=
              nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hspos)
            filter_upwards [hball, self_mem_nhdsWithin] with z hz hzne
            have hnorm : ‖z‖ < s.val := by simpa [Metric.mem_ball, dist_zero_right] using hz
            have h2r : 2 * escapingRadius z⁻¹ ≤ s.val := by
              have hnz : 0 < ‖z‖ := norm_pos_iff.2 hzne
              have hinv : ‖z⁻¹‖ = ‖z‖⁻¹ := norm_inv z
              have hle : 2 * escapingRadius z⁻¹ ≤ ‖z‖ / 2 := by
                unfold escapingRadius
                rw [hinv]
                calc 2 * (1 / (4 * (1 + ‖z‖⁻¹))) = 1 / (2 * (1 + ‖z‖⁻¹)) := by
                      field_simp; ring
                  _ ≤ 1 / (2 * ‖z‖⁻¹) := by
                    gcongr
                    linarith
                  _ = ‖z‖ / 2 := by field_simp [hnz.ne']
              linarith
            exact shrinkingPhase_eq_one_of_two_mul_le (escapingRadius_pos z⁻¹) h2r
        filter_upwards [hev] with z hz
        simp [escapingPhaseAtInv, hz]
      filter_upwards [hphase] with z hz
      refine ⟨finCons_ne_zero_of_tail _ (fun h ↦ by simpa using congrFun h 0), ?_⟩
      rw [fermatEscapingSlice_apply, fermatEscapingRaw_pointNearInfinity ζ d hd s z]
      refine Projectivization.mk_eq_mk_of_eq ?_
      ext k
      refine Fin.cases (by simp [w, escapingNearInfVec, hz]) (fun j ↦ ?_) k
      simp only [w, escapingNearInfVec, Fin.cons_succ]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp [hj0]
        · by_cases hj2 : j = 2
          · subst hj2; simp [hj0, hj1, hz]
          · simp [hj0, hj1, hj2]
    · intro i
      simp only [w, Fin.cons_succ]
      by_cases hi0 : i = 0
      · subst hi0
        simpa [fermatLeadingVector] using
          Asymptotics.isBigO_zero (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ))
      · by_cases hi1 : i = 1
        · subst hi1
          simpa [fermatLeadingVector] using
            Asymptotics.isBigO_zero (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ))
        · by_cases hi2 : i = 2
          · subst hi2
            have h0 : fermatLeadingVector ζ 2 = 0 :=
              fermatLeadingVector_apply_of_two_le ζ (by decide)
            simp only [h0, sub_zero, hi0, hi1, ite_false, ite_true]
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd
            have ht : Tendsto (fun z : ℂ ↦ z ^ k) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ) ^ k)) :=
              ((continuous_pow k).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
            simpa [hk, pow_add, pow_one] using
              (ht.isBigO_one ℂ).mul (Asymptotics.isBigO_refl (fun z : ℂ ↦ z) _)
          · have hi2le : 2 ≤ i.val := by omega
            simpa [hi0, hi1, hi2, fermatLeadingVector_apply_of_two_le ζ hi2le] using
              Asymptotics.isBigO_zero (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ))
    · simpa [w] using Asymptotics.isBigO_zero (fun z : ℂ ↦ z ^ (d + 1)) (𝓝[≠] (0 : ℂ))

private noncomputable def fermatEscapingFamily (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    C(I, Hco fermatCubicClosure d (fermatLeadingVector ζ)) :=
  Hco.continuousMapOfCurry
    (fun s p ↦ fermatEscapingSlice ζ hζ d hd s p)
    ((continuous_fermatEscapingRaw ζ d hd).subtype_mk _)
    (fun s ↦ prescribedGerm_fermatEscapingSlice ζ hζ d hd s)

@[simp]
private lemma fermatEscapingFamily_apply (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ((fermatEscapingFamily ζ hζ d hd s).val p).val = fermatEscapingRaw ζ d s p :=
  congrArg Subtype.val (Hco.continuousMapOfCurry_apply _ _ _ s p)

/-- The continuous family `I → Hco fermatCubicClosure d (fermatLeadingVector ζ)` carrying the
escaping phase transition `a_s(T) = T^d σ(s, 1 / (4(1 + ‖T‖)))`. -/
noncomputable def fermatEscapingLoop (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    Path (fermatRefMap ζ hζ d hd) (fermatRefMap ζ hζ d hd) where
  toContinuousMap := fermatEscapingFamily ζ hζ d hd
  source' := by
    refine Subtype.ext (ContinuousMap.ext fun p ↦ Subtype.ext ?_)
    dsimp only [ContinuousMap.toFun_eq_coe]
    rw [fermatEscapingFamily_apply]
    rcases eq_pointNearInfinity_zero_or_exists_finitePoint p with rfl | ⟨T, rfl⟩
    · have h2 : ((fermatRefMap ζ hζ d hd).val (pointNearInfinity 0)).val =
          Projectivization.mk ℂ (Fin.cons 0 (fermatLeadingVector ζ))
            (finCons_ne_zero_of_tail 0 (fermatLeadingVector_ne_zero ζ)) := by
        rw [fermatRefMap, fixedLeadingPolyInclusion_apply,
          fixedLeadingProjMap_pointNearInfinity_zero hd (fermatLeadingVector_ne_zero ζ)]
      rw [h2, fermatEscapingRaw_pointNearInfinity ζ d hd 0 0]
      refine Projectivization.mk_eq_mk_of_eq ?_
      ext k
      refine Fin.cases (by simp [escapingNearInfVec, zero_pow (by omega : d ≠ 0)]) (fun j ↦ ?_) k
      simp only [escapingNearInfVec, Fin.cons_succ]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · by_cases hj2 : j = 2
          · subst hj2
            simp [fermatLeadingVector_apply_of_two_le, zero_pow (by omega : d ≠ 0)]
          · have hjle : 2 ≤ j.val := by omega
            simp [hj0, hj1, hj2, fermatLeadingVector_apply_of_two_le _ hjle]
    · rw [fermatRefMap_finitePoint, fermatEscapingRaw_finitePoint]
      refine Projectivization.mk_eq_mk_of_eq ?_
      ext k
      refine Fin.cases (by simp) (fun j ↦ ?_) k
      simp only [Fin.cons_succ]
      by_cases hj0 : j = 0
      · subst hj0; simp [escapingTuple, escapingCoeff, shrinkingPhase_zero (escapingRadius_pos T)]
      · by_cases hj1 : j = 1
        · subst hj1; simp [escapingTuple, escapingCoeff, shrinkingPhase_zero (escapingRadius_pos T)]
        · by_cases hj2 : j = 2
          · subst hj2; simp [escapingTuple]
          · simp [escapingTuple, hj0, hj1, hj2]
  target' := by
    refine Subtype.ext (ContinuousMap.ext fun p ↦ Subtype.ext ?_)
    dsimp only [ContinuousMap.toFun_eq_coe]
    rw [fermatEscapingFamily_apply]
    rcases eq_pointNearInfinity_zero_or_exists_finitePoint p with rfl | ⟨T, rfl⟩
    · have h2 : ((fermatRefMap ζ hζ d hd).val (pointNearInfinity 0)).val =
          Projectivization.mk ℂ (Fin.cons 0 (fermatLeadingVector ζ))
            (finCons_ne_zero_of_tail 0 (fermatLeadingVector_ne_zero ζ)) := by
        rw [fermatRefMap, fixedLeadingPolyInclusion_apply,
          fixedLeadingProjMap_pointNearInfinity_zero hd (fermatLeadingVector_ne_zero ζ)]
      rw [h2, fermatEscapingRaw_pointNearInfinity ζ d hd 1 0]
      refine Projectivization.mk_eq_mk_of_eq ?_
      ext k
      refine Fin.cases (by simp [escapingNearInfVec, zero_pow (by omega : d ≠ 0)]) (fun j ↦ ?_) k
      simp only [escapingNearInfVec, Fin.cons_succ]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · by_cases hj2 : j = 2
          · subst hj2
            simp [fermatLeadingVector_apply_of_two_le, zero_pow (by omega : d ≠ 0)]
          · have hjle : 2 ≤ j.val := by omega
            simp [hj0, hj1, hj2, fermatLeadingVector_apply_of_two_le _ hjle]
    · rw [fermatRefMap_finitePoint, fermatEscapingRaw_finitePoint]
      refine Projectivization.mk_eq_mk_of_eq ?_
      ext k
      refine Fin.cases (by simp) (fun j ↦ ?_) k
      simp only [Fin.cons_succ]
      have hr1 : escapingRadius T ≤ 1 / 2 := (escapingRadius_le T).trans (by norm_num)
      by_cases hj0 : j = 0
      · subst hj0
        simp [escapingTuple, escapingCoeff, shrinkingPhase_one (escapingRadius_pos T) hr1]
      · by_cases hj1 : j = 1
        · subst hj1
          simp [escapingTuple, escapingCoeff, shrinkingPhase_one (escapingRadius_pos T) hr1]
        · by_cases hj2 : j = 2
          · subst hj2; simp [escapingTuple]
          · simp [escapingTuple, hj0, hj1, hj2]

@[simp]
theorem fermatEscapingLoop_finitePoint (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d)
    (s : I) (T : ℂ) :
    ((fermatEscapingLoop ζ hζ d hd s).val (finitePoint T)).val =
      Projectivization.mk ℂ
        (Fin.cons 1 fun j : Fin 40 ↦
          if j = 0 then escapingCoeff d s T
          else if j = 1 then ζ * escapingCoeff d s T
          else if j = 2 then 1
          else 0)
        (finCons_ne_zero_of_head one_ne_zero) := by
  have h1 : ((fermatEscapingLoop ζ hζ d hd s).val (finitePoint T)).val =
      fermatEscapingRaw ζ d s (finitePoint T) :=
    fermatEscapingFamily_apply ζ hζ d hd s (finitePoint T)
  rw [h1, fermatEscapingRaw_finitePoint]
  rfl

/-! ### Common projective chart for compact families (§11.8) -/

/-- The normalized normal coordinate `x₀ / x_{i₀.succ}` on `affineOpen i₀.succ`, read as the
first coordinate of `Projectivization.affineChart i₀.succ`. -/
noncomputable def endChartCoord {n : ℕ} (i₀ : Fin n)
    (p : Projectivization ℂ (Fin (n + 1) → ℂ)) : ℂ :=
  Projectivization.affineChart i₀.succ p ⟨0, i₀.pos⟩

@[simp]
theorem endChartCoord_mk {n : ℕ} (i₀ : Fin n) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    endChartCoord i₀ (Projectivization.mk ℂ v hv) = v 0 / v i₀.succ := by
  rw [endChartCoord, Projectivization.affineChart_mk]
  dsimp only
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
  rfl

theorem endChartCoord_ne_zero {n : ℕ} (i₀ : Fin n) {p : Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hp0 : p ∈ Projectivization.affineOpen 0) (hp : p ∈ Projectivization.affineOpen i₀.succ) :
    endChartCoord i₀ p ≠ 0 := by
  have hmk : p = Projectivization.mk ℂ p.rep p.rep_ne_zero := (Projectivization.mk_rep p).symm
  rw [hmk, endChartCoord_mk]
  rw [Projectivization.mem_affineOpen_iff] at hp0 hp
  exact div_ne_zero hp0 hp

theorem continuousOn_endChartCoord {n : ℕ} (i₀ : Fin n) :
    ContinuousOn (endChartCoord i₀) (Projectivization.affineOpen i₀.succ) := by
  unfold endChartCoord
  exact (continuous_apply (ι := Fin n) (A := fun _ ↦ ℂ) ⟨0, i₀.pos⟩).continuousOn.comp
    (Projectivization.continuousOn_affineChart i₀.succ) (Set.mapsTo_image _ _)

/-- **Common projective chart at infinity.** Any compact parameter family `γ : C(K, Hco Y d x)`
with `1 ≤ d` and `x i₀ ≠ 0` lands in `affineOpen i₀.succ ∩ affineOpen 0` at `finitePoint T` for
all `T` outside a single disk `‖T‖ ≥ R`. -/
theorem exists_forall_mem_affineOpen_of_compact {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (γ : C(K, Hco Y d x)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (k : K) (T : ℂ), R ≤ ‖T‖ →
      ((γ k).val (finitePoint T)).val ∈ Projectivization.affineOpen i₀.succ ∧
        ((γ k).val (finitePoint T)).val ∈ Projectivization.affineOpen 0 := by
  let evalVal : C(K × Projectivization ℂ (Fin 2 → ℂ), Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun q ↦ ((γ q.1).val q.2).val,
      Hco.continuous_eval_val.comp (γ.continuous.prodMap continuous_id)⟩
  let W : Set (K × Projectivization ℂ (Fin 2 → ℂ)) :=
    evalVal ⁻¹' Projectivization.affineOpen i₀.succ
  have hW : IsOpen W := (Projectivization.isOpen_affineOpen i₀.succ).preimage evalVal.continuous
  have hK : Set.univ ×ˢ ({pointNearInfinity 0} : Set (Projectivization ℂ (Fin 2 → ℂ))) ⊆ W := by
    rintro ⟨k, p⟩ ⟨_, hp⟩
    rw [Set.mem_singleton_iff] at hp
    dsimp only at hp
    rw [Set.mem_preimage]
    have hev : evalVal (k, p) = ((γ k).val (pointNearInfinity 0)).val := by simp [evalVal, hp]
    rw [hev]
    exact (γ k).property.pointNearInfinity_zero_mem_affineOpen_succ hd hi₀
  obtain ⟨U, V, _, hVopen, hUuniv, hV0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hK
  have hVpre : IsOpen (pointNearInfinity ⁻¹' V) := hVopen.preimage continuous_pointNearInfinity
  have h0pre : (0 : ℂ) ∈ pointNearInfinity ⁻¹' V := hV0 (Set.mem_singleton _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVpre 0 h0pre
  refine ⟨2 / r, by positivity, fun k T hTR ↦ ?_⟩
  have hTnorm : 0 < ‖T‖ := lt_of_lt_of_le (by positivity) hTR
  have hTne : T ≠ 0 := norm_pos_iff.1 hTnorm
  have hinv_ball : T⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    have h1 : ‖T‖⁻¹ ≤ r / 2 := by
      rw [inv_le_iff_one_le_mul₀ hTnorm]
      have := mul_le_mul_of_nonneg_right hTR hr.le
      have hmul : 2 / r * r = 2 := by field_simp [hr.ne']
      linarith
    linarith
  have hmemV : finitePoint T ∈ V := by
    rw [finitePoint_eq_pointNearInfinity_inv hTne]
    exact hball hinv_ball
  have hmemW : (k, finitePoint T) ∈ W := hUV ⟨hUuniv (Set.mem_univ k), hmemV⟩
  exact ⟨hmemW, (γ k).property.finitePoint_mem_affineOpen T⟩

/-! ### The end-winding homomorphism (§§11.9–11.11) -/

/-- The circle loop of directions of
`endChartCoord i₀ ((γ s) [T : 1]) / endChartCoord i₀ (g [T : 1])` at a finite point `T : ℂ`
where the whole loop lies in `affineOpen i₀.succ`. -/
noncomputable def endEvalCircleLoop {n : ℕ} (i₀ : Fin n)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {d : ℕ} {x : Fin n → ℂ}
    {g : Hco Y d x} (γ : Path g g) (T : ℂ)
    (hT : ∀ s : I, ((γ s).val (finitePoint T)).val ∈ Projectivization.affineOpen i₀.succ) :
    Path (1 : Circle) 1 :=
  let denom := endChartCoord i₀ (g.val (finitePoint T)).val
  have hdenom : denom ≠ 0 := by
    have h0 := hT 0
    rw [γ.source] at h0
    exact endChartCoord_ne_zero i₀ (g.property.finitePoint_mem_affineOpen T) h0
  let w : I → ℂ := fun s ↦ endChartCoord i₀ ((γ s).val (finitePoint T)).val / denom
  have hw_cont : Continuous w := by
    have hmap : Continuous fun s : I ↦ ((γ s).val (finitePoint T)).val :=
      Hco.continuous_eval_val.comp (γ.continuous.prodMk continuous_const)
    have hnum : Continuous fun s : I ↦ endChartCoord i₀ ((γ s).val (finitePoint T)).val :=
      (continuousOn_endChartCoord i₀).comp_continuous hmap hT
    exact hnum.div_const denom
  have hw_ne (s : I) : w s ≠ 0 :=
    div_ne_zero (endChartCoord_ne_zero i₀ ((γ s).property.finitePoint_mem_affineOpen T) (hT s))
      hdenom
  { toFun s := ⟨w s / ‖w s‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 (hw_ne s))])⟩
    continuous_toFun := Continuous.subtype_mk
      (hw_cont.div (Complex.continuous_ofReal.comp hw_cont.norm)
        fun s ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw_ne s))) _
    source' := Circle.ext (by simp [w, denom, γ.source, hdenom])
    target' := Circle.ext (by simp [w, denom, γ.target, hdenom]) }

@[simp]
theorem endEvalCircleLoop_coe_apply {n : ℕ} (i₀ : Fin n)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {d : ℕ} {x : Fin n → ℂ}
    {g : Hco Y d x} (γ : Path g g) (T : ℂ)
    (hT : ∀ s : I, ((γ s).val (finitePoint T)).val ∈ Projectivization.affineOpen i₀.succ)
    (s : I) :
    (endEvalCircleLoop i₀ γ T hT s : ℂ) =
      (endChartCoord i₀ ((γ s).val (finitePoint T)).val /
          endChartCoord i₀ (g.val (finitePoint T)).val) /
        ‖endChartCoord i₀ ((γ s).val (finitePoint T)).val /
          endChartCoord i₀ (g.val (finitePoint T)).val‖ :=
  (rfl)

private noncomputable def pathEndWind {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) : ℤ :=
  let R := Classical.choose (exists_forall_mem_affineOpen_of_compact hd hi₀ γ.toContinuousMap)
  have hR : ∀ (s : I) (T : ℂ), R ≤ ‖T‖ →
      ((γ s).val (finitePoint T)).val ∈ Projectivization.affineOpen i₀.succ := fun s T hTR ↦
    ((Classical.choose_spec
      (exists_forall_mem_affineOpen_of_compact hd hi₀ γ.toContinuousMap)).2 s T hTR).1
  have hRpos : 0 < R :=
    (Classical.choose_spec (exists_forall_mem_affineOpen_of_compact hd hi₀ γ.toContinuousMap)).1
  Circle.degree (endEvalCircleLoop i₀ γ (R : ℂ) fun s ↦ hR s (R : ℂ)
    (by simp [Complex.norm_real, Real.norm_of_nonneg hRpos.le]))

private lemma degree_endEvalCircleLoop_eq_of_forall_ge {n : ℕ} (i₀ : Fin n)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {d : ℕ} {x : Fin n → ℂ}
    {g : Hco Y d x} (γ : Path g g) (R₁ R₂ : ℝ)
    (hR₁ : ∀ (s : I) (T : ℝ), min R₁ R₂ ≤ T →
      ((γ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ) :
    Circle.degree (endEvalCircleLoop i₀ γ (R₁ : ℂ) fun s ↦ hR₁ s R₁ (min_le_left _ _)) =
      Circle.degree (endEvalCircleLoop i₀ γ (R₂ : ℂ) fun s ↦ hR₁ s R₂ (min_le_right _ _)) := by
  let rad : I → ℝ := fun t ↦ (1 - t.val) * R₁ + t.val * R₂
  have hrad_ge (t : I) : min R₁ R₂ ≤ rad t := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left R₁ R₂) (sub_nonneg.2 t.property.2)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right R₁ R₂) t.property.1
    calc min R₁ R₂ = (1 - t.val) * min R₁ R₂ + t.val * min R₁ R₂ := by ring
      _ ≤ (1 - t.val) * R₁ + t.val * R₂ := add_le_add h1 h2
  have hrad_cont : Continuous rad :=
    ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      (continuous_subtypeVal.mul continuous_const)
  let evalF : ContinuousMap (I × I) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun p ↦ ((γ p.2).val (finitePoint (rad p.1 : ℂ))).val, by
      refine Hco.continuous_eval_val.comp ((γ.continuous.comp continuous_snd).prodMk ?_)
      exact continuous_finitePoint.comp
        (Complex.continuous_ofReal.comp (hrad_cont.comp continuous_fst))⟩
  let evalG : ContinuousMap (I × I) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun p ↦ (g.val (finitePoint (rad p.1 : ℂ))).val, by
      refine Hco.continuous_eval_val.comp (continuous_const.prodMk ?_)
      exact continuous_finitePoint.comp
        (Complex.continuous_ofReal.comp (hrad_cont.comp continuous_fst))⟩
  have hevalF_mem (p : I × I) : evalF p ∈ Projectivization.affineOpen i₀.succ :=
    hR₁ p.2 (rad p.1) (hrad_ge p.1)
  have hevalG_mem (p : I × I) : evalG p ∈ Projectivization.affineOpen i₀.succ := by
    have h0 := hR₁ 0 (rad p.1) (hrad_ge p.1)
    simpa [evalG, γ.source] using h0
  let num : I × I → ℂ := fun p ↦ endChartCoord i₀ (evalF p)
  let den : I × I → ℂ := fun p ↦ endChartCoord i₀ (evalG p)
  have hnum_cont : Continuous num :=
    (continuousOn_endChartCoord i₀).comp_continuous evalF.continuous hevalF_mem
  have hden_cont : Continuous den :=
    (continuousOn_endChartCoord i₀).comp_continuous evalG.continuous hevalG_mem
  have hden_ne (p : I × I) : den p ≠ 0 :=
    endChartCoord_ne_zero i₀ (g.property.finitePoint_mem_affineOpen _) (hevalG_mem p)
  let F : C(I × I, ℂ) := ⟨fun p ↦ num p / den p, hnum_cont.div hden_cont hden_ne⟩
  refine Circle.degree_eq_of_homotopy_div_norm _ _ F (fun p ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun t ↦ ?_)
  · exact div_ne_zero
      (endChartCoord_ne_zero i₀ ((γ p.2).property.finitePoint_mem_affineOpen _) (hevalF_mem p))
      (hden_ne p)
  · simp [F, num, den, evalF, evalG, rad]
  · simp [F, num, den, evalF, evalG, rad]
  · simp [F, num, den, evalF, evalG, γ.source, γ.target]

private lemma pathEndWind_eq_degree_of_forall_ge {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) {R : ℝ}
    (hR : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ) :
    pathEndWind hd hi₀ γ =
      Circle.degree (endEvalCircleLoop i₀ γ (R : ℂ) fun s ↦ hR s R le_rfl) := by
  let R₀ := Classical.choose (exists_forall_mem_affineOpen_of_compact hd hi₀ γ.toContinuousMap)
  have hR₀pos : 0 < R₀ :=
    (Classical.choose_spec (exists_forall_mem_affineOpen_of_compact hd hi₀ γ.toContinuousMap)).1
  have hR₀ : ∀ (s : I) (T : ℝ), R₀ ≤ T →
      ((γ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR₀
    have hnorm : R₀ ≤ ‖(T : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hR₀pos.le.trans hTR₀)] using hTR₀
    exact ((Classical.choose_spec
      (exists_forall_mem_affineOpen_of_compact hd hi₀ γ.toContinuousMap)).2 s (T : ℂ) hnorm).1
  let R' := max R₀ R
  have hR' : ∀ (s : I) (T : ℝ), min R₀ R' ≤ T →
      ((γ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hT
    exact hR₀ s T (by simpa [R', min_eq_left (le_max_left R₀ R)] using hT)
  have hR'' : ∀ (s : I) (T : ℝ), min R R' ≤ T →
      ((γ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hT
    exact hR s T (by simpa [R', min_eq_left (le_max_right R₀ R)] using hT)
  have h1 := degree_endEvalCircleLoop_eq_of_forall_ge i₀ γ R₀ R' hR'
  have h2 := degree_endEvalCircleLoop_eq_of_forall_ge i₀ γ R R' hR''
  unfold pathEndWind
  refine h1.trans (Eq.trans (Circle.degree_congr _ _ fun _ ↦ rfl) h2.symm)

private lemma pathEndWind_congr_homotopic {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} {γ₀ γ₁ : Path g g} (h : γ₀.Homotopic γ₁) :
    pathEndWind hd hi₀ γ₀ = pathEndWind hd hi₀ γ₁ := by
  obtain ⟨H⟩ := h
  obtain ⟨R, hRpos, hR⟩ :=
    exists_forall_mem_affineOpen_of_compact hd hi₀ H.toContinuousMap
  have hR₀ : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₀ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR
    have hnorm : R ≤ ‖(T : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hRpos.le.trans hTR)] using hTR
    simpa using (hR (0, s) (T : ℂ) hnorm).1
  have hR₁ : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₁ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR
    have hnorm : R ≤ ‖(T : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hRpos.le.trans hTR)] using hTR
    simpa using (hR (1, s) (T : ℂ) hnorm).1
  rw [pathEndWind_eq_degree_of_forall_ge hd hi₀ γ₀ hR₀,
    pathEndWind_eq_degree_of_forall_ge hd hi₀ γ₁ hR₁]
  have hnormR : R ≤ ‖(R : ℂ)‖ := by
    simp [Complex.norm_real, Real.norm_of_nonneg hRpos.le]
  let evalH : ContinuousMap (I × I) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun p ↦ ((H p).val (finitePoint (R : ℂ))).val,
      Hco.continuous_eval_val.comp (H.continuous.prodMk continuous_const)⟩
  have hevalH_mem (p : I × I) : evalH p ∈ Projectivization.affineOpen i₀.succ :=
    (hR p (R : ℂ) hnormR).1
  let denom : ℂ := endChartCoord i₀ (g.val (finitePoint (R : ℂ))).val
  have hdenom : denom ≠ 0 := by
    have h00 : evalH (0, 0) ∈ Projectivization.affineOpen i₀.succ := hevalH_mem (0, 0)
    have heq : evalH (0, 0) = (g.val (finitePoint (R : ℂ))).val := by
      simp [evalH, γ₀.source]
    rw [heq] at h00
    exact endChartCoord_ne_zero i₀ (g.property.finitePoint_mem_affineOpen _) h00
  let F : C(I × I, ℂ) :=
    ⟨fun p ↦ endChartCoord i₀ (evalH p) / denom,
      ((continuousOn_endChartCoord i₀).comp_continuous evalH.continuous hevalH_mem).div_const denom⟩
  refine Circle.degree_eq_of_homotopy_div_norm _ _ F (fun p ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun t ↦ ?_)
  · exact div_ne_zero
      (endChartCoord_ne_zero i₀ ((H p).property.finitePoint_mem_affineOpen _) (hevalH_mem p))
      hdenom
  · simp [F, evalH, denom]
  · simp [F, evalH, denom]
  · simp [F, evalH, denom]

private lemma pathEndWind_refl {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) (g : Hco Y d x) :
    pathEndWind hd hi₀ (Path.refl g) = 0 := by
  obtain ⟨R, hRpos, hR⟩ :=
    exists_forall_mem_affineOpen_of_compact hd hi₀ (Path.refl g).toContinuousMap
  have hR' : ∀ (s : I) (T : ℝ), R ≤ T →
      (((Path.refl g) s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR
    have hnorm : R ≤ ‖(T : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hRpos.le.trans hTR)] using hTR
    exact (hR s (T : ℂ) hnorm).1
  rw [pathEndWind_eq_degree_of_forall_ge hd hi₀ (Path.refl g) hR']
  refine (Circle.degree_congr _ (Path.refl 1) fun s ↦ Circle.ext ?_).trans (Circle.degree_refl 1)
  have h0 := hR' 0 R le_rfl
  have hne : endChartCoord i₀ (g.val (finitePoint (R : ℂ))).val ≠ 0 :=
    endChartCoord_ne_zero i₀ (g.property.finitePoint_mem_affineOpen _) h0
  simp [hne]

private lemma pathEndWind_trans {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ₁ γ₂ : Path g g) :
    pathEndWind hd hi₀ (γ₁.trans γ₂) = pathEndWind hd hi₀ γ₁ + pathEndWind hd hi₀ γ₂ := by
  obtain ⟨R₁, hR₁pos, hR₁⟩ :=
    exists_forall_mem_affineOpen_of_compact hd hi₀ γ₁.toContinuousMap
  obtain ⟨R₂, hR₂pos, hR₂⟩ :=
    exists_forall_mem_affineOpen_of_compact hd hi₀ γ₂.toContinuousMap
  let R := max R₁ R₂
  have hR_one : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₁ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR
    have hnorm : R₁ ≤ ‖(T : ℂ)‖ := by
      have : R₁ ≤ T := (le_max_left R₁ R₂).trans hTR
      simpa [Complex.norm_real, Real.norm_of_nonneg (hR₁pos.le.trans this)] using this
    exact (hR₁ s (T : ℂ) hnorm).1
  have hR_two : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₂ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR
    have hnorm : R₂ ≤ ‖(T : ℂ)‖ := by
      have : R₂ ≤ T := (le_max_right R₁ R₂).trans hTR
      simpa [Complex.norm_real, Real.norm_of_nonneg (hR₂pos.le.trans this)] using this
    exact (hR₂ s (T : ℂ) hnorm).1
  have hR_trans : ∀ (s : I) (T : ℝ), R ≤ T →
      (((γ₁.trans γ₂) s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ := by
    intro s T hTR
    rw [Path.trans_apply]
    split_ifs
    · exact hR_one _ T hTR
    · exact hR_two _ T hTR
  rw [pathEndWind_eq_degree_of_forall_ge hd hi₀ (γ₁.trans γ₂) hR_trans,
    pathEndWind_eq_degree_of_forall_ge hd hi₀ γ₁ hR_one,
    pathEndWind_eq_degree_of_forall_ge hd hi₀ γ₂ hR_two,
    ← Circle.degree_trans]
  refine Circle.degree_congr _ _ fun s ↦ Circle.ext ?_
  simp only [Path.trans_apply, endEvalCircleLoop_coe_apply]
  split_ifs <;> rfl

private noncomputable def endWindAux {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) (g : Hco Y d x) (q : Path.Homotopic.Quotient g g) : Multiplicative ℤ :=
  Quotient.lift (s := Path.Homotopic.setoid g g)
    (fun γ ↦ Multiplicative.ofAdd (pathEndWind hd hi₀ γ))
    (fun _ _ h ↦ congrArg Multiplicative.ofAdd (pathEndWind_congr_homotopic hd hi₀ h))
    q

private lemma endWindAux_mk {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) :
    endWindAux hd hi₀ g (Path.Homotopic.Quotient.mk γ) =
      Multiplicative.ofAdd (pathEndWind hd hi₀ γ) :=
  rfl

/-- The **end-winding homomorphism** `π₁(Hco Y d x, g) →* Multiplicative ℤ` for any `1 ≤ d` and
nonzero coordinate `x i₀ ≠ 0`: it evaluates the normalized chart coordinate `x₀ / x_{i₀.succ}` at
a sufficiently large positive real `R` and takes the oriented circle winding number. -/
noncomputable def endWind {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) (g : Hco Y d x) :
    FundamentalGroup (Hco Y d x) g →* Multiplicative ℤ where
  toFun p := endWindAux hd hi₀ g p.toPath
  map_one' := (endWindAux_mk hd hi₀ (Path.refl g)).trans (by rw [pathEndWind_refl]; rfl)
  map_mul' p q := by
    obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    induction p using Path.Homotopic.Quotient.ind with | mk γ₁ =>
    induction q using Path.Homotopic.Quotient.ind with | mk γ₂ =>
    have hL : endWindAux hd hi₀ g (FundamentalGroup.toPath
        (({ asHom := Path.Homotopic.Quotient.mk γ₁ } : FundamentalGroup (Hco Y d x) g) *
          { asHom := Path.Homotopic.Quotient.mk γ₂ })) =
        Multiplicative.ofAdd (pathEndWind hd hi₀ (γ₂.trans γ₁)) :=
      endWindAux_mk hd hi₀ (γ₂.trans γ₁)
    have h1 : endWindAux hd hi₀ g (FundamentalGroup.toPath
        ({ asHom := Path.Homotopic.Quotient.mk γ₁ } : FundamentalGroup (Hco Y d x) g)) =
        Multiplicative.ofAdd (pathEndWind hd hi₀ γ₁) :=
      endWindAux_mk hd hi₀ γ₁
    have h2 : endWindAux hd hi₀ g (FundamentalGroup.toPath
        ({ asHom := Path.Homotopic.Quotient.mk γ₂ } : FundamentalGroup (Hco Y d x) g)) =
        Multiplicative.ofAdd (pathEndWind hd hi₀ γ₂) :=
      endWindAux_mk hd hi₀ γ₂
    rw [hL, h1, h2, pathEndWind_trans, ← ofAdd_add, add_comm]

/-- Computing `endWind` on a representative loop `γ` from any radius `R` beyond which
`(γ s) [T : 1]` remains in `affineOpen i₀.succ` for all real `T ≥ R`. -/
theorem endWind_fromPath_eq_degree {n d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) {R : ℝ}
    (hR : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ s).val (finitePoint (T : ℂ))).val ∈ Projectivization.affineOpen i₀.succ) :
    endWind hd hi₀ g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd
        (Circle.degree (endEvalCircleLoop i₀ γ (R : ℂ) fun s ↦ hR s R le_rfl)) := by
  unfold endWind
  simp only [MonoidHom.coe_mk]
  exact (endWindAux_mk hd hi₀ γ).trans
    (congrArg Multiplicative.ofAdd (pathEndWind_eq_degree_of_forall_ge hd hi₀ γ hR))

/-- On the escaping Fermat loop, the reciprocal normal coordinate `x₀ / x₁ = a_s(R)⁻¹` reverses
orientation, so `endWind` takes the value `-1`. -/
theorem endWind_fermatEscapingLoop (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    endWind hd (by simp : fermatLeadingVector ζ 0 ≠ 0) (fermatRefMap ζ hζ d hd)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fermatEscapingLoop ζ hζ d hd))) =
      Multiplicative.ofAdd (-1) := by
  have hR : ∀ (s : I) (T : ℝ), (1 : ℝ) ≤ T →
      (((fermatEscapingLoop ζ hζ d hd s).val (finitePoint (T : ℂ))).val) ∈
        Projectivization.affineOpen (0 : Fin 40).succ := by
    intro s T hT1
    rw [fermatEscapingLoop_finitePoint, Projectivization.mk_mem_affineOpen_iff]
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa [escapingCoeff, Circle.coe_ne_zero] using pow_ne_zero d hTne
  rw [endWind_fromPath_eq_degree hd _ (fermatEscapingLoop ζ hζ d hd) hR]
  have hdeg :
      Circle.degree (endEvalCircleLoop 0 (fermatEscapingLoop ζ hζ d hd) ((1 : ℝ) : ℂ)
        fun s ↦ hR s 1 le_rfl) =
        Circle.degree (shrinkingPhaseLoop (escapingRadius 1) (escapingRadius_pos 1)
          ((escapingRadius_le 1).trans (by norm_num))).inv := by
    refine Circle.degree_congr _ _ fun s ↦ Circle.ext ?_
    have hnum :
        endChartCoord 0 (((fermatEscapingLoop ζ hζ d hd s).val (finitePoint ((1 : ℝ) : ℂ))).val) =
          (shrinkingPhase s.val (escapingRadius 1) : ℂ)⁻¹ := by
      rw [Complex.ofReal_one, fermatEscapingLoop_finitePoint, endChartCoord_mk]
      simp [escapingCoeff]
    have hden :
        endChartCoord 0 (((fermatRefMap ζ hζ d hd).val (finitePoint ((1 : ℝ) : ℂ))).val) = 1 := by
      rw [Complex.ofReal_one, fermatRefMap_finitePoint, endChartCoord_mk]
      simp
    simp only [endEvalCircleLoop_coe_apply, Complex.ofReal_one] at hnum hden ⊢
    rw [hnum, hden]
    simp
  rw [hdeg, Circle.degree_inv, degree_shrinkingPhaseLoop]

/-- The end-winding homomorphism at the Fermat reference basepoint is surjective onto
`Multiplicative ℤ` for every `d ≥ 1` and `ζ³ = -1`. -/
theorem surjective_endWind_fermat (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    Function.Surjective
      (endWind hd (by simp : fermatLeadingVector ζ 0 ≠ 0) (fermatRefMap ζ hζ d hd)) := by
  intro m
  let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fermatEscapingLoop ζ hζ d hd))
  refine ⟨γ ^ (-m.toAdd), ?_⟩
  rw [map_zpow, endWind_fermatEscapingLoop, ← ofAdd_zsmul]
  simp

/-- The left conjunct of `compactOpen_germ_obstruction`: for `d = 2` and `ζ³ = -1`, the
compact-open germ space `Hco fermatCubicClosure 2 (fermatLeadingVector ζ)` admits a basepoint
whose fundamental group surjects onto `Multiplicative ℤ`. -/
theorem exists_surjective_fundamentalGroup_fermat (ζ : ℂ) (hζ : ζ ^ 3 = -1) :
    ∃ g : Hco fermatCubicClosure 2 (fermatLeadingVector ζ),
      ∃ φ : FundamentalGroup (Hco fermatCubicClosure 2 (fermatLeadingVector ζ)) g →*
        Multiplicative ℤ, Function.Surjective φ :=
  ⟨fermatRefMap ζ hζ 2 (by decide),
    endWind (by decide) (by simp : fermatLeadingVector ζ 0 ≠ 0) (fermatRefMap ζ hζ 2 (by decide)),
    surjective_endWind_fermat ζ hζ 2 (by decide)⟩

end TauCeti
