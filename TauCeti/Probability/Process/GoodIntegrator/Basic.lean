/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Process.SimpleProcess.Restrict

/-!
# Good integrators

A process `X` is a *good integrator* for a continuous bilinear map `B` if, at every time `t`, the
elementary integrals `(V ●[B] X) t` of the simple processes `V` bounded by `1` are bounded in
probability. In other words, the elementary integral at time `t` is continuous from the simple
processes, with the uniform norm, to the random variables, with convergence in probability. This is
the least one can ask of an integrator for which a stochastic integral satisfies a dominated
convergence theorem. The Bichteler–Dellacherie theorem states that, among adapted càdlàg real
processes, the good integrators are exactly the semimartingales.

The definition involves neither adaptedness nor path regularity of `X`, and no hypothesis on the
measure or on the filtration. Two properties which are deep for semimartingales are elementary for
good integrators: they pass to smaller filtrations and to absolutely continuous finite measures.

## Main definitions

* `TauCeti.IsGoodIntegrator B X 𝓕 P`: `X` is a good integrator for `B`.

## Main statements

* `TauCeti.isGoodIntegrator_iff_isBoundedInProbabilityAlong`: for a finite measure, `X` is a good
  integrator exactly when, at each time, the family of its elementary integrals against simple
  processes bounded by `1` is bounded in probability.
* `TauCeti.IsGoodIntegrator.add`, `TauCeti.IsGoodIntegrator.const_smul`,
  `TauCeti.IsGoodIntegrator.congr`, `TauCeti.isGoodIntegrator_sub_const_iff`: good integrators form
  a vector space, stable under indistinguishability, and only the increments of the process matter.
* `TauCeti.isGoodIntegrator_continuousLinearMap_comp_iff`: `L ∘ X` is a good integrator for `B`
  exactly when `X` is one for `(v, x) ↦ B v (L x)`.
* `TauCeti.IsGoodIntegrator.of_le`: a good integrator for a filtration is a good integrator for
  every smaller one.
* `TauCeti.IsGoodIntegrator.of_absolutelyContinuous`: a good integrator under `P` is a good
  integrator under every finite measure `Q ≪ P`.
* `TauCeti.isGoodIntegrator_nat`: on `ℕ`, every process with almost everywhere strongly measurable
  values is a good integrator for every `B`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The definition `IsGoodIntegrator` and `IsGoodIntegrator.exists_nonneg` are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/GoodIntegrator.lean` by Rémy Degenne. The stability under
smaller filtrations and absolutely continuous measures is also proved there, in
`BrownianMotion/BichtelerDellacherie/Corollaries.lean` by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

open scoped SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F}
  {𝓕 𝓖 : Filtration ι mΩ} {P Q : Measure Ω}

/-- A process `X` is a **good integrator** for the continuous bilinear map `B` if, at every time
`t`, the elementary integrals `(V ●[B] X) t` of the simple processes `V` bounded by `1` are bounded
in probability: for every `ε > 0` there is `C` with `P {‖(V ●[B] X) t‖ ≥ C} ≤ ε` for all such
`V`. -/
def IsGoodIntegrator (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : Prop :=
  ∀ t, ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
    P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε

/-- Unfolding `IsGoodIntegrator`. -/
theorem isGoodIntegrator_iff : IsGoodIntegrator B X 𝓕 P ↔
    ∀ t, ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε :=
  Iff.rfl

/-- The bound in the definition of a good integrator can be chosen nonnegative. -/
theorem IsGoodIntegrator.exists_nonneg (hX : IsGoodIntegrator B X 𝓕 P) (t : ι) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε := by
  obtain ⟨C, hC⟩ := hX t ε hε
  exact ⟨max C 0, le_max_right _ _, fun V hV ↦ (measure_mono fun ω hω ↦
    (le_max_left C 0).trans hω).trans (hC V hV)⟩

/-- For a finite measure, `X` is a good integrator exactly when, at every time, the family of the
elementary integrals of the simple processes bounded by `1` is bounded in probability, uniformly
over the family. -/
theorem isGoodIntegrator_iff_isBoundedInProbabilityAlong [IsFiniteMeasure P] :
    IsGoodIntegrator B X 𝓕 P ↔ ∀ t, IsBoundedInProbabilityAlong
      (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ 1} ↦ P) (fun V ↦ (V.val ●[B] X) t) ⊤ := by
  refine forall_congr' fun t ↦ ⟨fun h ↦ isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_,
    fun h ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨max C 1, by positivity, Filter.eventually_top.2 fun V ↦ ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal hε.le
      ((measure_mono fun ω hω ↦ (le_max_left C 1).trans (le_of_lt hω)).trans (hC V.val V.property))
  · rcases eq_or_ne ε ∞ with rfl | hε'
    · exact ⟨0, fun _ _ ↦ le_top⟩
    obtain ⟨C, _, hC⟩ :=
      isBoundedInProbabilityAlong_iff.1 h ε.toReal (ENNReal.toReal_pos hε.ne' hε')
    refine ⟨C + 1, fun V hV ↦ (measure_mono (t := {ω | C < ‖(V ●[B] X) t ω‖})
      fun ω hω ↦ (lt_add_one C).trans_le hω).trans ?_⟩
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hε').1
      (Filter.eventually_top.1 hC ⟨V, hV⟩)

/-! ### Operations on the integrator -/

/-- A process constant in time is a good integrator. -/
@[simp]
theorem isGoodIntegrator_const (c : Ω → F) : IsGoodIntegrator B (fun _ : ι ↦ c) 𝓕 P :=
  fun _ _ _ ↦ ⟨1, fun V _ ↦ by simp [not_le.2 one_pos]⟩

@[simp]
theorem isGoodIntegrator_zero : IsGoodIntegrator B (0 : ι → Ω → F) 𝓕 P :=
  isGoodIntegrator_const 0

/-- A process indistinguishable from a good integrator is a good integrator. -/
theorem IsGoodIntegrator.congr (hX : IsGoodIntegrator B X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    IsGoodIntegrator B Y 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX t ε hε
  refine ⟨C, fun V hV ↦ (measure_mono_ae ?_).trans (hC V hV)⟩
  filter_upwards [h] with ω hω h'
  rwa [V.integral_apply_congr fun s _ ↦ hω s]

/-- The sum of two good integrators is a good integrator. -/
theorem IsGoodIntegrator.add (hX : IsGoodIntegrator B X 𝓕 P) (hY : IsGoodIntegrator B Y 𝓕 P) :
    IsGoodIntegrator B (X + Y) 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX t (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨D, hD⟩ := hY t (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨C + D, fun V hV ↦ ?_⟩
  calc P {ω | C + D ≤ ‖(V ●[B] (X + Y)) t ω‖}
      ≤ P ({ω | C ≤ ‖(V ●[B] X) t ω‖} ∪ {ω | D ≤ ‖(V ●[B] Y) t ω‖}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [SimpleProcess.integral_add_right, Pi.add_apply, Set.mem_ofPred_eq,
          Set.mem_union] at hω ⊢
        by_contra! h
        linarith [norm_add_le ((V ●[B] X) t ω) ((V ●[B] Y) t ω)]
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add (hC V hV) (hD V hV))
    _ = ε := ENNReal.add_halves ε

/-- A scalar multiple of a good integrator is a good integrator. -/
theorem IsGoodIntegrator.const_smul (hX : IsGoodIntegrator B X 𝓕 P) (c : ℝ) :
    IsGoodIntegrator B (c • X) 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX t ε hε
  refine ⟨‖c‖ * C + 1, fun V hV ↦ (measure_mono fun ω hω ↦ ?_).trans (hC V hV)⟩
  simp only [SimpleProcess.integral_smul_right, Pi.smul_apply, norm_smul,
    Set.mem_ofPred_eq] at hω ⊢
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h.le (norm_nonneg c)]

/-- The opposite of a good integrator is a good integrator. -/
theorem IsGoodIntegrator.neg (hX : IsGoodIntegrator B X 𝓕 P) : IsGoodIntegrator B (-X) 𝓕 P := by
  simpa using hX.const_smul (-1)

/-- The difference of two good integrators is a good integrator. -/
theorem IsGoodIntegrator.sub (hX : IsGoodIntegrator B X 𝓕 P) (hY : IsGoodIntegrator B Y 𝓕 P) :
    IsGoodIntegrator B (X - Y) 𝓕 P := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- Adding a random variable to all the values of a process does not change whether it is a good
integrator. -/
@[simp]
theorem isGoodIntegrator_add_const_iff (c : Ω → F) :
    IsGoodIntegrator B (fun t ω ↦ X t ω + c ω) 𝓕 P ↔ IsGoodIntegrator B X 𝓕 P := by
  simp only [isGoodIntegrator_iff, SimpleProcess.integral_add_const_right]

/-- Subtracting a random variable from all the values of a process, for instance its initial value,
does not change whether it is a good integrator. -/
@[simp]
theorem isGoodIntegrator_sub_const_iff (c : Ω → F) :
    IsGoodIntegrator B (fun t ω ↦ X t ω - c ω) 𝓕 P ↔ IsGoodIntegrator B X 𝓕 P := by
  simp only [isGoodIntegrator_iff, SimpleProcess.integral_sub_const_right]

/-- The image of `X` under a continuous linear map `L` is a good integrator for `B` if and only if
`X` is a good integrator for the bilinear map `(v, x) ↦ B v (L x)`. -/
theorem isGoodIntegrator_continuousLinearMap_comp_iff {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {B : E →L[ℝ] F' →L[ℝ] G} (L : F →L[ℝ] F') :
    IsGoodIntegrator B (fun t ω ↦ L (X t ω)) 𝓕 P ↔
      IsGoodIntegrator (B.bilinearComp (.id ℝ E) L) X 𝓕 P := by
  simp only [isGoodIntegrator_iff, SimpleProcess.integral_continuousLinearMap_comp]

/-! ### Changes of filtration and of measure -/

/-- A good integrator for a filtration is a good integrator for every smaller filtration. -/
theorem IsGoodIntegrator.of_le (hX : IsGoodIntegrator B X 𝓕 P) (h : 𝓖 ≤ 𝓕) :
    IsGoodIntegrator B X 𝓖 P := fun t ε hε ↦
  (hX t ε hε).imp fun C hC V hV ↦ by simpa using hC (V.ofLE h) (by simpa using hV)

/-- A good integrator under `P` is a good integrator under every finite measure `Q ≪ P`. -/
theorem IsGoodIntegrator.of_absolutelyContinuous [IsFiniteMeasure Q]
    (hX : IsGoodIntegrator B X 𝓕 P) (hQP : Q ≪ P) : IsGoodIntegrator B X 𝓕 Q := fun t ε hε ↦ by
  obtain ⟨δ, hδ, hPQ⟩ := hQP.exists_pos_measure_lt_of_measure_lt hε.ne'
  obtain ⟨δ', hδ', hδδ'⟩ := exists_between hδ
  obtain ⟨C, hC⟩ := hX t δ' hδ'
  exact ⟨C, fun V hV ↦ (hPQ _ ((hC V hV).trans_lt hδδ')).le⟩

/-! ### Discrete time -/

/-- On `ℕ`, every process with almost everywhere strongly measurable values is a good integrator
for every `B`: the elementary integral at time `n` of a simple process bounded by `1` is at most
`‖B‖ * ∑ k < n, ‖X (k + 1) - X k‖`. -/
theorem isGoodIntegrator_nat [IsFiniteMeasure P] {X : ℕ → Ω → F} {𝓕 : Filtration ℕ mΩ}
    (hX : ∀ n, AEStronglyMeasurable (X n) P) : IsGoodIntegrator B X 𝓕 P := by
  refine isGoodIntegrator_iff_isBoundedInProbabilityAlong.2 fun n ↦
    isBoundedInProbabilityAlong_of_ae_exists_forall_norm_le (fun ⟨V, _⟩ ↦ ?_) (.of_forall fun ω ↦
      ⟨‖B‖ * ∑ k ∈ Finset.range n, ‖X (k + 1) ω - X k ω‖, fun ⟨V, hV⟩ ↦ ?_⟩)
  · exact (V.memLp_integral_apply (p := 0) fun s _ ↦
      memLp_zero_iff.2 ⟨hX s, measure_lt_top _ _⟩).aestronglyMeasurable.norm.aemeasurable
  induction n with
  | zero => simpa using congrFun (V.integral_bot (B := B) X) ω
  | succ n ih =>
    -- the increment of the integral over `(n, n + 1]` is `B (V (n + 1)) (X (n + 1) - X n)`
    have hincr : (V ●[B] X) (n + 1) ω - (V ●[B] X) n ω =
        B (V (n + 1) ω) (X (n + 1) ω - X n ω) := by
      rw [SimpleProcess.integral_apply, SimpleProcess.integral_apply,
        SimpleProcess.apply_of_ne_bot _ (by simp), ← Finset.sum_sub_distrib, map_sum,
        _root_.sum_apply]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp := V.le_of_mem_support_value p hp
      rw [← map_sub, Set.indicator_apply]
      split_ifs with h
      · rw [Set.mem_Ioc] at h
        rw [min_eq_right h.2, min_eq_left (by omega), min_eq_right (by omega),
          min_eq_left (by omega), sub_sub_sub_cancel_right]
      · rw [Set.mem_Ioc] at h
        rcases le_or_gt p.2 n with h₂ | h₂
        · simp [min_eq_left (show p.2 ≤ n + 1 by omega), min_eq_left (show p.1 ≤ n + 1 by omega),
            min_eq_left h₂, min_eq_left (hp.trans h₂)]
        · simp [min_eq_right (show n + 1 ≤ p.2 by omega), min_eq_right (show n + 1 ≤ p.1 by omega),
            min_eq_right h₂.le, min_eq_right (show n ≤ p.1 by omega)]
    rw [Finset.sum_range_succ, mul_add, ← sub_add_cancel ((V ●[B] X) (n + 1) ω), hincr, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ih ((B.le_opNorm₂ _ _).trans ?_))
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg B) (hV _ _)

end TauCeti
