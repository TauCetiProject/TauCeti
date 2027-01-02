/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Process.SimpleProcess.Map

/-!
# Good integrators

A process `X` is a *good integrator* for a continuous bilinear map `B` if, at every time `t`, the
elementary integrals `(V ●[B] X) t` of the simple processes `V` bounded by `1` are bounded in
probability for a measure `P`, which need not be finite. Here and below, *bounded in probability*
means a tail bound for `P` as an `ℝ≥0∞`-valued outer measure: for every `ε > 0` there is `C` with
`P {‖(V ●[B] X) t‖ ≥ C} ≤ ε` for all such `V`. The predicate
`TauCeti.IsBoundedInProbabilityAlong` instead reads measures through `Measure.real`, which is `0`
on sets of infinite measure, so it can hold for tails of infinite measure. The two conditions are
therefore identified only for finite `P`.

Being a good integrator is the least one can ask of an integrator for which the elementary integral
has an extension satisfying a dominated convergence theorem. The classical Bichteler–Dellacherie
theorem states that, for a probability measure and a filtration satisfying the usual conditions, an
adapted càdlàg real process is a semimartingale if and only if it is a good integrator for the
multiplication `ContinuousLinearMap.mul ℝ ℝ`. The pairing matters: every process is a good
integrator for `B = 0`.

The definition involves neither measurability, adaptedness nor path regularity of `X`, and no
hypothesis on the measure or on the filtration. Two stability properties which are deep for
semimartingales are elementary for good integrators. A good integrator remains one for every smaller
filtration, whether or not it is adapted to it; the corresponding statement for semimartingales
(Stricker's theorem) requires the process to be adapted to the smaller filtration. A good integrator
also remains one under every absolutely continuous finite measure.

## Main definitions

* `ContinuousLinearMap.IsGoodIntegrator B X 𝓕 P`: `X` is a good integrator for `B`.

## Main statements

* `ContinuousLinearMap.isGoodIntegrator_iff_isBoundedInProbabilityAlong`: for a finite measure, `X`
  is a good integrator exactly when, at each time, the family of its elementary integrals against
  simple processes bounded by `1` is bounded in probability.
* `ContinuousLinearMap.IsGoodIntegrator.exists_nonneg_of_norm_le`: the integrals of the simple
  processes bounded by any constant `c` then satisfy the same tail bound.
* `ContinuousLinearMap.IsGoodIntegrator.add`, `ContinuousLinearMap.IsGoodIntegrator.const_smul`,
  `ContinuousLinearMap.IsGoodIntegrator.congr_ae`,
  `ContinuousLinearMap.isGoodIntegrator_sub_const_iff`: good integrators form a vector space, stable
  under almost sure equality at each time, and only the increments of the process matter.
* `ContinuousLinearMap.IsGoodIntegrator.comp_left`, `ContinuousLinearMap.isGoodIntegrator_comp_iff`:
  linear changes of the integrand and of the integrator.
* `ContinuousLinearMap.isGoodIntegrator_id_iff_mul`: for a real process, the integrands with values
  in the dual of `ℝ`, paired by evaluation, and the real integrands, paired by multiplication,
  define the same good integrators.
* `ContinuousLinearMap.IsGoodIntegrator.of_le`: a good integrator for a filtration is a good
  integrator for every smaller one.
* `ContinuousLinearMap.IsGoodIntegrator.of_absolutelyContinuous`: a good integrator under `P` is a
  good integrator under every finite measure `Q ≪ P`.
* `ContinuousLinearMap.isGoodIntegrator_nat`: for a finite measure, every process on `ℕ` whose
  norms are almost everywhere measurable is a good integrator for every `B`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The definition `IsGoodIntegrator`, and `IsGoodIntegrator.exists_nonneg` and
`IsGoodIntegrator.comp_left` (there for maps of norm at most `1`), are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/GoodIntegrator.lean` by Rémy Degenne. The stability under
smaller filtrations and absolutely continuous measures is also proved there, in
`BrownianMotion/BichtelerDellacherie/Corollaries.lean` by Rémy Degenne.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal TauCeti.SimpleProcess

namespace ContinuousLinearMap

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

namespace IsGoodIntegrator

/-- The bound in the definition of a good integrator can be chosen nonnegative. -/
theorem exists_nonneg (hX : IsGoodIntegrator B X 𝓕 P) (t : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε := by
  obtain ⟨C, hC⟩ := hX t ε hε
  exact ⟨max C 0, le_max_right _ _, fun V hV ↦ (measure_mono fun ω hω ↦
    (le_max_left C 0).trans hω).trans (hC V hV)⟩

/-- The tail bound defining a good integrator holds for the simple processes bounded by any constant
`c`, not only by `1`: at every time `t` and for every `ε > 0`, there is `C ≥ 0` with
`P {‖(V ●[B] X) t‖ ≥ C} ≤ ε` for all simple processes `V` bounded by `c`. -/
theorem exists_nonneg_of_norm_le (hX : IsGoodIntegrator B X 𝓕 P) (c : ℝ) (t : ι) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ c) →
      P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε := by
  obtain ⟨C, hC₀, hC⟩ := hX.exists_nonneg t hε
  have hc : 0 < max c 1 := lt_max_of_lt_right one_pos
  refine ⟨max c 1 * C, by positivity, fun V hV ↦ ?_⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (hC ((max c 1)⁻¹ • V) fun s ω ↦ ?_)
  · rw [Set.mem_ofPred_eq] at hω ⊢
    rwa [SimpleProcess.integral_smul_left, Pi.smul_apply, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hc]
  · rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ hc]
    exact (hV s ω).trans (le_max_left c 1)

end IsGoodIntegrator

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

namespace IsGoodIntegrator

/-- A process which is almost everywhere equal to a good integrator at each time is a good
integrator. In particular, so is a process indistinguishable from a good integrator. -/
theorem congr_ae (hX : IsGoodIntegrator B X 𝓕 P) (h : ∀ t, X t =ᵐ[P] Y t) :
    IsGoodIntegrator B Y 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX t ε hε
  refine ⟨C, fun V hV ↦ (measure_mono_ae ?_).trans (hC V hV)⟩
  filter_upwards [V.integral_apply_congr_ae (B := B) fun s (_ : s ≤ t) ↦ h s] with ω hω hC
  rwa [hω]

/-- The sum of two good integrators is a good integrator. -/
protected theorem add (hX : IsGoodIntegrator B X 𝓕 P) (hY : IsGoodIntegrator B Y 𝓕 P) :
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
protected theorem const_smul (hX : IsGoodIntegrator B X 𝓕 P) (c : ℝ) :
    IsGoodIntegrator B (c • X) 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX t ε hε
  refine ⟨‖c‖ * C + 1, fun V hV ↦ (measure_mono fun ω hω ↦ ?_).trans (hC V hV)⟩
  simp only [SimpleProcess.integral_smul_right, Pi.smul_apply, norm_smul,
    Set.mem_ofPred_eq] at hω ⊢
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h.le (norm_nonneg c)]

/-- The opposite of a good integrator is a good integrator. -/
protected theorem neg (hX : IsGoodIntegrator B X 𝓕 P) : IsGoodIntegrator B (-X) 𝓕 P := by
  simpa using hX.const_smul (-1)

/-- The difference of two good integrators is a good integrator. -/
protected theorem sub (hX : IsGoodIntegrator B X 𝓕 P) (hY : IsGoodIntegrator B Y 𝓕 P) :
    IsGoodIntegrator B (X - Y) 𝓕 P := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

end IsGoodIntegrator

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

/-! ### Changes of the bilinear map -/

/-- A good integrator for `B` is a good integrator for the bilinear map `(v, x) ↦ B (L v) x`, for
every continuous linear map `L`. -/
theorem IsGoodIntegrator.comp_left {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hX : IsGoodIntegrator B X 𝓕 P) (L : E' →L[ℝ] E) : IsGoodIntegrator (B.comp L) X 𝓕 P := by
  intro t ε hε
  obtain ⟨C, -, hC⟩ := hX.exists_nonneg_of_norm_le ‖L‖ t hε
  refine ⟨C, fun V hV ↦ ?_⟩
  rw [← SimpleProcess.integral_map]
  refine hC (V.map L) fun s ω ↦ ?_
  rw [SimpleProcess.coe_map]
  exact L.le_of_opNorm_le_of_le le_rfl (hV s ω) |>.trans_eq (mul_one _)

/-- The image of `X` under a continuous linear map `L` is a good integrator for `B` if and only if
`X` is a good integrator for the bilinear map `(v, x) ↦ B v (L x)`. -/
theorem isGoodIntegrator_comp_iff {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {B : E →L[ℝ] F' →L[ℝ] G} (L : F →L[ℝ] F') :
    IsGoodIntegrator B (fun t ω ↦ L (X t ω)) 𝓕 P ↔
      IsGoodIntegrator (B.bilinearComp (.id ℝ E) L) X 𝓕 P := by
  simp only [isGoodIntegrator_iff, SimpleProcess.integral_continuousLinearMap_comp]

/-- A real process is a good integrator for the integrands with values in the dual of `ℝ`, paired by
evaluation, if and only if it is one for the real integrands, paired by multiplication. -/
theorem isGoodIntegrator_id_iff_mul {X : ι → Ω → ℝ} :
    IsGoodIntegrator (.id ℝ (ℝ →L[ℝ] ℝ)) X 𝓕 P ↔ IsGoodIntegrator (.mul ℝ ℝ) X 𝓕 P := by
  refine ⟨fun h ↦ by simpa only [id_comp] using h.comp_left (.mul ℝ ℝ), fun h ↦ ?_⟩
  convert h.comp_left (.apply ℝ ℝ (1 : ℝ)) using 1
  ext
  simp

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

/-- For a finite measure, every process on `ℕ` whose norms are almost everywhere measurable is a
good integrator for every `B`. The values themselves need not be measurable. -/
theorem isGoodIntegrator_nat [IsFiniteMeasure P] {X : ℕ → Ω → F} {𝓕 : Filtration ℕ mΩ}
    (hX : ∀ n, AEMeasurable (fun ω ↦ ‖X n ω‖) P) : IsGoodIntegrator B X 𝓕 P := by
  refine isGoodIntegrator_iff_isBoundedInProbabilityAlong.2 fun n ↦ ?_
  -- `Z` bounds the elementary integrals at time `n` of all the simple processes bounded by `1`
  let Z : Ω → ℝ := fun ω ↦ ‖B‖ * ∑ k ∈ Finset.range n, (‖X (k + 1) ω‖ + ‖X k ω‖)
  have hZ : AEMeasurable Z P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX (k + 1)).add (hX k)).const_mul _
  refine (isBoundedInProbabilityAlong_of_ae_exists_forall_norm_le (X := fun _ ↦ Z)
    (fun _ ↦ hZ.norm) (.of_forall fun ω ↦ ⟨‖Z ω‖, fun _ ↦ le_rfl⟩)).mono
      (.of_forall fun ⟨V, hV⟩ ↦ .of_forall fun ω ↦ ?_)
  refine le_trans ?_ (Real.le_norm_self _)
  simp only [Z, V.integral_apply_eq_sum_range, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ ↦ (B.le_opNorm₂ _ _).trans ?_
  gcongr
  · exact mul_le_of_le_one_right (norm_nonneg B) (hV _ _)
  · exact norm_sub_le _ _

end ContinuousLinearMap
