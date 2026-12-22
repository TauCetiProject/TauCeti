/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Compact
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separation

/-!
# Equilibrium states and tangent functionals to the pressure

Let `T` be a continuous map of a compact metric space with finite topological entropy. A probability
`ν` is a *tangent functional* to the pressure at the continuous potential `φ` if
`∫ ψ dν ≤ P(T, φ + ψ) - P(T, φ)` for every continuous `ψ`.

Every equilibrium state of `φ` is a tangent functional
(`TauCeti.IsEquilibriumState.integral_le_toReal_topologicalPressure_sub`). A tangent functional is
invariant under `T`, because coboundaries do not change the pressure
(`TauCeti.mem_invariantProbabilities_of_forall_integral_le`). If the entropy is upper semicontinuous
on the invariant probabilities, the tangent functionals are exactly the equilibrium states
(`TauCeti.isEquilibriumState_iff_forall_integral_le`).

For the last statement let `ν` be a tangent functional, `ψ` a continuous function, and `μ_t` an
equilibrium state of `φ + t ψ` for `t > 0`. The tangent inequality for `t ψ` gives
`∫ ψ dν ≤ ∫ ψ dμ_t`. A limit point of `μ_t` as `t → 0` is an equilibrium state of `φ`, so no
continuous function separates `ν` from the convex compact set of equilibrium states of `φ`.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Theorems 9.14 and 9.15.
-/

public section

open Dynamics MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} {φ : C(X, ℝ)} {ν : ProbabilityMeasure X}

omit [MeasurableSpace X] [BorelSpace X] in
/-- With finite topological entropy, the pressure of a continuous potential is a real number. -/
private theorem coe_toReal_topologicalPressure [Nonempty X] (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) :
    ((topologicalPressure T φ).toReal : EReal) = topologicalPressure T φ :=
  EReal.coe_toReal (fun h ↦ hfin.ne ((topologicalPressure_continuousMap_eq_top_iff T φ).1 h))
    (topologicalPressure_ne_bot_of_nonempty T φ)

/-- **Equilibrium states are tangent functionals to the pressure** when the topological entropy is
finite. -/
theorem IsEquilibriumState.integral_le_toReal_topologicalPressure_sub (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤) (h : IsEquilibriumState T φ ν) (ψ : C(X, ℝ)) :
    ∫ x, ψ x ∂(ν : Measure X) ≤
      (topologicalPressure T (φ + ψ)).toReal - (topologicalPressure T φ).toReal := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have hle := measureEntropy_add_integral_le_topologicalPressure
    (TauCeti.mem_invariantProbabilities.1 h.mem_invariantProbabilities) hT (φ + ψ).continuous
  have hsum : ∫ x, (φ + ψ) x ∂(ν : Measure X) =
      ∫ x, φ x ∂(ν : Measure X) + ∫ x, ψ x ∂(ν : Measure X) :=
    integral_add (φ.integrable _) (ψ.integrable _)
  rw [hsum, EReal.coe_add, ← add_assoc, ← h.pressure_eq, ← coe_toReal_topologicalPressure φ hfin,
    ← coe_toReal_topologicalPressure (φ + ψ) hfin, ← EReal.coe_add, EReal.coe_le_coe_iff,
    FunLike.coe_add] at hle
  linarith

/-- **Tangent functionals are invariant.** A probability `ν` with
`∫ ψ dν ≤ P(T, φ + ψ) - P(T, φ)` for every continuous `ψ` is `T`-invariant. -/
theorem mem_invariantProbabilities_of_forall_integral_le (hT : Continuous T)
    (h : ∀ ψ : C(X, ℝ), ∫ x, ψ x ∂(ν : Measure X) ≤
      (topologicalPressure T (φ + ψ)).toReal - (topologicalPressure T φ).toReal) :
    ν ∈ invariantProbabilities T := by
  let S : C(X, X) := ⟨T, hT⟩
  have hle (ψ : C(X, ℝ)) : ∫ x, ψ (T x) ∂(ν : Measure X) ≤ ∫ x, ψ x ∂(ν : Measure X) := by
    have h' := h (ψ.comp S - ψ)
    have hp := topologicalPressure_add_coboundary_continuousMap T φ ψ
    have hi : ∫ x, (ψ.comp S - ψ) x ∂(ν : Measure X) =
        ∫ x, ψ (T x) ∂(ν : Measure X) - ∫ x, ψ x ∂(ν : Measure X) :=
      integral_sub ((ψ.comp S).integrable _) (ψ.integrable _)
    have hc : (⇑φ + ⇑(ψ.comp S - ψ) : X → ℝ) = φ + (ψ ∘ T - ψ) := rfl
    rw [hi, hc, hp, sub_self] at h'
    exact sub_nonpos.1 h'
  refine mem_invariantProbabilities.2 ⟨hT.measurable, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  refine le_antisymm (hle g.toContinuousMap) ?_
  have hneg := hle (-g.toContinuousMap)
  simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at hneg
  exact neg_le_neg_iff.1 hneg

omit [BorelSpace X] in
/-- The mean of a continuous function against a probability is at most its norm in absolute
value. -/
private theorem abs_integral_le_norm (ψ : C(X, ℝ)) (η : ProbabilityMeasure X) :
    |∫ x, ψ x ∂(η : Measure X)| ≤ ‖ψ‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := (η : Measure X))
    (Filter.Eventually.of_forall ψ.norm_coe_le_norm)

/-- Let the entropy be upper semicontinuous and finite, and let `ν` be a tangent functional to the
pressure at `φ`. An equilibrium state `μ` of `φ + t ψ` has `∫ ψ dν ≤ ∫ ψ dμ`, and its free energy
for `φ` is at least `P(T, φ) - 2 ‖ψ‖ t`. -/
private theorem exists_le_measureEntropy_add_integral (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T))
    (h : ∀ ψ : C(X, ℝ), ∫ x, ψ x ∂(ν : Measure X) ≤
      (topologicalPressure T (φ + ψ)).toReal - (topologicalPressure T φ).toReal) (ψ : C(X, ℝ))
    {t : ℝ} (ht : 0 < t) :
    ∃ μ ∈ invariantProbabilities T,
      (((topologicalPressure T φ).toReal - 2 * ‖ψ‖ * t : ℝ) : EReal) ≤
        (measureEntropy (μ : Measure X) T : EReal) + (∫ x, φ x ∂(μ : Measure X)) ∧
      ∫ x, ψ x ∂(ν : Measure X) ≤ ∫ x, ψ x ∂(μ : Measure X) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  obtain ⟨μ, hμ⟩ := exists_isEquilibriumState hT (φ + t • ψ) husc
  obtain ⟨hinv, hreal⟩ := (isEquilibriumState_iff_toReal _ hfin).1 hμ
  have hent : (measureEntropy (μ : Measure X) T : EReal) =
      ((measureEntropy (μ : Measure X) T).toReal : EReal) :=
    (EReal.coe_ennreal_toReal (measureEntropy_ne_top_of_coverEntropy_lt_top
      (mem_invariantProbabilities.1 hinv) hfin)).symm
  have hsum : ∫ x, (φ + t • ψ) x ∂(μ : Measure X) =
      ∫ x, φ x ∂(μ : Measure X) + t * ∫ x, ψ x ∂(μ : Measure X) := by
    rw [← integral_const_mul]
    exact integral_add (φ.integrable _) ((ψ.integrable _).const_mul _)
  have htan := h (t • ψ)
  have hν : ∫ x, (t • ψ) x ∂(ν : Measure X) = t * ∫ x, ψ x ∂(ν : Measure X) :=
    integral_const_mul _ _
  rw [hν, ← FunLike.coe_add, ← hreal, hsum] at htan
  have hup := measureEntropy_add_integral_le_topologicalPressure
    (mem_invariantProbabilities.1 hinv) hT φ.continuous
  rw [hent, ← EReal.coe_add, ← coe_toReal_topologicalPressure φ hfin, EReal.coe_le_coe_iff] at hup
  have hψν := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_integral_le_norm ψ ν)) ht.le
  have hψμ := mul_le_mul_of_nonneg_left (le_of_abs_le (abs_integral_le_norm ψ μ)) ht.le
  refine ⟨μ, hinv, ?_, le_of_mul_le_mul_left (by linarith) ht⟩
  rw [hent, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Let the entropy be upper semicontinuous and finite. If `ν` is a tangent functional to the
pressure at `φ`, every continuous `ψ` has an equilibrium state `μ` of `φ` with
`∫ ψ dν ≤ ∫ ψ dμ`. -/
private theorem exists_isEquilibriumState_integral_le (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T))
    (h : ∀ ψ : C(X, ℝ), ∫ x, ψ x ∂(ν : Measure X) ≤
      (topologicalPressure T (φ + ψ)).toReal - (topologicalPressure T φ).toReal) (ψ : C(X, ℝ)) :
    ∃ μ, IsEquilibriumState T φ μ ∧ ∫ x, ψ x ∂(ν : Measure X) ≤ ∫ x, ψ x ∂(μ : Measure X) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  let P := (topologicalPressure T φ).toReal
  let c (n : ℕ) : ℝ := P - 2 * ‖ψ‖ * (1 / ((n : ℝ) + 1))
  -- Almost equilibrium states of `φ` with a large integral of `ψ`.
  let C (n : ℕ) : Set (ProbabilityMeasure X) :=
    (invariantProbabilities T ∩ (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) ⁻¹'
        Ici (c n : EReal)) ∩ {η | ∫ x, ψ x ∂(ν : Measure X) ≤ ∫ x, ψ x ∂(η : Measure X)}
  have hC (n : ℕ) : IsCompact (C n) :=
    ((upperSemicontinuousOn_measureEntropy_add_integral φ husc).isCompact_inter_preimage_Ici
      (isCompact_invariantProbabilities hT) _).inter_right
      (isClosed_le continuous_const (ProbabilityMeasure.continuous_integral_of_compactSpace ψ))
  have hmono (n : ℕ) : C (n + 1) ⊆ C n := by
    refine inter_subset_inter_left _ (inter_subset_inter_right _ (preimage_mono
      (Ici_subset_Ici.2 (EReal.coe_le_coe_iff.2 ?_))))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div n.le_succ)
      (by positivity)) _
  have hne (n : ℕ) : (C n).Nonempty :=
    let ⟨μ, hμ, hle, hle'⟩ := exists_le_measureEntropy_add_integral hT hfin husc h ψ
      (Nat.one_div_pos_of_nat (n := n))
    ⟨μ, ⟨hμ, hle⟩, hle'⟩
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hmono hne
    (hC 0) fun n ↦ (hC n).isClosed
  rw [mem_iInter] at hμ
  refine ⟨μ, .of_mem_invariantProbabilities (hμ 0).1.1 (le_antisymm
    (measureEntropy_add_integral_le_topologicalPressure
      (mem_invariantProbabilities.1 (hμ 0).1.1) hT φ.continuous) ?_), (hμ 0).2⟩
  rw [← coe_toReal_topologicalPressure φ hfin]
  have hlim : Filter.Tendsto (fun n ↦ (c n : EReal)) Filter.atTop (nhds (P : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto P).comp ?_
    simpa [c] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * ‖ψ‖)).const_sub P
  exact le_of_tendsto' hlim fun n ↦ (hμ n).1.2

/-- **Equilibrium states and tangent functionals.** Let `T` have finite topological entropy, and let
the entropy be upper semicontinuous on the invariant probabilities. Then `ν` is an equilibrium state
of `φ` exactly when `∫ ψ dν ≤ P(T, φ + ψ) - P(T, φ)` for every continuous `ψ`. Invariance of `ν` is
not assumed. -/
theorem isEquilibriumState_iff_forall_integral_le (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T)) :
    IsEquilibriumState T φ ν ↔ ∀ ψ : C(X, ℝ), ∫ x, ψ x ∂(ν : Measure X) ≤
      (topologicalPressure T (φ + ψ)).toReal - (topologicalPressure T φ).toReal :=
  ⟨fun h ψ ↦ h.integral_le_toReal_topologicalPressure_sub hT hfin ψ, fun h ↦
    mem_of_forall_exists_integral_le (isCompact_setOf_isEquilibriumState hT φ husc)
      (convex_setOf_isEquilibriumState φ)
      (exists_isEquilibriumState_integral_le hT hfin husc h)⟩

end TauCeti
