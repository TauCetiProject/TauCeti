/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Embedding
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Rademacher coordinates in Bochner spaces

The coordinate signs on the countable product of uniform two-point spaces define
elements of every scalar Bochner Lᵖ. Finite sums of their rank-one vector multiples
have norm equal to the corresponding Rademacher moment. These coordinates permit
unconditionally convergent vector series to be randomized on one fixed probability space.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- Each real coordinate sign belongs to every scalar Bochner Lᵖ on the countable
product of uniform sign spaces. -/
theorem memLp_rademacherCoordinate (p : ℝ≥0∞) (n : ℕ) :
    MemLp (fun ε : ℕ → ℤˣ ↦ ((ε n : ℤ) : ℝ)) p
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set ℤˣ)) := by
  have hm : StronglyMeasurable (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) := .of_discrete
  refine MemLp.of_bound
    (hm.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable 1 ?_
  exact .of_forall fun ε ↦ by
    rcases Int.units_eq_one_or (ε n) with h | h <;> simp [h]

/-- The `n`-th real coordinate sign, as a scalar Bochner class on the countable
product of uniform sign spaces. -/
def rademacherCoordinateLp (p : ℝ≥0∞) (n : ℕ) :
    Lp ℝ p (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set ℤˣ)) :=
  (memLp_rademacherCoordinate p n).toLp (fun ε ↦ ((ε n : ℤ) : ℝ))

/-- The canonical representative of a coordinate Rademacher class. -/
theorem rademacherCoordinateLp_ae_eq (p : ℝ≥0∞) (n : ℕ) :
    rademacherCoordinateLp p n =ᵐ[
      Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set ℤˣ)]
      fun ε ↦ ((ε n : ℤ) : ℝ) :=
  MemLp.coeFn_toLp _

/-- Coordinate Rademacher classes have absolute value one almost everywhere. -/
theorem norm_rademacherCoordinateLp_ae (p : ℝ≥0∞) (n : ℕ) :
    ∀ᵐ ε ∂(Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set ℤˣ)),
      ‖rademacherCoordinateLp p n ε‖ = 1 := by
  filter_upwards [rademacherCoordinateLp_ae_eq p n] with ε hε
  rw [hε]
  rcases Int.units_eq_one_or (ε n) with h | h <;> simp [h]

/-- The norm of a finite randomized vector sum on the countable sign product is
its Rademacher moment. The same probability space works for every horizon. -/
theorem norm_sum_compLp_rademacherCoordinateLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {n : ℕ} (x : Fin n → E) :
    ‖∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (x i)).compLp
      (rademacherCoordinateLp p i)‖ = rademacherMoment p.toReal x := by
  have heq : (∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (x i)).compLp
      (rademacherCoordinateLp p i)) =ᵐ[
        Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set ℤˣ)]
      fun ε : ℕ → ℤˣ ↦ ∑ i : Fin n, ε i • x i := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin n ↦ (ContinuousLinearMap.toSpanSingleton ℝ (x i)).compLp
          (rademacherCoordinateLp p i)),
      Filter.eventually_all.mpr (fun i : Fin n ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (x i)).coeFn_compLp
          (rademacherCoordinateLp p i)),
      Filter.eventually_all.mpr (fun i : Fin n ↦ rademacherCoordinateLp_ae_eq p i)]
      with ε hs ht hr
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [ht i, hr i, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hprefix : MeasurePreserving (fun ε : ℕ → ℤˣ ↦ fun i : Fin n ↦ ε i)
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set ℤˣ))
      (uniformOn Set.univ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi, Probability.uniformOn_univ_pi]
  have hmap := eLpNorm_comp_measurePreserving (p := p)
    (g := fun ε : Fin n → ℤˣ ↦ ∑ i, ε i • x i)
    .of_discrete hprefix
  simp only [Function.comp_def] at hmap
  rw [Lp.norm_def, eLpNorm_congr_ae heq, hmap]
  rw [← ENNReal.ofReal_toReal hp,
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment (ENNReal.toReal_pos hp0 hp),
    ENNReal.toReal_ofReal (rademacherMoment_nonneg _ _)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

end TauCeti
