/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.HaarAverage
public import TauCeti.RingTheory.RootsOfUnity.OddOrder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.RepresentationTheory.Compact.Circle

/-!
# Averages over the finite subgroups of a circle

Let `π` be a strongly continuous representation of the circle `ℝ ⧸ T ℤ` on a Banach space. The
rotation by `T / n` generates the cyclic subgroup of order `n`, and the averages over these
subgroups are the Riemann sums of the orbit map, so they converge strongly to the Haar average
(`ContRepresentation.tendsto_aeval_cyclicAveragePoly`). On functions on a circle the average over
the subgroup of order `n` is the projection onto the Fourier modes divisible by `n`, and the
statement is that only the zeroth mode is divisible by every `n`.

## Main definitions

* `TauCeti.cyclicRotation`: the rotation by `T / n`, in multiplicative notation.

## Main results

* `ContRepresentation.apply_cyclicRotation_pow`: the rotation by `T / n` acts with order dividing
  `n`.
* `ContRepresentation.tendsto_aeval_cyclicAveragePoly`: averages over the cyclic subgroups of the
  circle converge strongly to the Haar average.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial TauCeti
open scoped Topology

namespace TauCeti

/-- The rotation by `T / n` of the circle `ℝ ⧸ T ℤ`, in multiplicative notation: a generator of the
cyclic subgroup of order `n`. -/
def cyclicRotation (T : ℝ) (n : ℕ) : Multiplicative (AddCircle T) :=
  .ofAdd ((T / n : ℝ) : AddCircle T)

/-- Unfolding formula for `TauCeti.cyclicRotation`. -/
theorem cyclicRotation_def (T : ℝ) (n : ℕ) :
    cyclicRotation T n = .ofAdd ((T / n : ℝ) : AddCircle T) :=
  (rfl)

/-- The `k`-th power of the rotation by `T / n` is the rotation by `T * (k / n)`. -/
theorem cyclicRotation_pow (T : ℝ) (n k : ℕ) :
    cyclicRotation T n ^ k = .ofAdd ((T * (k / n) : ℝ) : AddCircle T) := by
  rw [cyclicRotation, ← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_left_comm]

/-- The rotation by `T / n` has order dividing `n`. -/
@[simp]
theorem cyclicRotation_pow_self (T : ℝ) (n : ℕ) : cyclicRotation T n ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [cyclicRotation_pow, div_self (Nat.cast_ne_zero.2 hn), mul_one, AddCircle.coe_period,
      ofAdd_zero]

end TauCeti

namespace ContRepresentation

variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (π : ContRepresentation ℝ (Multiplicative (AddCircle T)) V)

/-- The rotation by `T / n` acts on a representation of the circle with order dividing `n`. -/
theorem apply_cyclicRotation_pow (n : ℕ) : π (cyclicRotation T n) ^ n = 1 := by
  rw [← map_pow, cyclicRotation_pow_self, map_one]

/-- **Averages over the finite subgroups of a circle converge to the Haar average.** For a strongly
continuous representation of the circle on a Banach space, the averages over the cyclic subgroups
of order `n + 1` converge strongly to the Haar average as `n → ∞`. -/
theorem tendsto_aeval_cyclicAveragePoly [Fact (0 < T)] [CompleteSpace V]
    (hπ : Continuous fun p : Multiplicative (AddCircle T) × V ↦ π p.1 p.2) (v : V) :
    Tendsto (fun n : ℕ ↦ aeval (π (cyclicRotation T (n + 1))) (cyclicAveragePoly (n + 1)) v) atTop
      (𝓝 (locallyConvexHaarAverageMap π hπ v)) := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  let f : AddCircle T → V := fun x ↦ π (.ofAdd x) v
  have hf : Continuous f :=
    (continuous_apply_of_continuous_apply_prod hπ v).comp continuous_ofAdd
  -- The Haar average is the integral over one period, rescaled to `[0, 1]`.
  have hint : locallyConvexHaarAverageMap π hπ v = ∫ u in (0 : ℝ)..1, f ((T * u : ℝ)) := by
    calc locallyConvexHaarAverageMap π hπ v
        = ∫ g, f g.toAdd ∂(haarProb (Multiplicative (AddCircle T))) :=
          locallyConvexHaarAverageMap_apply_eq_integral π hπ v
      _ = ∫ x, f x ∂AddCircle.haarAddCircle :=
          ((measurePreserving_ofAdd_haarAddCircle T).integral_comp
            (Homeomorph.toMeasurableEquiv ⟨Multiplicative.ofAdd, continuous_ofAdd,
              continuous_toAdd⟩).measurableEmbedding fun g ↦ f g.toAdd).symm
      _ = T⁻¹ • ∫ u in (0 : ℝ)..T, f u := by
          rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0, zero_add]
      _ = ∫ u in (0 : ℝ)..1, f ((T * u : ℝ)) := by
          rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ f u) hT, mul_zero, mul_one]
  rw [hint]
  refine (intervalIntegral.tendsto_riemannSum_zero_one
    (hf.comp ((AddCircle.continuous_mk' T).comp (continuous_const_mul T))).continuousOn).congr
    fun n ↦ ?_
  simp [aeval_cyclicAveragePoly, ← map_pow, cyclicRotation_pow, f]

end ContRepresentation
