/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Dimension bounds for spectral triples

`SpectralTriple.DimensionCondition` bounds the weighted singular values of the modulus of the
resolvent at `i`. Using the singular-value characterization of the Schatten ideals and the
summability of `p`-series, `SpectralTriple.DimensionCondition.schatten` gives membership for
every larger Schatten exponent.
-/

public section

open scoped ENNReal

namespace TauCeti.SpectralTriple

variable {A H : Type*} [Semiring A] [Algebra ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The dimension bound at exponent `p`: the values `(j + 1)^(1/p) μⱼ(Λ⁻¹)` are uniformly
bounded, where `Λ⁻¹ = |(i - D)⁻¹|` and the singular values are indexed from zero.
See Connes, *On the spectral characterization of manifolds*, §2, condition 1. -/
def DimensionCondition (S : SpectralTriple A H) (p : ℝ) : Prop :=
  BddAbove (Set.range fun j : ℕ ↦
    ((j : ℝ) + 1) ^ (1 / p) * ((S.operator.resolvent Complex.I).modulus.singularValue j : ℝ))

/-- The uniform dimension bound is equivalent to pointwise decay as `(j + 1)^(-1/p)`. -/
@[simp]
theorem DimensionCondition_iff (S : SpectralTriple A H) (p : ℝ) :
    S.DimensionCondition p ↔ ∃ C : ℝ, ∀ j : ℕ,
      ((S.operator.resolvent Complex.I).modulus.singularValue j : ℝ) ≤
        C / ((j : ℝ) + 1) ^ (1 / p) := by
  rw [DimensionCondition, bddAbove_def]
  simp only [Set.forall_mem_range]
  refine exists_congr fun C ↦ forall_congr' fun j ↦ ?_
  have hj : 0 < ((j : ℝ) + 1) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hj, mul_comm]

/-- The dimension bound at `p > 0` puts `Λ⁻¹` in the Schatten ideal at every exponent
`q > p` in the Schatten range `1 ≤ q ≤ ∞`. -/
theorem DimensionCondition.schatten {S : SpectralTriple A H} {p : ℝ} (h : S.DimensionCondition p)
    (hp : 0 < p) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : ENNReal.ofReal p < q) :
    (S.operator.resolvent Complex.I).modulus ∈ (schattenOperatorGauge q H H).finiteSubmodule := by
  let R := S.operator.resolvent Complex.I
  rcases eq_or_ne q ∞ with rfl | hq
  · rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
      schattenGauge_eq_of_sameSingularValues ∞ R.sameSingularValues_modulus,
      schattenGauge_top_lt_top_iff]
    exact (S.isSelfAdjoint_operator.hasCompactResolvent_iff_isCompactOperator_resolvent
      (by simp : RCLike.im Complex.I ≠ 0)).1 S.hasCompactResolvent_operator
  obtain ⟨C, hC⟩ := (DimensionCondition_iff S p).1 h
  exact mem_finiteSubmodule_schattenOperatorGauge_of_singularValue_le hp hq hpq hC

end TauCeti.SpectralTriple
