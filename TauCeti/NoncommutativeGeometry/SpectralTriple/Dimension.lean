/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EigenvalueCount
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.OperatorIdeal.Family.Logarithmic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Dimension bounds for spectral triples

`SpectralTriple.DimensionCondition` bounds the weighted singular values of the modulus of the
resolvent at `i`. Using the singular-value characterization of the Schatten ideals and the
summability of `p`-series,
`SpectralTriple.DimensionCondition.modulus_resolvent_mem_finiteSubmodule_schattenOperatorGauge`
gives membership for every larger Schatten exponent.

The bound is equivalent to the counting bound `N_D(R) ≤ C (1 + R)^p` on the number of eigenvalues
of `D` of absolute value at most `R`, counted with multiplicity
(`SpectralTriple.dimensionCondition_iff_eigenvalueCount_le`), with the two directions
`SpectralTriple.DimensionCondition.exists_eigenvalueCount_le` and
`SpectralTriple.DimensionCondition.of_eigenvalueCount_le`. The eigenvalue counting function is
`LinearPMap.eigenvalueCount`, and the dictionary between it and the approximation numbers of the
resolvent is `LinearPMap.lt_eigenvalueCount_iff`.

For a positive integer `p`, the dimension bound at `p` puts `Λ^(-p)` in the logarithmic ideal
`L^(1,∞)`
(`SpectralTriple.DimensionCondition.modulus_resolvent_pow_mem_finiteSubmodule_logarithmic`), and
with it `|D|^(-p)`, extended by zero on the kernel of `D`
(`SpectralTriple.DimensionCondition.modulus_greenOperator_pow_mem_finiteSubmodule_logarithmic`).
Here `|D|^(-p)` is the `p`-th power of the modulus of the Green operator `G` of `D`, which vanishes
on `ker D` and inverts `D` on its orthogonal complement. Since `G` is a bounded operator times the
resolvent (`LinearPMap.greenOperator_eq_comp_resolvent`), the approximation numbers of `G` obey
the same bound as those of `Λ⁻¹`
(`SpectralTriple.DimensionCondition.exists_singularValue_greenOperator_le`). Since `L^(1,∞)` is the
domain of the Dixmier traces, this is what makes the Dixmier traces of `a |D|^(-p)` defined.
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

/-- The uniform dimension bound is equivalent to pointwise decay as `(j + 1)^(-1/p)`.
This is not a `simp` lemma: keep `DimensionCondition` as the normal form so that lemmas
about it can still match. -/
theorem dimensionCondition_iff (S : SpectralTriple A H) (p : ℝ) :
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
theorem DimensionCondition.modulus_resolvent_mem_finiteSubmodule_schattenOperatorGauge
    {S : SpectralTriple A H} {p : ℝ} (h : S.DimensionCondition p)
    (hp : 0 < p) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : ENNReal.ofReal p < q) :
    (S.operator.resolvent Complex.I).modulus ∈ (schattenOperatorGauge q H H).finiteSubmodule := by
  obtain ⟨C, hC⟩ := (dimensionCondition_iff S p).1 h
  exact mem_finiteSubmodule_schattenOperatorGauge_of_singularValue_le hp hpq hC

/-- The resolvent `(i - D)⁻¹` has norm at most `1`, hence so do its approximation numbers. -/
private theorem coe_singularValue_resolvent_le_one (S : SpectralTriple A H) (j : ℕ) :
    ((S.operator.resolvent Complex.I).singularValue j : ℝ) ≤ 1 := by
  have h : ‖S.operator.resolvent Complex.I‖ ≤ 1 := by
    simpa using
      S.isSelfAdjoint_operator.isFormalAdjoint.norm_resolvent_le (z := Complex.I) (by simp)
  exact (NNReal.coe_le_coe.mpr
    ((S.operator.resolvent Complex.I).singularValue_le_nnnorm j)).trans h

/-- At a nonpositive exponent the dimension bound carries no information: it holds for every
spectral triple, since the weights `(j + 1)^(1/p)` and the approximation numbers of `Λ⁻¹` are all
at most `1`. -/
theorem dimensionCondition_of_nonpos (S : SpectralTriple A H) {p : ℝ} (hp : p ≤ 0) :
    S.DimensionCondition p := by
  refine (dimensionCondition_iff S p).2 ⟨1, fun j ↦ ?_⟩
  rw [ContinuousLinearMap.singularValue_modulus]
  have hw : ((j : ℝ) + 1) ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [j.cast_nonneg (α := ℝ)])
      (one_div_nonpos.mpr hp)
  exact (coe_singularValue_resolvent_le_one S j).trans (one_le_one_div (by positivity) hw)

/-! ### The counting form of the dimension bound -/

/-- The dimension bound at `p > 0` bounds the eigenvalue counting function: at most
`C (1 + R)^p` eigenvalues of `D`, counted with multiplicity, have absolute value at most `R`. -/
theorem DimensionCondition.exists_eigenvalueCount_le {S : SpectralTriple A H} {p : ℝ}
    (h : S.DimensionCondition p) (hp : 0 < p) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      (S.operator.eigenvalueCount S.isSelfAdjoint_operator R : ℝ) ≤ C * (1 + R) ^ p := by
  obtain ⟨C, hC⟩ := (dimensionCondition_iff S p).1 h
  simp only [ContinuousLinearMap.singularValue_modulus] at hC
  refine ⟨max C 0 ^ p, fun R hR ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (S.operator.eigenvalueCount S.isSelfAdjoint_operator R) with hN | hN
  · rw [hN, Nat.cast_zero]
    positivity
  -- If `n + 1` eigenvalues lie in `[-R, R]`, then `(1 + R²)^(-1/2) ≤ μₙ ≤ C (n + 1)^(-1/p)`.
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hlow := ((S.operator.lt_eigenvalueCount_iff S.isSelfAdjoint_operator
    S.hasCompactResolvent_operator hR n).1 (by omega)).trans (hC n)
  have hx : 0 < ((n : ℝ) + 1) ^ (1 / p) := by positivity
  rw [le_div_iff₀ hx, inv_mul_le_iff₀ (by positivity)] at hlow
  have hC0 : 0 ≤ C := by
    by_contra! hC0
    nlinarith [Real.sqrt_nonneg (1 + R ^ 2)]
  have hbound : ((n : ℝ) + 1) ^ (1 / p) ≤ max C 0 * (1 + R) := by
    rw [max_eq_left hC0]
    have hsqrt : √(1 + R ^ 2) ≤ 1 + R := by
      simpa [Real.norm_of_nonneg hR] using sqrt_one_add_norm_sq_le R
    exact hlow.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsqrt hC0)
  calc (S.operator.eigenvalueCount S.isSelfAdjoint_operator R : ℝ)
      = (((n : ℝ) + 1) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one, hn,
          Nat.cast_succ]
    _ ≤ (max C 0 * (1 + R)) ^ p := Real.rpow_le_rpow hx.le hbound hp.le
    _ = max C 0 ^ p * (1 + R) ^ p := Real.mul_rpow (le_max_right _ _) (by linarith)

/-- Conversely, if at most `C (1 + R)^p` eigenvalues of `D`, counted with multiplicity, have
absolute value at most `R`, for every `R ≥ 0`, then the dimension bound holds at `p`. -/
theorem DimensionCondition.of_eigenvalueCount_le {S : SpectralTriple A H} {p C : ℝ}
    (hC : ∀ R : ℝ, 0 ≤ R →
      (S.operator.eigenvalueCount S.isSelfAdjoint_operator R : ℝ) ≤ C * (1 + R) ^ p) :
    S.DimensionCondition p := by
  rcases le_or_gt p 0 with hp | hp
  · exact S.dimensionCondition_of_nonpos hp
  refine (dimensionCondition_iff S p).2 ⟨√2 * max C 0 ^ (1 / p), fun j ↦ ?_⟩
  rw [ContinuousLinearMap.singularValue_modulus]
  set μ : ℝ := ((S.operator.resolvent Complex.I).singularValue j : ℝ)
  have hx : 0 < ((j : ℝ) + 1) ^ (1 / p) := by positivity
  rcases (show 0 ≤ μ from NNReal.coe_nonneg _).eq_or_lt with hμ | hμ
  · rw [← hμ]
    positivity
  have hμ1 : μ ≤ 1 := coe_singularValue_resolvent_le_one S j
  -- At the radius `R` with `(1 + R²)^(-1/2) = μⱼ`, at least `j + 1` eigenvalues are counted.
  set R := √(μ⁻¹ ^ 2 - 1)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : √(1 + R ^ 2) = μ⁻¹ := by
    rw [Real.sq_sqrt (by nlinarith [one_le_inv₀ hμ |>.mpr hμ1]), add_sub_cancel,
      Real.sqrt_sq (by positivity)]
  have hj := (S.operator.lt_eigenvalueCount_iff S.isSelfAdjoint_operator
    S.hasCompactResolvent_operator hR j).2 (by rw [hsq, inv_inv])
  have hupper : ((j : ℝ) + 1) ≤ C * (1 + R) ^ p :=
    (by exact_mod_cast hj : ((j : ℝ) + 1) ≤ _).trans (hC R hR)
  have hC0 : 0 < C := by
    by_contra! hC0
    nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + R) p]
  -- Taking `p`-th roots, `(j + 1)^(1/p) ≤ C^(1/p) (1 + R) ≤ √2 C^(1/p) μⱼ⁻¹`.
  have hfinal : ((j : ℝ) + 1) ^ (1 / p) ≤ √2 * max C 0 ^ (1 / p) * μ⁻¹ := by
    rw [max_eq_left hC0.le, ← hsq]
    calc ((j : ℝ) + 1) ^ (1 / p) ≤ (C * (1 + R) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hupper (by positivity)
      _ = C ^ (1 / p) * (1 + R) := by
        rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul (by linarith),
          mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ C ^ (1 / p) * (√2 * √(1 + R ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_of_nonneg hR] using one_add_norm_le_sqrt_two_mul_sqrt R)
          (by positivity)
      _ = √2 * C ^ (1 / p) * √(1 + R ^ 2) := by ring
  rw [le_div_iff₀ hx]
  calc μ * ((j : ℝ) + 1) ^ (1 / p) ≤ μ * (√2 * max C 0 ^ (1 / p) * μ⁻¹) := by gcongr
    _ = √2 * max C 0 ^ (1 / p) := by field_simp

/-- **The counting form of the dimension bound.** For `p > 0`, the dimension bound at exponent
`p` holds exactly when the number `N_D(R)` of eigenvalues of `D` of absolute value at most `R`,
counted with multiplicity, is at most `C (1 + R)^p` for some constant `C` and all `R ≥ 0`.
See Connes, *On the spectral characterization of manifolds*, §2, condition 1. -/
theorem dimensionCondition_iff_eigenvalueCount_le (S : SpectralTriple A H) {p : ℝ} (hp : 0 < p) :
    S.DimensionCondition p ↔ ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      (S.operator.eigenvalueCount S.isSelfAdjoint_operator R : ℝ) ≤ C * (1 + R) ^ p :=
  ⟨fun h ↦ h.exists_eigenvalueCount_le hp, fun ⟨_, hC⟩ ↦ .of_eigenvalueCount_le hC⟩

/-! ### The logarithmic ideal -/

/-- Under the dimension bound at `p`, the approximation numbers of the Green operator of `D` (the
operator `D⁻¹` on `(ker D)ᗮ`, extended by zero on `ker D`) decay like `(j + 1)^(-1/p)`, as those of
`Λ⁻¹` do. -/
theorem DimensionCondition.exists_singularValue_greenOperator_le {S : SpectralTriple A H} {p : ℝ}
    (h : S.DimensionCondition p) :
    ∃ C : ℝ, ∀ j : ℕ,
      ((S.operator.greenOperator S.isSelfAdjoint_operator
        S.hasCompactResolvent_operator).singularValue j : ℝ) ≤ C / ((j : ℝ) + 1) ^ (1 / p) := by
  have := S.hasCompactResolvent_operator.hasOrthogonalProjection_ker
  obtain ⟨C, hC⟩ := (dimensionCondition_iff S p).1 h
  simp only [ContinuousLinearMap.singularValue_modulus] at hC
  set G := S.operator.greenOperator S.isSelfAdjoint_operator S.hasCompactResolvent_operator
  set B := Complex.I • G - (1 - S.operator.ker.starProjection)
  refine ⟨‖B‖ * C, fun j ↦ ?_⟩
  have hG : G = B ∘L S.operator.resolvent Complex.I :=
    LinearPMap.greenOperator_eq_comp_resolvent _ _
      S.isSelfAdjoint_operator.I_mem_continuousResolventSet
  calc (G.singularValue j : ℝ) ≤ ‖B‖ * (S.operator.resolvent Complex.I).singularValue j := by
        rw [hG]
        exact_mod_cast B.singularValue_comp_le_left _ j
    _ ≤ ‖B‖ * (C / ((j : ℝ) + 1) ^ (1 / p)) := by gcongr; exact hC j
    _ = ‖B‖ * C / ((j : ℝ) + 1) ^ (1 / p) := by ring

/-- **The dimension bound puts `Λ^(-p)` in the logarithmic ideal.** For a positive integer `p`,
the dimension bound at `p` puts `Λ^(-p) = |(i - D)⁻¹|^p` in `L^(1,∞)`: its approximation numbers
are `O(1 / j)`. See Connes, *On the spectral characterization of manifolds*, §2, condition 1. -/
theorem DimensionCondition.modulus_resolvent_pow_mem_finiteSubmodule_logarithmic
    {S : SpectralTriple A H} {p : ℕ} (h : S.DimensionCondition p) (hp : p ≠ 0) :
    (S.operator.resolvent Complex.I).modulus ^ p ∈
      ((OperatorIdealFamily.logarithmic ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨C, hC⟩ := (dimensionCondition_iff S p).1 h
  simp only [ContinuousLinearMap.singularValue_modulus] at hC
  exact OperatorIdealFamily.modulus_pow_mem_finiteSubmodule_logarithmic_of_singularValue_le hp hC

/-- **The dimension bound puts `|D|^(-p)` in the logarithmic ideal.** For a positive integer `p`,
the dimension bound at `p` puts `|D|^(-p)`, extended by zero on the finite-dimensional kernel of
`D`, in `L^(1,∞)`. Here `|D|^(-p) = |G|^p` for the Green operator `G` of `D`. This is the
membership under which the Dixmier traces of `a |D|^(-p)` are defined.
See Connes, *On the spectral characterization of manifolds*, §2, condition 1. -/
theorem DimensionCondition.modulus_greenOperator_pow_mem_finiteSubmodule_logarithmic
    {S : SpectralTriple A H} {p : ℕ} (h : S.DimensionCondition p) (hp : p ≠ 0) :
    (S.operator.greenOperator S.isSelfAdjoint_operator S.hasCompactResolvent_operator).modulus ^ p ∈
      ((OperatorIdealFamily.logarithmic ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨C, hC⟩ := h.exists_singularValue_greenOperator_le
  exact OperatorIdealFamily.modulus_pow_mem_finiteSubmodule_logarithmic_of_singularValue_le hp hC

end TauCeti.SpectralTriple
