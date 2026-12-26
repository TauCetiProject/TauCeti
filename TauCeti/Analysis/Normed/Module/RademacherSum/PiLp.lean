/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.ENNReal.Inv

/-!
# Type and cotype obstructions from finite ℓᵖ blocks

The coordinate vectors of a finite ℓʳ sum have every nonzero Rademacher moment equal to the
ℓʳ norm of their entries: changing their signs preserves that norm pointwise.
Consequently, a common type constant for finite ℓʳ spaces forces the type exponent to
be at most r, and a common cotype constant forces the cotype exponent to be at least r.
The same restrictions hold in any space containing these blocks with uniformly bounded
distortion. These tests establish optimality of type and cotype exponents for mixed norms
once the corresponding coordinate blocks have been embedded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.6.
* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.10.
-/

public noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

/-- The Rademacher moment of coordinate-supported vectors in a finite `ℓʳ` sum is the
norm of their coordinate tuple, at every nonzero real moment. -/
@[simp]
theorem rademacherMoment_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {s : ℝ} (hs : s ≠ 0) (x : ∀ i, E i) :
    rademacherMoment s (fun i ↦ PiLp.single r i (x i)) = ‖WithLp.toLp r x‖ := by
  simp_rw [rademacherMoment_def, PiLp.norm_sum_units_smul_single]
  rw [Finset.expect_const Finset.univ_nonempty, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hs, Real.rpow_one]

/-- Randomizing vectors supported on distinct coordinates of a finite ℓʳ sum preserves
the norm, so their Rademacher second moment is the norm of the coordinate tuple. -/
@[simp]
theorem rademacherSecondMoment_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : ∀ i, E i) :
    rademacherSecondMoment (fun i ↦ PiLp.single r i (x i)) = ‖WithLp.toLp r x‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_piLp_single two_ne_zero x

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] [One 𝕜] [NormOneClass 𝕜]
variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {C : ℝ≥0}

/-- If `𝕜` has a distinguished element of norm one, a common type constant for all finite
ℓʳ sums of `𝕜` forces the type exponent to be at most r. Infinite exponents are included. -/
theorem le_of_forall_hasType_piLp
    (h : ∀ n : ℕ, HasType (PiLp r (fun _ : Fin n ↦ 𝕜)) p C) : p ≤ r := by
  have key : (r⁻¹).toReal ≤ (p⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have ht := (h (n + 1)).rademacherSecondMoment_le
        (fun i : Fin (n + 1) ↦ PiLp.single r i (1 : 𝕜))
      rw [rademacherSecondMoment_piLp_single, PiLp.norm_toLp_piLp_single_one',
        Function.const_def (y := (1 : 𝕜)), PiLp.norm_toLp_const'] at ht
      simpa using ht
  exact not_lt.1 fun h ↦
    (ENNReal.toReal_inv_lt_toReal_inv (zero_lt_one.trans_le Fact.out).ne' h).not_ge
      (by simpa using key)

/-- If `𝕜` has a distinguished element of norm one, a common cotype constant for all finite
ℓʳ sums of `𝕜` forces the cotype exponent to be at least r. Infinite exponents are included. -/
theorem le_of_forall_hasCotype_piLp
    (h : ∀ n : ℕ, HasCotype (PiLp r (fun _ : Fin n ↦ 𝕜)) q C) : r ≤ q := by
  have key : (q⁻¹).toReal ≤ (r⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have ht := (h (n + 1)).norm_toLp_le
        (fun i : Fin (n + 1) ↦ PiLp.single r i (1 : 𝕜))
      rw [rademacherSecondMoment_piLp_single, PiLp.norm_toLp_piLp_single_one',
        Function.const_def (y := (1 : 𝕜)), PiLp.norm_toLp_const'] at ht
      simpa using ht
  exact not_lt.1 fun h ↦
    (ENNReal.toReal_inv_lt_toReal_inv (zero_lt_one.trans_le Fact.out).ne' h).not_ge
      (by simpa using key)

variable {E : Type*} [SeminormedAddCommGroup E] {K M : ℝ≥0}

/-- Suppose `𝕜` has a distinguished element of norm one and its finite ℓʳ sums embed additively
with common upper and lower norm bounds. Then every type exponent of the ambient space is at
most r. Neither completeness nor closed ranges are needed. -/
theorem HasType.le_of_uniform_piLp_embeddings (h : HasType E p C)
    (hblocks : ∀ n : ℕ, ∃ f : PiLp r (fun _ : Fin n ↦ 𝕜) →+ E,
      (∀ x, ‖x‖ ≤ K * ‖f x‖) ∧ (∀ x, ‖f x‖ ≤ M * ‖x‖)) : p ≤ r := by
  apply le_of_forall_hasType_piLp (𝕜 := 𝕜) (C := K * C * M)
  intro n
  obtain ⟨f, hK, hM⟩ := hblocks n
  exact h.of_map f hK hM

/-- Suppose `𝕜` has a distinguished element of norm one and its finite ℓʳ sums embed additively
with common upper and lower norm bounds. Then every cotype exponent of the ambient space is at
least r. Neither completeness nor closed ranges are needed. -/
theorem HasCotype.le_of_uniform_piLp_embeddings (h : HasCotype E q C)
    (hblocks : ∀ n : ℕ, ∃ f : PiLp r (fun _ : Fin n ↦ 𝕜) →+ E,
      (∀ x, ‖x‖ ≤ K * ‖f x‖) ∧ (∀ x, ‖f x‖ ≤ M * ‖x‖)) : r ≤ q := by
  apply le_of_forall_hasCotype_piLp (𝕜 := 𝕜) (C := K * C * M)
  intro n
  obtain ⟨f, hK, hM⟩ := hblocks n
  exact h.of_map f hK hM

end TauCeti
