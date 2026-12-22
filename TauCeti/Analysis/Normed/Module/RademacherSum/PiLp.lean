/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Type and cotype obstructions from finite ℓᵖ blocks

The coordinate vectors of a finite ℓʳ sum have Rademacher second moment equal to the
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

/-- Randomizing vectors supported on distinct coordinates of a finite ℓʳ sum preserves
the norm, so their Rademacher second moment is the norm of the coordinate tuple. -/
@[simp]
theorem rademacherSecondMoment_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : ∀ i, E i) :
    rademacherSecondMoment (fun i ↦ PiLp.single r i (x i)) = ‖WithLp.toLp r x‖ := by
  apply (sq_eq_sq₀ (rademacherSecondMoment_nonneg _) (norm_nonneg _)).mp
  rw [rademacherSecondMoment_sq]
  have hn (ε : ι → ℤˣ) :
      ‖∑ i, ε i • PiLp.single r i (x i)‖ = ‖WithLp.toLp r x‖ := by
    calc
      _ = ‖WithLp.toLp r (fun i ↦ ε i • x i)‖ := by
        congr 1
        simpa only [PiLp.toLp_apply, PiLp.single_smul] using
          PiLp.univ_sum_single (WithLp.toLp r (fun i ↦ ε i • x i))
      _ = _ := PiLp.norm_eq_of_forall_norm_eq fun i ↦ norm_units_zsmul (ε i) (x i)
  simp_rw [hn]
  simp

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {C : ℝ≥0}

/-- A dimension-independent type constant for finite real ℓʳ spaces forces the type
exponent to be at most r. Infinite exponents are included. -/
theorem le_of_forall_hasType_piLp
    (h : ∀ n : ℕ, HasType (PiLp r (fun _ : Fin n ↦ ℝ)) p C) : p ≤ r := by
  have key : (r⁻¹).toReal ≤ (p⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have ht := (h (n + 1)).rademacherSecondMoment_le
        (fun i : Fin (n + 1) ↦ PiLp.single r i (1 : ℝ))
      rw [rademacherSecondMoment_piLp_single] at ht
      have hnorm : ‖WithLp.toLp p (fun i : Fin (n + 1) ↦
          (PiLp.single r i (1 : ℝ) : PiLp r (fun _ : Fin (n + 1) ↦ ℝ)))‖ =
          ‖WithLp.toLp p (Function.const (Fin (n + 1)) (1 : ℝ))‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
      rw [hnorm, Function.const_def (y := (1 : ℝ)),
        PiLp.norm_toLp_const', PiLp.norm_toLp_const'] at ht
      simpa using ht
  have hp : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  have hr : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_toReal hr]
  exact ENNReal.ofReal_le_ofReal key

/-- A dimension-independent cotype constant for finite real ℓʳ spaces forces the cotype
exponent to be at least r. Infinite exponents are included. -/
theorem le_of_forall_hasCotype_piLp
    (h : ∀ n : ℕ, HasCotype (PiLp r (fun _ : Fin n ↦ ℝ)) q C) : r ≤ q := by
  have key : (q⁻¹).toReal ≤ (r⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have ht := (h (n + 1)).norm_toLp_le
        (fun i : Fin (n + 1) ↦ PiLp.single r i (1 : ℝ))
      rw [rademacherSecondMoment_piLp_single] at ht
      have hnorm : ‖WithLp.toLp q (fun i : Fin (n + 1) ↦
          (PiLp.single r i (1 : ℝ) : PiLp r (fun _ : Fin (n + 1) ↦ ℝ)))‖ =
          ‖WithLp.toLp q (Function.const (Fin (n + 1)) (1 : ℝ))‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
      rw [hnorm, Function.const_def (y := (1 : ℝ)),
        PiLp.norm_toLp_const', PiLp.norm_toLp_const'] at ht
      simpa using ht
  have hq : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  have hr : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le Fact.out).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_toReal hr]
  exact ENNReal.ofReal_le_ofReal key

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {K M : ℝ≥0}

/-- If finite real ℓʳ spaces embed with common upper and lower norm bounds, every type
exponent of the ambient space is at most r. Neither completeness nor closed ranges are needed. -/
theorem HasType.le_of_uniform_piLp_embeddings (h : HasType E p C)
    (hblocks : ∀ n : ℕ, ∃ f : PiLp r (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] E,
      (∀ x, ‖x‖ ≤ K * ‖f x‖) ∧ (∀ x, ‖f x‖ ≤ M * ‖x‖)) : p ≤ r := by
  apply le_of_forall_hasType_piLp (C := K * C * M)
  intro n
  obtain ⟨f, hK, hM⟩ := hblocks n
  exact h.of_map f hK hM

/-- If finite real ℓʳ spaces embed with common upper and lower norm bounds, every cotype
exponent of the ambient space is at least r. Neither completeness nor closed ranges are needed. -/
theorem HasCotype.le_of_uniform_piLp_embeddings (h : HasCotype E q C)
    (hblocks : ∀ n : ℕ, ∃ f : PiLp r (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] E,
      (∀ x, ‖x‖ ≤ K * ‖f x‖) ∧ (∀ x, ‖f x‖ ≤ M * ‖x‖)) : r ≤ q := by
  apply le_of_forall_hasCotype_piLp (C := K * C * M)
  intro n
  obtain ⟨f, hK, hM⟩ := hblocks n
  exact h.of_map f hK hM

end TauCeti
