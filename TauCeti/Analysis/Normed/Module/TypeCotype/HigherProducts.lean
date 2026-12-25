/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Probability.RandomSums.Norm.Product
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Independent entries versus products of several independent families

An array `x : (Fin (d + 1) → ι) → E` indexed by `d + 1`-tuples can be randomized with one
independent coefficient per entry, giving `MeasureTheory.Measure.lawNorm ν s x`, or with the
products `∏ j, ε j (i j)` of coefficients from `d + 1` independent families, giving
`MeasureTheory.Measure.productNorm ν s x`. For two families the comparison constants are
`TauCeti.TypeCotype.alphaPlus` and `TauCeti.TypeCotype.alphaMinus`. This file shows that the
two-family constants control every number of families, with the `d`-th power of the constant:

* `TauCeti.TypeCotype.lawNorm_le_alphaPlus_pow_mul`:
  `lawNorm ν s x ≤ (αₛ⁺) ^ d * productNorm ν s x`;
* `TauCeti.TypeCotype.productNorm_le_alphaMinus_pow_mul`:
  `productNorm ν s x ≤ (αₛ⁻) ^ d * lawNorm ν s x`;
* `TauCeti.TypeCotype.productNorm_smul_le_alphaPlus_mul_alphaMinus_pow_mul_enorm`: entrywise
  multiplication by `a` costs at most `(αₛ⁺ αₛ⁻) ^ d ‖a‖∞` in the product norm, for `1 ≤ s`.

Both comparisons merge two families at a time. By Fubini in the first family
(`MeasureTheory.Measure.productNorm_succ`) the product norm with `d + 2` families is an average
of product norms with `d + 1` families. Comparing each of these with independent entries, and
then the resulting double random sum with independent entries, costs one more factor.

Conversely, for each fixed number `d + 2 ≥ 2` of families, either uniform estimate in the width
already forces the contraction constant `αₛ` to be finite
(`TauCeti.TypeCotype.maskConst_full_lt_top_iff_exists_productNorm_smul_le` and
`TauCeti.TypeCotype.maskConst_full_lt_top_iff_exists_lawNorm_le_and_productNorm_le`): an array
supported on one two-dimensional slice has the double random norm of that slice, since the
coefficients of the fixed indices only multiply the random sum by a unimodular scalar.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, pp. 130–135.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞} {d : ℕ}

/-- Relabelling `d + 1`-tuples as pairs of a first entry and a tail preserves the random norm. -/
private theorem lawNorm_cons_eq (x : (Fin (d + 1) → ι) → E) :
    lawNorm ν s (fun p : ι × (Fin d → ι) ↦ x (Fin.cons p.1 p.2)) = lawNorm ν s x := by
  simpa only [Function.comp_def, Fin.consEquiv_apply] using
    lawNorm_comp_equiv (Fin.consEquiv fun _ ↦ ι) x

variable [IsProbabilityMeasure ν]

/-- **Products of several families dominate independent entries.** For a sign-symmetric
unimodular law, the random norm of an array indexed by `d + 1`-tuples with independent entry
coefficients is at most `(αₛ⁺) ^ d` times its random norm with products of `d + 1` independent
families. This holds at every moment, including infinity. -/
theorem lawNorm_le_alphaPlus_pow_mul [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (x : (Fin (d + 1) → ι) → E) :
    lawNorm ν s x ≤ alphaPlus E ν s ^ d * productNorm ν s x := by
  induction d with
  | zero => rw [pow_zero, one_mul, productNorm_fin_one]
  | succ d ih =>
    calc lawNorm ν s x
        ≤ alphaPlus E ν s * doubleNorm ν s fun p : ι × (Fin (d + 1) → ι) ↦ x (Fin.cons p.1 p.2) :=
          (lawNorm_cons_eq x).symm.trans_le (lawNorm_le_alphaPlus_mul hν _)
      _ ≤ alphaPlus E ν s * (alphaPlus E ν s ^ d * eLpNorm (fun a : ι → 𝕜 ↦
            productNorm ν s fun i ↦ ∑ k, a k • x (Fin.cons k i)) s (Measure.pi fun _ ↦ ν)) := by
          rw [doubleNorm_eq_eLpNorm_lawNorm]
          gcongr
          exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s
            (measurable_lawNorm_apply fun i ↦ (by fun_prop : Continuous fun a : ι → 𝕜 ↦
              ∑ k, a k • x (Fin.cons k i)).stronglyMeasurable).aestronglyMeasurable
            (.of_forall fun a ↦ by simpa only [eNorm_eq_self] using ih _)
      _ = alphaPlus E ν s ^ (d + 1) * productNorm ν s x := by
          rw [productNorm_succ, pow_succ', mul_assoc]

/-- **Independent entries dominate products of several families.** For a sign-symmetric
unimodular law, the random norm of an array indexed by `d + 1`-tuples with products of `d + 1`
independent families is at most `(αₛ⁻) ^ d` times its random norm with independent entry
coefficients. This holds at every moment, including infinity. -/
theorem productNorm_le_alphaMinus_pow_mul [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (x : (Fin (d + 1) → ι) → E) :
    productNorm ν s x ≤ alphaMinus E ν s ^ d * lawNorm ν s x := by
  induction d with
  | zero => rw [pow_zero, one_mul, productNorm_fin_one]
  | succ d ih =>
    calc productNorm ν s x
        = eLpNorm (fun a : ι → 𝕜 ↦ productNorm ν s fun i ↦ ∑ k, a k • x (Fin.cons k i)) s
            (Measure.pi fun _ ↦ ν) := productNorm_succ x
      _ ≤ alphaMinus E ν s ^ d * doubleNorm ν s
            fun p : ι × (Fin (d + 1) → ι) ↦ x (Fin.cons p.1 p.2) := by
          rw [doubleNorm_eq_eLpNorm_lawNorm]
          exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s
            (measurable_productNorm_sum_smul_cons x).aestronglyMeasurable
            (.of_forall fun a ↦ by simpa only [eNorm_eq_self] using ih _)
      _ ≤ alphaMinus E ν s ^ d * (alphaMinus E ν s * lawNorm ν s x) := by
          gcongr
          exact (doubleNorm_le_alphaMinus_mul hν _).trans_eq (by rw [lawNorm_cons_eq])
      _ = alphaMinus E ν s ^ (d + 1) * lawNorm ν s x := by
          rw [pow_succ, mul_assoc]

/-- **Contraction with products of several families.** For a unit probability law and `1 ≤ s`,
multiplying an array indexed by `d + 1`-tuples entrywise by scalars `a` multiplies its random
norm with products of `d + 1` independent families by at most `(αₛ⁺ αₛ⁻) ^ d ‖a‖∞`. -/
theorem productNorm_smul_le_alphaPlus_mul_alphaMinus_pow_mul_enorm (hν : IsUnitLaw ν)
    (hs : 1 ≤ s) (a : (Fin (d + 1) → ι) → 𝕜) (x : (Fin (d + 1) → ι) → E) :
    productNorm ν s (a • x) ≤
      (alphaPlus E ν s * alphaMinus E ν s) ^ d * ‖a‖ₑ * productNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  calc productNorm ν s (a • x)
      ≤ alphaMinus E ν s ^ d * lawNorm ν s (a • x) :=
        productNorm_le_alphaMinus_pow_mul hν.ae_norm_eq_one _
    _ ≤ alphaMinus E ν s ^ d * (‖a‖ₑ * lawNorm ν s x) := by
        gcongr
        exact lawNorm_smul_le_of_forall_norm_le hν.symmetricLaw hs (M := ‖a‖₊)
          (fun i ↦ norm_le_pi_norm a i) x
    _ ≤ alphaMinus E ν s ^ d * (‖a‖ₑ * (alphaPlus E ν s ^ d * productNorm ν s x)) := by
        gcongr
        exact lawNorm_le_alphaPlus_pow_mul hν.ae_norm_eq_one x
    _ = (alphaPlus E ν s * alphaMinus E ν s) ^ d * ‖a‖ₑ * productNorm ν s x := by
        rw [mul_pow]
        ring

/-- The slice of `d + 2`-tuples, of width `k + 1`, where all indices after the first two vanish:
an array supported there has the random norm and the product random norm of a two-dimensional
array. -/
private theorem exists_slice {k : ℕ} (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (y : Fin (k + 1) × Fin (k + 1) → E) :
    ∃ x : (Fin (d + 2) → Fin (k + 1)) → E,
      lawNorm ν s x = lawNorm ν s y ∧ productNorm ν s x = doubleNorm ν s y :=
  ⟨_, lawNorm_extend_cons_cons_const 0 y, productNorm_extend_cons_cons_const hν 0 y⟩

/-- **Contraction with products of a fixed number of families.** For a unit probability law,
`1 ≤ s` and any fixed number `d + 2 ≥ 2` of independent families, the contraction constant `αₛ`
is finite if and only if entrywise multiplication by scalars of modulus at most one is bounded,
uniformly in the width, in the random norm with products of `d + 2` families. -/
theorem maskConst_full_lt_top_iff_exists_productNorm_smul_le (hν : IsUnitLaw ν) (hs : 1 ≤ s) :
    maskConst E .full ν s < ∞ ↔ ∃ C : ℝ≥0, ∀ (k : ℕ) (x : (Fin (d + 2) → Fin k) → E)
      (a : (Fin (d + 2) → Fin k) → 𝕜),
        productNorm ν s (a • x) ≤ C * ‖a‖ₑ * productNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  constructor
  · intro hα
    refine ⟨((maskConst E .full ν s * maskConst E .full ν s) ^ (d + 1)).toNNReal,
      fun k x a ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.pow_ne_top (ENNReal.mul_ne_top hα.ne hα.ne))]
    refine (productNorm_smul_le_alphaPlus_mul_alphaMinus_pow_mul_enorm hν hs a x).trans ?_
    gcongr
    · exact alphaPlus_le_maskConst_full hν
    · exact alphaMinus_le_maskConst_full hν
  · rintro ⟨C, hC⟩
    refine lt_of_le_of_lt (maskConst_le_of_forall fun k y a ha ↦ ?_) (ENNReal.coe_lt_top (r := C))
    cases k with
    | zero => simp [Subsingleton.elim y 0]
    | succ k =>
      classical
      set φ : Fin (k + 1) × Fin (k + 1) → Fin (d + 2) → Fin (k + 1) :=
        fun p ↦ Fin.cons p.1 (Fin.cons p.2 fun _ : Fin d ↦ 0)
      -- Place `y` and `a` on the slice where all indices after the first two vanish.
      have hsmul : Function.extend φ (a • y) 0 = Function.extend φ a 0 • Function.extend φ y 0 := by
        funext i
        simp only [Pi.smul_apply', Function.extend_def]
        split_ifs <;> simp
      have ha : ‖Function.extend φ a 0‖ₑ ≤ 1 := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_one.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
        rw [Function.extend_def]
        split_ifs
        · exact Mask.allowed_full_iff.1 ha _
        · simp
      calc doubleNorm ν s (a • y) = productNorm ν s (Function.extend φ (a • y) 0) :=
            (productNorm_extend_cons_cons_const hν.ae_norm_eq_one 0 _).symm
        _ ≤ C * ‖Function.extend φ a 0‖ₑ * productNorm ν s (Function.extend φ y 0) := by
            rw [hsmul]
            exact hC _ _ _
        _ ≤ C * 1 * productNorm ν s (Function.extend φ y 0) := by gcongr
        _ = C * doubleNorm ν s y := by
            rw [mul_one, productNorm_extend_cons_cons_const hν.ae_norm_eq_one]

/-- **Comparison with products of a fixed number of families.** For a unit probability law,
`1 ≤ s` and any fixed number `d + 2 ≥ 2` of independent families, the contraction constant `αₛ`
is finite if and only if the random norms with independent entries and with products of `d + 2`
families are comparable in both directions, uniformly in the width. -/
theorem maskConst_full_lt_top_iff_exists_lawNorm_le_and_productNorm_le (hν : IsUnitLaw ν)
    (hs : 1 ≤ s) :
    maskConst E .full ν s < ∞ ↔ ∃ C : ℝ≥0, ∀ (k : ℕ) (x : (Fin (d + 2) → Fin k) → E),
      lawNorm ν s x ≤ C * productNorm ν s x ∧ productNorm ν s x ≤ C * lawNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  constructor
  · intro hα
    refine ⟨(maskConst E .full ν s ^ (d + 1)).toNNReal, fun k x ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.pow_ne_top hα.ne)]
    refine ⟨(lawNorm_le_alphaPlus_pow_mul hν.ae_norm_eq_one x).trans ?_,
      (productNorm_le_alphaMinus_pow_mul hν.ae_norm_eq_one x).trans ?_⟩
    · gcongr
      exact alphaPlus_le_maskConst_full hν
    · gcongr
      exact alphaMinus_le_maskConst_full hν
  · rintro ⟨C, hC⟩
    refine lt_of_le_of_lt (maskConst_le_of_forall fun k y a ha ↦ ?_)
      (ENNReal.coe_lt_top (r := C * C))
    cases k with
    | zero => simp [Subsingleton.elim y 0]
    | succ k =>
      -- The bounds for `d + 2` families restrict to two families on a slice.
      have h₂ (y : Fin (k + 1) × Fin (k + 1) → E) :
          lawNorm ν s y ≤ C * doubleNorm ν s y ∧ doubleNorm ν s y ≤ C * lawNorm ν s y := by
        obtain ⟨x, hl, hp⟩ := exists_slice (d := d) (s := s) hν.ae_norm_eq_one y
        rw [← hl, ← hp]
        exact hC _ x
      calc doubleNorm ν s (a • y) ≤ C * lawNorm ν s (a • y) := (h₂ _).2
        _ ≤ C * lawNorm ν s y := by
            gcongr
            simpa using lawNorm_smul_le_of_forall_norm_le hν.symmetricLaw hs (M := 1)
              (Mask.allowed_full_iff.1 ha) y
        _ ≤ C * (C * doubleNorm ν s y) := by
            gcongr
            exact (h₂ y).1
        _ = ↑(C * C) * doubleNorm ν s y := by
            rw [ENNReal.coe_mul, mul_assoc]

end TauCeti.TypeCotype
