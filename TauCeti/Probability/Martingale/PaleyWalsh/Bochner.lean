/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Paley–Walsh transform bounds in Bochner spaces

A finite Paley–Walsh transform estimate in a fibre holds with the same constant in its
Bochner Lᵖ space at the matching exponent. The test may have arbitrary finite atom masses,
arbitrary deterministic scalar coefficients, and an initial value and initial coefficient.
In particular this applies to the uniform sign cube and to both real signs and complex phases.

The proof uses finite weighted Fubini, so the inner measure need not be σ-finite. No
independence or fairness hypothesis is needed beyond whatever is used to establish the
original finite test.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {Ω α E 𝕜 : Type*} [MeasurableSpace α] {ν : Measure α}
  [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- For each time `j` and sample point `ω`, evaluation of an Lᵖ-valued Paley–Walsh path
agrees a.e. with the path of evaluated amplitudes. The null set may depend on `j` and `ω`. -/
theorem coeFn_paleyWalshProcess (r : ℕ → Ω → Bool) (x : Lp E p ν)
    (v : (n : ℕ) → (Fin n → Bool) → Lp E p ν) (j : ℤ) (ω : Ω) :
    ⇑(paleyWalshProcess r x v j ω) =ᵐ[ν]
      fun t ↦ paleyWalshProcess r (x t) (fun n e ↦ v n e t) j ω := by
  simp only [paleyWalshProcess_apply]
  refine (Lp.coeFn_add _ _).trans (EventuallyEq.add .rfl ?_)
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  have hinc (k : ℕ) : ⇑(paleyWalshIncrement r v k ω) =ᵐ[ν]
      fun t ↦ paleyWalshIncrement r (fun n e ↦ v n e t) k ω := by
    cases h : r k ω
    · simp only [paleyWalshIncrement_apply, h, Bool.false_eq_true, ite_false]
      filter_upwards [Lp.coeFn_neg (v k (bitPrefix r k ω))] with t ht
      simpa only [Pi.neg_apply] using ht
    · simp only [paleyWalshIncrement_apply, h, ite_true]
      exact EventuallyEq.rfl
  filter_upwards [ae_all_iff.2 hinc] with t ht
  exact Finset.sum_congr rfl fun k _ ↦ ht k

variable [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- An almost-everywhere bound for the evaluated fibre paths lifts to the Bochner space
at the matching finite exponent, without any restriction on the inner measure. -/
theorem paleyWalshProcess_transform_bound_Lp_of_ae [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (r : ℕ → Ω → Bool)
    (hp : p ≠ ∞) (j : ℤ) (a : 𝕜) (c : ℕ → 𝕜) {C : ℝ≥0∞}
    (x : Lp E p ν) (v : (n : ℕ) → (Fin n → Bool) → Lp E p ν)
    (h : ∀ᵐ t ∂ν,
      eLpNorm (paleyWalshProcess r (a • x t) (fun n e ↦ c n • v n e t) j) p μ ≤
        C * eLpNorm (paleyWalshProcess r (x t) (fun n e ↦ v n e t) j) p μ) :
    eLpNorm (paleyWalshProcess r (a • x) (fun n e ↦ c n • v n e) j) p μ ≤
      C * eLpNorm (paleyWalshProcess r x v j) p μ := by
  apply eLpNorm_le_mul_of_ae_section_le _ _ hp
  have hcoe := ae_all_iff.2 fun ω ↦ coeFn_paleyWalshProcess r x v j ω
  have hcoe' := ae_all_iff.2 fun ω ↦ coeFn_paleyWalshProcess r (a • x)
    (fun n e ↦ c n • v n e) j ω
  have hsmul : ∀ᵐ t ∂ν, ∀ n e, (c n • v n e : Lp E p ν) t = c n • v n e t :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun e ↦ Lp.coeFn_smul (c n) (v n e)
  filter_upwards [hcoe, hcoe', hsmul, Lp.coeFn_smul a x, h] with t ht ht' hs hx hbound
  simpa only [ht, ht', hs, hx, Pi.smul_apply] using hbound

/-- A fixed finite Paley–Walsh scalar transform bound lifts to the Bochner space at the
matching finite exponent, retaining exactly the same constant. This includes a separately
transformed initial value and requires no σ-finiteness of the inner measure. -/
theorem paleyWalshProcess_transform_bound_Lp [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (r : ℕ → Ω → Bool)
    (hp : p ≠ ∞) (j : ℤ) (a : 𝕜) (c : ℕ → 𝕜) {C : ℝ≥0∞}
    (h : ∀ (x : E) (v : (n : ℕ) → (Fin n → Bool) → E),
      eLpNorm (paleyWalshProcess r (a • x) (fun n e ↦ c n • v n e) j) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v j) p μ)
    (x : Lp E p ν) (v : (n : ℕ) → (Fin n → Bool) → Lp E p ν) :
    eLpNorm (paleyWalshProcess r (a • x) (fun n e ↦ c n • v n e) j) p μ ≤
      C * eLpNorm (paleyWalshProcess r x v j) p μ :=
  paleyWalshProcess_transform_bound_Lp_of_ae μ r hp j a c x v
    (.of_forall fun t ↦ h (x t) (fun n e ↦ v n e t))

/-- When the inner measure has a measurable set of positive finite mass, the admissible
constants for a finite Paley–Walsh transform are exactly those for its fibre. -/
theorem paleyWalshProcess_transform_bound_Lp_iff [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (r : ℕ → Ω → Bool)
    (hp : p ≠ ∞) {s : Set α} (hs : MeasurableSet s) (hs0 : ν s ≠ 0) (hs_top : ν s ≠ ∞)
    (j : ℤ) (a : 𝕜) (c : ℕ → 𝕜) (C : ℝ≥0∞) :
    (∀ (x : Lp E p ν) (v : (n : ℕ) → (Fin n → Bool) → Lp E p ν),
      eLpNorm (paleyWalshProcess r (a • x) (fun n e ↦ c n • v n e) j) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v j) p μ) ↔
    (∀ (x : E) (v : (n : ℕ) → (Fin n → Bool) → E),
      eLpNorm (paleyWalshProcess r (a • x) (fun n e ↦ c n • v n e) j) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v j) p μ) := by
  refine ⟨?_, fun h ↦ paleyWalshProcess_transform_bound_Lp μ r hp j a c h⟩
  intro h x v
  let J : E →ₗ[𝕜] Lp E p ν := indicatorConstLpₗ 𝕜 p hs hs_top
  have hmap (z : E) (w : (n : ℕ) → (Fin n → Bool) → E) :
      paleyWalshProcess r (J z) (fun n e ↦ J (w n e)) j =
        fun ω ↦ J (paleyWalshProcess r z w j ω) := by
    funext ω
    simp only [paleyWalshProcess_apply, paleyWalshIncrement_apply,
      map_add, map_sum, apply_ite, map_neg]
  have htest := h (J x) (fun n e ↦ J (v n e))
  simp_rw [← map_smul, hmap] at htest
  exact (eLpNorm_indicatorConstLp_comp_le_mul_iff hp hs hs0 hs_top _ _ C).mp htest

end TauCeti
