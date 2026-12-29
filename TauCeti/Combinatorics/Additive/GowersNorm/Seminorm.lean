/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Combinatorics.Additive.GowersNorm.CauchySchwarz

/-!
# Box norms are seminorms

Let `X 0, …, X (k - 1)` carry probability measures `μ i`, with product `P = Measure.pi μ`. This file
shows that for `k ≠ 0` the box norm is a seminorm on `L^(2 ^ k)(P)`, dominated by the `L^(2 ^ k)`
norm, and that it does not see measure-preserving changes of the coordinates. The triangle
inequality holds in dimension zero too. Homogeneity, dependence on almost everywhere classes only,
and invariance under measure-preserving maps of the coordinates hold for σ-finite `μ i`.

The triangle inequality is the substantial statement. The box inner product is additive in the
function at each vertex, so that of the constant family `F + G` expands into `2 ^ 2 ^ k` box inner
products of families with values in `{F, G}` (`TauCeti.MeasureTheory.boxInner_add`), and the
Gowers–Cauchy–Schwarz inequality `TauCeti.MeasureTheory.norm_boxInner_le` bounds each of them by the
matching term in the expansion of `(boxNorm μ F + boxNorm μ G) ^ 2 ^ k`.

## Main results

* `TauCeti.MeasureTheory.boxNorm_add_le`: **the triangle inequality** for box norms;
* `TauCeti.MeasureTheory.boxNorm_smul`, `TauCeti.MeasureTheory.boxNorm_conj`,
  `TauCeti.MeasureTheory.boxNorm_const`: homogeneity, invariance under complex conjugation, and the
  value `‖c‖` on a constant function `c`;
* `TauCeti.MeasureTheory.boxNorm_le_eLpNorm`, `TauCeti.MeasureTheory.boxNorm_le_of_ae_norm_le`: the
  box norm is at most the `L^(2 ^ k)` norm, and at most any almost everywhere bound for the norm of
  the function;
* `TauCeti.MeasureTheory.boxNorm_congr_ae`: the box norm depends only on the almost everywhere
  class of the function;
* `TauCeti.MeasureTheory.boxNorm_comp_measurePreserving`: the box norm is invariant under pullback
  along a product of measure-preserving maps `T i : X' i → X i`.

## References

* W. T. Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*, Ann. of Math.
  166 (2007) 897–946.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

/-! ### Homogeneity and conjugation -/

/-- The box norm is invariant under complex conjugation. -/
@[simp]
theorem boxNorm_conj (F : (∀ i, X i) → ℂ) : boxNorm μ (fun x ↦ conj (F x)) = boxNorm μ F := by
  rw [boxNorm_def, boxNorm_def, boxInner_conj μ fun _ ↦ F, Complex.conj_re]

/-- The box norm of the zero function is zero. -/
@[simp]
theorem boxNorm_zero : boxNorm μ (0 : (∀ i, X i) → ℂ) = 0 := by
  have h : boxInner μ (fun _ ↦ 0) = 0 := by simp [boxInner_def]
  rw [boxNorm_def, h, Complex.zero_re, Real.zero_rpow (by positivity)]

/-- **Homogeneity of the box norm**, in positive dimension. No integrability is assumed. -/
theorem boxNorm_smul [∀ i, SigmaFinite (μ i)] (hk : k ≠ 0) (c : ℂ) (F : (∀ i, X i) → ℂ) :
    boxNorm μ (c • F) = ‖c‖ * boxNorm μ F := by
  have : NeZero k := ⟨hk⟩
  have hc : ∏ ω : Fin k → Bool, conjPow ω c = ((‖c‖ ^ 2 ^ k : ℝ) : ℂ) := by
    simp [prod_conjPow]
  rw [boxNorm_def, boxInner_smul μ (fun _ ↦ c) fun _ ↦ F, hc, Complex.re_ofReal_mul,
    Real.mul_rpow (by positivity) (re_boxInner_const_nonneg μ hk F), ← boxNorm_def]
  congr 1
  simpa using Real.pow_rpow_inv_natCast (norm_nonneg c) (pow_ne_zero k two_ne_zero)

/-- The box norm is invariant under negation, in positive dimension. -/
@[simp]
theorem boxNorm_neg [∀ i, SigmaFinite (μ i)] (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    boxNorm μ (-F) = boxNorm μ F := by
  simpa using boxNorm_smul μ hk (-1) F

/-! ### Almost everywhere equality -/

section SigmaFinite

variable [∀ i, SigmaFinite (μ i)]

/-- The box inner product depends only on the almost everywhere classes of the functions of the
family. -/
theorem boxInner_congr_ae {F G : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (h : ∀ ω, F ω =ᵐ[Measure.pi μ] G ω) : boxInner μ F = boxInner μ G := by
  rw [boxInner_def, boxInner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun ω ↦
    (quasiMeasurePreserving_select μ ω).ae (h ω)] with x hx
  simp only [hx]

/-- The box norm depends only on the almost everywhere class of the function. -/
theorem boxNorm_congr_ae {F G : (∀ i, X i) → ℂ} (h : F =ᵐ[Measure.pi μ] G) :
    boxNorm μ F = boxNorm μ G := by
  rw [boxNorm_def, boxNorm_def, boxInner_congr_ae μ fun _ ↦ h]

/-! ### Changing the coordinates -/

section Comp

variable {X' : Fin k → Type*} [∀ i, MeasurableSpace (X' i)] {μ' : ∀ i, Measure (X' i)}
  {T : ∀ i, X' i → X i}

/-- The box inner product is invariant under pulling back every function of the family along a
product of measure-preserving maps of the coordinates. -/
theorem boxInner_comp_measurePreserving (hT : ∀ i, MeasurePreserving (T i) (μ' i) (μ i))
    {F : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, AEStronglyMeasurable (F ω) (Measure.pi μ)) :
    boxInner μ' (fun ω x ↦ F ω fun i ↦ T i (x i)) = boxInner μ F := by
  have (i : Fin k) : SigmaFinite (μ' i) :=
    .of_map _ (hT i).aemeasurable ((hT i).map_eq ▸ inferInstance)
  have hpi := measurePreserving_pi μ' μ hT
  have hprod := hpi.prod hpi
  have hsel (ω : Fin k → Bool) (x₀ x₁ : ∀ i, X' i) :
      (fun i ↦ T i (select ω x₀ x₁ i)) = select ω (fun i ↦ T i (x₀ i)) fun i ↦ T i (x₁ i) := by
    ext i
    simp only [select_apply, apply_ite (T i)]
  have hmeas : AEStronglyMeasurable (fun x : (∀ i, X i) × (∀ i, X i) ↦
      ∏ ω, conjPow ω (F ω (select ω x.1 x.2))) ((Measure.pi μ).prod (Measure.pi μ)) :=
    Finset.aestronglyMeasurable_fun_prod _ fun ω _ ↦
      (continuous_conjPow ω).comp_aestronglyMeasurable
        ((hF ω).comp_quasiMeasurePreserving (quasiMeasurePreserving_select μ ω))
  simp only [boxInner_def, hsel]
  rw [← hprod.map_eq] at hmeas ⊢
  exact (integral_map hprod.aemeasurable hmeas).symm

/-- **Invariance of the box norm under measure-preserving maps of the coordinates.** -/
theorem boxNorm_comp_measurePreserving (hT : ∀ i, MeasurePreserving (T i) (μ' i) (μ i))
    {F : (∀ i, X i) → ℂ} (hF : AEStronglyMeasurable F (Measure.pi μ)) :
    boxNorm μ' (fun x ↦ F fun i ↦ T i (x i)) = boxNorm μ F := by
  rw [boxNorm_def, boxNorm_def, boxInner_comp_measurePreserving μ hT fun _ ↦ hF]

end Comp

end SigmaFinite

variable [∀ i, IsProbabilityMeasure (μ i)]

/-! ### Constants and upper bounds -/

/-- In positive dimension, the box norm of a constant function is the norm of the constant. -/
@[simp]
theorem boxNorm_const (hk : k ≠ 0) (c : ℂ) : boxNorm μ (fun _ ↦ c) = ‖c‖ := by
  have h₁ : boxNorm μ (1 : (∀ i, X i) → ℂ) = 1 := by simp [boxNorm_def, boxInner_def]
  have h : (fun _ ↦ c : (∀ i, X i) → ℂ) = c • 1 := by
    ext
    simp
  rw [h, boxNorm_smul μ hk, h₁, mul_one]

/-- **Hölder's bound for the box inner product**: it is at most the product of the `L^(2 ^ k)`
norms of the functions of the family. -/
theorem norm_boxInner_le_prod_eLpNorm {F : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) :
    ‖boxInner μ F‖ ≤ ∏ ω, (eLpNorm (F ω) (2 ^ k) (Measure.pi μ)).toReal := by
  rw [boxInner_def]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_prod_conjPow_select_le (Fintype.card_fin k) hF)

/-- The box norm is at most the `L^(2 ^ k)` norm. -/
theorem boxNorm_le_eLpNorm {F : (∀ i, X i) → ℂ} (hF : MemLp F (2 ^ k) (Measure.pi μ)) :
    boxNorm μ F ≤ (eLpNorm F (2 ^ k) (Measure.pi μ)).toReal := by
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) ENNReal.toReal_nonneg ?_
  rw [boxNorm_pow_eq_re_boxInner]
  simpa using (Complex.re_le_norm _).trans (norm_boxInner_le_prod_eLpNorm μ fun _ ↦ hF)

/-- The box inner product of functions bounded almost everywhere by `C` in norm is at most
`C ^ 2 ^ k` in norm. No measurability is assumed. -/
theorem norm_boxInner_le_of_ae_norm_le {F : (Fin k → Bool) → (∀ i, X i) → ℂ} {C : ℝ}
    (hF : ∀ ω, ∀ᵐ x ∂Measure.pi μ, ‖F ω x‖ ≤ C) : ‖boxInner μ F‖ ≤ C ^ 2 ^ k := by
  rw [boxInner_def]
  refine (norm_integral_le_of_norm_le_const (C := C ^ 2 ^ k) ?_).trans_eq (by simp)
  filter_upwards [ae_all_iff.2 fun ω ↦
    (measurePreserving_select μ ω).quasiMeasurePreserving.ae (hF ω)] with x hx
  simp only [norm_prod, norm_conjPow]
  exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ω _ ↦ hx ω).trans_eq (by simp)

/-- A function bounded almost everywhere by `C` in norm has box norm at most `C`. No measurability
is assumed. -/
theorem boxNorm_le_of_ae_norm_le {F : (∀ i, X i) → ℂ} {C : ℝ}
    (hF : ∀ᵐ x ∂Measure.pi μ, ‖F x‖ ≤ C) : boxNorm μ F ≤ C := by
  obtain ⟨x, hx⟩ := hF.exists
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) ((norm_nonneg _).trans hx) ?_
  rw [boxNorm_pow_eq_re_boxInner]
  exact (Complex.re_le_norm _).trans (norm_boxInner_le_of_ae_norm_le μ fun _ ↦ hF)

/-! ### The triangle inequality -/

/-- **The triangle inequality for box norms**, for functions in `L^(2 ^ k)`. -/
theorem boxNorm_add_le {F G : (∀ i, X i) → ℂ} (hF : MemLp F (2 ^ k) (Measure.pi μ))
    (hG : MemLp G (2 ^ k) (Measure.pi μ)) :
    boxNorm μ (F + G) ≤ boxNorm μ F + boxNorm μ G := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- In dimension zero the box norm is the real part of the box inner product, which is
    -- additive.
    have hre (H : (∀ i : Fin 0, X i) → ℂ) : boxNorm μ H = (boxInner μ fun _ ↦ H).re := by
      simpa using boxNorm_pow_eq_re_boxInner μ H
    have h := boxInner_update_add μ (F := fun _ ↦ F) (0 : Fin 0 → Bool)
      (fun ω hω ↦ absurd (Subsingleton.elim ω 0) hω) hF hG
    simp only [Function.update_eq_const_of_subsingleton, ← Function.const_def] at h
    rw [hre, hre, hre, h, Complex.add_re]
  have hsum : ‖boxInner μ fun _ ↦ F + G‖ ≤ (boxNorm μ F + boxNorm μ G) ^ 2 ^ k := by
    rw [boxInner_add μ (F := fun _ ↦ F) (G := fun _ ↦ G) (fun _ ↦ hF) (fun _ ↦ hG)]
    calc _ ≤ ∑ S : (Fin k → Bool) → Bool, ‖boxInner μ fun ω ↦ if S ω then G else F‖ :=
          norm_sum_le _ _
      _ ≤ ∑ S : (Fin k → Bool) → Bool, ∏ ω, if S ω then boxNorm μ G else boxNorm μ F := by
          refine sum_le_sum fun S _ ↦ ?_
          have hS (ω : Fin k → Bool) : MemLp (if S ω then G else F) (2 ^ k) (Measure.pi μ) := by
            split_ifs
            exacts [hG, hF]
          refine (norm_boxInner_le μ hk (fun ω ↦ if S ω then G else F) hS).trans_eq ?_
          exact prod_congr rfl fun ω _ ↦ apply_ite (boxNorm μ) _ _ _
      _ = ∏ _ω : Fin k → Bool, ∑ b : Bool, if b then boxNorm μ G else boxNorm μ F :=
          (Fintype.prod_sum fun (_ : Fin k → Bool) (b : Bool) ↦
            if b then boxNorm μ G else boxNorm μ F).symm
      _ = _ := by simp [add_comm]
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
    (add_nonneg (boxNorm_nonneg μ hk F) (boxNorm_nonneg μ hk G)) ?_
  rw [boxNorm_pow_eq_re_boxInner]
  exact (Complex.re_le_norm _).trans hsum

end TauCeti.MeasureTheory
