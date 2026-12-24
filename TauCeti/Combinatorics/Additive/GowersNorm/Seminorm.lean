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

Let `k ≠ 0` and let `X 0, …, X (k - 1)` carry probability measures `μ i`, with product
`P = Measure.pi μ`. This file shows that the box norm is a seminorm on `L^(2 ^ k)(P)`, dominated by
the `L^(2 ^ k)` norm, and that it does not see measure-preserving changes of the coordinates.

The triangle inequality is the substantial statement. The box inner product is additive in the
function at each vertex, so that of the constant family `F + G` expands into `2 ^ 2 ^ k` box inner
products of families with values in `{F, G}`
(`TauCeti.MeasureTheory.boxInner_add_eq_sum_piecewise`), and the Gowers–Cauchy–Schwarz inequality
`TauCeti.MeasureTheory.norm_boxInner_le` bounds each of them by the matching term in the expansion
of `(boxNorm μ F + boxNorm μ G) ^ 2 ^ k`.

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

/-- Scaling the function at each vertex `ω` by `c ω` scales the box inner product by
`∏ ω, conjPow ω (c ω)`. -/
theorem boxInner_smul (c : (Fin k → Bool) → ℂ) (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ (fun ω ↦ c ω • F ω) = (∏ ω, conjPow ω (c ω)) * boxInner μ F := by
  simp only [boxInner_def, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, map_mul,
    prod_mul_distrib]

/-- Conjugating every function of the family conjugates the box inner product. -/
theorem boxInner_conj (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ (fun ω x ↦ conj (F ω x)) = conj (boxInner μ F) := by
  simp only [boxInner_def, ← integral_conj, conjPow_conj, map_prod]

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

variable [∀ i, IsProbabilityMeasure (μ i)]

/-! ### Almost everywhere equality, constants and upper bounds -/

/-- The box inner product depends only on the almost everywhere classes of the functions of the
family. -/
theorem boxInner_congr_ae {F G : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (h : ∀ ω, F ω =ᵐ[Measure.pi μ] G ω) : boxInner μ F = boxInner μ G := by
  rw [boxInner_def, boxInner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun ω ↦
    (measurePreserving_select μ ω).quasiMeasurePreserving.ae (h ω)] with x hx
  simp only [hx]

/-- The box norm depends only on the almost everywhere class of the function. -/
theorem boxNorm_congr_ae {F G : (∀ i, X i) → ℂ} (h : F =ᵐ[Measure.pi μ] G) :
    boxNorm μ F = boxNorm μ G := by
  rw [boxNorm_def, boxNorm_def, boxInner_congr_ae μ fun _ ↦ h]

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

/-- A function bounded almost everywhere by `C` in norm has box norm at most `C`. No measurability
is assumed. -/
theorem boxNorm_le_of_ae_norm_le {F : (∀ i, X i) → ℂ} {C : ℝ}
    (hF : ∀ᵐ x ∂Measure.pi μ, ‖F x‖ ≤ C) : boxNorm μ F ≤ C := by
  obtain ⟨x, hx⟩ := hF.exists
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) ((norm_nonneg _).trans hx) ?_
  rw [boxNorm_pow_eq_re_boxInner, boxInner_def]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_integral_le_of_norm_le_const (C := C ^ 2 ^ k) ?_).trans_eq (by simp)
  filter_upwards [ae_all_iff.2 fun ω ↦
    (measurePreserving_select μ ω).quasiMeasurePreserving.ae hF] with x hx
  simp only [norm_prod, norm_conjPow]
  exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ω _ ↦ hx ω).trans_eq (by simp)

/-! ### The triangle inequality -/

/-- `Finset.prod_add` over a whole finite type, with the summands written as products of
`Finset.piecewise` families. -/
private theorem prod_add_eq_sum_prod_piecewise {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (f g : ι → R) :
    ∏ i, (f i + g i) = ∑ s : Finset ι, ∏ i, s.piecewise f g i := by
  simp only [prod_add, powerset_univ, prod_piecewise, univ_inter]

/-- **Multilinear expansion of the box inner product.** For two families `F` and `G` of functions in
`L^(2 ^ k)`, the box inner product of `F + G` is the sum, over the sets `s` of vertices, of the box
inner products of the families equal to `F` on `s` and to `G` off `s`. -/
theorem boxInner_add_eq_sum_piecewise {F G : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) (hG : ∀ ω, MemLp (G ω) (2 ^ k) (Measure.pi μ)) :
    boxInner μ (F + G) = ∑ s : Finset (Fin k → Bool), boxInner μ (s.piecewise F G) := by
  have hint (s : Finset (Fin k → Bool)) := integrable_prod_conjPow_select (Fintype.card_fin k)
    (F := s.piecewise F G) fun ω ↦ s.piecewise_cases F G (MemLp · (2 ^ k) (Measure.pi μ)) (hF ω)
      (hG ω)
  simp only [boxInner_def]
  rw [← integral_finsetSum _ fun s _ ↦ hint s]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, map_add]
  rw [prod_add_eq_sum_prod_piecewise]
  refine sum_congr rfl fun s _ ↦ prod_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

/-- **The triangle inequality for box norms.** In positive dimension, for `F` and `G` in
`L^(2 ^ k)`, the box norm of `F + G` is at most the sum of the box norms. -/
theorem boxNorm_add_le (hk : k ≠ 0) {F G : (∀ i, X i) → ℂ} (hF : MemLp F (2 ^ k) (Measure.pi μ))
    (hG : MemLp G (2 ^ k) (Measure.pi μ)) : boxNorm μ (F + G) ≤ boxNorm μ F + boxNorm μ G := by
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
    (add_nonneg (boxNorm_nonneg μ hk F) (boxNorm_nonneg μ hk G)) ?_
  have hs (s : Finset (Fin k → Bool)) (ω : Fin k → Bool) :
      MemLp (s.piecewise (fun _ ↦ F) (fun _ ↦ G) ω) (2 ^ k) (Measure.pi μ) := by
    by_cases hω : ω ∈ s <;> simpa [hω]
  calc boxNorm μ (F + G) ^ 2 ^ k = (boxInner μ ((fun _ ↦ F) + fun _ ↦ G)).re :=
        boxNorm_pow_eq_re_boxInner μ _
    _ ≤ ‖∑ s : Finset (Fin k → Bool), boxInner μ (s.piecewise (fun _ ↦ F) fun _ ↦ G)‖ := by
        rw [boxInner_add_eq_sum_piecewise μ (fun _ ↦ hF) fun _ ↦ hG]
        exact Complex.re_le_norm _
    _ ≤ ∑ s : Finset (Fin k → Bool), ∏ ω, boxNorm μ (s.piecewise (fun _ ↦ F) (fun _ ↦ G) ω) :=
        (norm_sum_le _ _).trans <| sum_le_sum fun s _ ↦ norm_boxInner_le μ hk _ (hs s)
    _ = ∏ _ω : Fin k → Bool, (boxNorm μ F + boxNorm μ G) := by
        rw [prod_add_eq_sum_prod_piecewise]
        refine sum_congr rfl fun s _ ↦ prod_congr rfl fun ω _ ↦ ?_
        by_cases hω : ω ∈ s <;> simp [hω]
    _ = _ := by simp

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
  have (i : Fin k) : IsProbabilityMeasure (μ' i) :=
    have : IsProbabilityMeasure ((μ' i).map (T i)) := (hT i).map_eq ▸ inferInstance
    Measure.isProbabilityMeasure_of_map (hT i).aemeasurable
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
        ((hF ω).comp_measurePreserving (measurePreserving_select μ ω))
  simp only [boxInner_def, hsel]
  rw [← hprod.map_eq] at hmeas ⊢
  exact (integral_map hprod.aemeasurable hmeas).symm

/-- **Invariance of the box norm under measure-preserving maps of the coordinates.** -/
theorem boxNorm_comp_measurePreserving (hT : ∀ i, MeasurePreserving (T i) (μ' i) (μ i))
    {F : (∀ i, X i) → ℂ} (hF : AEStronglyMeasurable F (Measure.pi μ)) :
    boxNorm μ' (fun x ↦ F fun i ↦ T i (x i)) = boxNorm μ F := by
  rw [boxNorm_def, boxNorm_def, boxInner_comp_measurePreserving μ hT fun _ ↦ hF]

end Comp

end TauCeti.MeasureTheory
