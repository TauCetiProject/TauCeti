/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Cpow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.Order.BigOperators.ArithmeticProgression

/-!
# Mixed coordinate derivatives of complex powers of `a + ‖ξ‖²`

For `a ≥ 0` and a complex order `z`, consider the symbol `ξ ↦ (a + ‖ξ‖²) ^ (z / 2)` on
`ℝ^ι = EuclideanSpace ℝ ι`. For `a = 0` it is the homogeneous power `‖ξ‖ ^ z`, in particular the
homogeneous imaginary power `|ξ| ^ (is)`; for `a = 1` it is the complex power `⟨ξ⟩ ^ z` of the
Japanese bracket (`TauCeti.japaneseBracketCpow`), in particular the Bessel symbol of imaginary
order. Mihlin-type multiplier theorems with one derivative in each coordinate need the mixed
partial derivatives `∂ᴬ = ∏_{j ∈ A} ∂_j` of such a symbol, for each set `A` of coordinates, with
explicit bounds. This file computes them in closed form:

`∂ᴬ (a + ‖ξ‖²) ^ (z / 2) = (∏_{k < |A|} (z - 2k)) (∏_{j ∈ A} ξ_j) (a + ‖ξ‖²) ^ (z / 2 - |A|)`

(`TauCeti.addNormSqCpowMixedDeriv`). The formula comes from a coordinate chain rule for radial
functions (`TauCeti.hasDerivAt_prod_smul_comp_norm_sq_add_smul_single`): the partial derivative
in a coordinate `i ∉ A` of `(∏_{j ∈ A} ξ_j) φ(‖ξ‖²)` is `2 (∏_{j ∈ insert i A} ξ_j) φ'(‖ξ‖²)`,
since `∂ᵢ ‖ξ‖² = 2ξᵢ` and the product does not depend on `ξᵢ`. Applied to
`φ(r) = (a + r) ^ (z / 2 - n)`, the factor `2 (z / 2 - n) = z - 2n` is the next coefficient.

Since `‖ξ‖ ^ |A| |∏_{j ∈ A} ξ_j| ≤ (a + ‖ξ‖²) ^ |A|`, the weighted derivatives satisfy

`‖ξ‖ ^ |A| ‖∂ᴬ (a + ‖ξ‖²) ^ (z / 2)‖ ≤ (∏_{k < |A|} ‖z - 2k‖) (a + ‖ξ‖²) ^ (re z / 2)`

(`TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_le`), and the sum of these constants over all
sets of coordinates is at most `(‖z‖ + d) ^ d` in dimension `d`
(`TauCeti.sum_prod_range_norm_sub_two_mul_le`). For an imaginary order `z = is` the weight
`(a + ‖ξ‖²) ^ (re z / 2)` is one: the weighted mixed derivatives of `|ξ| ^ (is)` and of
`⟨ξ⟩ ^ (is)` are bounded uniformly in `ξ`, with total constant `(|s| + d) ^ d`, linear in `|s|`
in dimension one.

## Main declarations

* `TauCeti.hasDerivAt_prod_smul_comp_norm_sq_add_smul_single`: the coordinate chain rule for
  radial functions.
* `TauCeti.addNormSqCpowMixedDeriv`: the closed-form mixed derivative, with
  `TauCeti.addNormSqCpowMixedDeriv_empty`, `TauCeti.addNormSqCpowMixedDeriv_zero_empty` and
  `TauCeti.addNormSqCpowMixedDeriv_one_empty` identifying the symbol itself.
* `TauCeti.hasDerivAt_addNormSqCpowMixedDeriv`: the coordinate derivative identities, and
  `TauCeti.continuousAt_addNormSqCpowMixedDeriv`.
* `TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_le`,
  `TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le`,
  `TauCeti.sum_prod_range_norm_sub_two_mul_le`: the weighted bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Corollaries 5.3.19 and 5.5.11.
-/

public noncomputable section

open Finset Complex

namespace TauCeti

variable {ι : Type*}

section Radial

variable [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Coordinate chain rule for radial functions.** If `φ` has derivative `φ'` at `‖ξ‖²` and
`i ∉ A`, then the partial derivative in the coordinate `i` at `ξ` of
`ξ ↦ (∏_{j ∈ A} ξ_j) • φ (‖ξ‖²)` is `(2 ∏_{j ∈ insert i A} ξ_j) • φ'`. -/
theorem hasDerivAt_prod_smul_comp_norm_sq_add_smul_single {φ : ℝ → E} {φ' : E}
    {A : Finset ι} {i : ι} (hi : i ∉ A) {ξ : EuclideanSpace ℝ ι}
    (hφ : HasDerivAt φ φ' (‖ξ‖ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ (∏ j ∈ A, (ξ + t • EuclideanSpace.single i (1 : ℝ)) j) •
        φ (‖ξ + t • EuclideanSpace.single i 1‖ ^ 2))
      ((2 * ∏ j ∈ insert i A, ξ j) • φ') 0 := by
  have hprod (t : ℝ) : ∏ j ∈ A, (ξ + t • EuclideanSpace.single i (1 : ℝ)) j = ∏ j ∈ A, ξ j :=
    prod_congr rfl fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add ξ
  have hnorm : HasDerivAt (fun t : ℝ ↦ ‖ξ + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)
      (2 * ξ i) 0 := by
    simpa [EuclideanSpace.inner_single_right] using hline.norm_sq
  have h := (hφ.scomp_of_eq 0 hnorm (by simp)).const_smul (∏ j ∈ A, ξ j)
  simp_rw [hprod]
  convert h using 1
  · ext t
    simp only [Pi.smul_apply, Function.comp_apply]
  · rw [prod_insert hi, smul_smul]
    ring_nf

end Radial

section Cpow

variable [Fintype ι]

/-- The mixed partial derivative `∂ᴬ = ∏_{j ∈ A} ∂_j` of `ξ ↦ (a + ‖ξ‖²) ^ (z / 2)` in a set `A`
of coordinates, in closed form:
`(∏_{j ∈ A} ξ_j) (∏_{k < |A|} (z - 2k)) (a + ‖ξ‖²) ^ (z / 2 - |A|)`. It is the derivative
wherever `a + ‖ξ‖² > 0` (`TauCeti.hasDerivAt_addNormSqCpowMixedDeriv`). -/
def addNormSqCpowMixedDeriv (a : ℝ) (z : ℂ) (A : Finset ι) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  (∏ j ∈ A, ξ j) • ((∏ k ∈ range #A, (z - 2 * k)) * ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A))

theorem addNormSqCpowMixedDeriv_def (a : ℝ) (z : ℂ) (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv a z A ξ =
      (∏ j ∈ A, ξ j) • ((∏ k ∈ range #A, (z - 2 * k)) * ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A)) :=
  (rfl)

/-- With no coordinates differentiated, `addNormSqCpowMixedDeriv` is the symbol
`(a + ‖ξ‖²) ^ (z / 2)` itself. -/
@[simp]
theorem addNormSqCpowMixedDeriv_empty (a : ℝ) (z : ℂ) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv a z ∅ ξ = ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) := by
  simp [addNormSqCpowMixedDeriv_def]

/-- For `a = 0` the symbol is the homogeneous power `‖ξ‖ ^ z`. -/
theorem addNormSqCpowMixedDeriv_zero_empty (z : ℂ) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv 0 z ∅ ξ = (‖ξ‖ : ℂ) ^ z := by
  rw [addNormSqCpowMixedDeriv_empty, zero_add, ← Real.rpow_two,
    ← cpow_mul_ofReal_nonneg (norm_nonneg ξ), ofReal_ofNat, mul_div_cancel₀ z two_ne_zero]

/-- For `a = 1` the symbol is the complex power `⟨ξ⟩ ^ z` of the Japanese bracket. -/
theorem addNormSqCpowMixedDeriv_one_empty (z : ℂ) (ξ : EuclideanSpace ℝ ι) :
    addNormSqCpowMixedDeriv 1 z ∅ ξ = japaneseBracketCpow z ξ := by
  rw [addNormSqCpowMixedDeriv_empty, japaneseBracketCpow_def]

/-- **Coordinate derivative identity.** Where `a + ‖ξ‖² > 0`, the partial derivative in a
coordinate `i ∉ A` of `addNormSqCpowMixedDeriv a z A` is `addNormSqCpowMixedDeriv a z (insert i A)`.
-/
theorem hasDerivAt_addNormSqCpowMixedDeriv [DecidableEq ι] {a : ℝ} (z : ℂ) {A : Finset ι} {i : ι}
    (hi : i ∉ A) {ξ : EuclideanSpace ℝ ι} (hξ : 0 < a + ‖ξ‖ ^ 2) :
    HasDerivAt (fun t : ℝ ↦ addNormSqCpowMixedDeriv a z A (ξ + t • EuclideanSpace.single i 1))
      (addNormSqCpowMixedDeriv a z (insert i A) ξ) 0 := by
  have hpow : HasDerivAt (fun r : ℝ ↦
        (∏ k ∈ range #A, (z - 2 * k)) * ((a + r : ℝ) : ℂ) ^ (z / 2 - #A))
      ((∏ k ∈ range #A, (z - 2 * k)) *
        ((z / 2 - #A) * ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A - 1))) (‖ξ‖ ^ 2) :=
    (((hasStrictDerivAt_cpow_const (c := z / 2 - #A) (ofReal_mem_slitPlane.2 hξ)).hasDerivAt
      |>.comp_ofReal).comp_const_add a (‖ξ‖ ^ 2)).const_mul _
  convert hasDerivAt_prod_smul_comp_norm_sq_add_smul_single hi hpow using 1
  · ext t
    rw [addNormSqCpowMixedDeriv_def]
  · rw [addNormSqCpowMixedDeriv_def, card_insert_of_notMem hi, prod_range_succ, real_smul,
      real_smul]
    push_cast
    rw [sub_sub]
    ring

/-- Where `a + ‖ξ‖² > 0`, each mixed derivative `addNormSqCpowMixedDeriv a z A` is continuous. -/
theorem continuousAt_addNormSqCpowMixedDeriv {a : ℝ} (z : ℂ) (A : Finset ι)
    {ξ : EuclideanSpace ℝ ι} (hξ : 0 < a + ‖ξ‖ ^ 2) :
    ContinuousAt (addNormSqCpowMixedDeriv a z A) ξ := by
  have hcoord (j : ι) : Continuous fun ξ : EuclideanSpace ℝ ι ↦ ξ j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hbase : Continuous fun ξ : EuclideanSpace ℝ ι ↦ a + ‖ξ‖ ^ 2 := by fun_prop
  have hpow : ContinuousAt (fun ξ : EuclideanSpace ℝ ι ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2 - #A)) ξ :=
    (continuousAt_ofReal_cpow_const _ _ (Or.inr hξ.ne')).comp
      (f := fun ξ : EuclideanSpace ℝ ι ↦ a + ‖ξ‖ ^ 2) hbase.continuousAt
  simp_rw [funext (addNormSqCpowMixedDeriv_def a z A)]
  exact (continuous_finsetProd A fun j _ ↦ hcoord j).continuousAt.smul
    (continuousAt_const.mul hpow)

/-- **Weighted bound.** For `a ≥ 0`, the mixed derivative in a set `A` of coordinates, weighted
by `‖ξ‖ ^ |A|`, is at most `(∏_{k < |A|} ‖z - 2k‖) (a + ‖ξ‖²) ^ (re z / 2)`. For an imaginary
order `z` the bound does not depend on `ξ`. -/
theorem norm_pow_mul_norm_addNormSqCpowMixedDeriv_le {a : ℝ} (ha : 0 ≤ a) (z : ℂ)
    (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ‖ ^ #A * ‖addNormSqCpowMixedDeriv a z A ξ‖ ≤
      (∏ k ∈ range #A, ‖z - 2 * k‖) * (a + ‖ξ‖ ^ 2) ^ (z.re / 2) := by
  have hR : 0 ≤ a + ‖ξ‖ ^ 2 := by positivity
  rcases hR.eq_or_lt with h0 | hpos
  · -- The degenerate case `a = 0`, `ξ = 0`.
    have hξ : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have h := norm_cpow_le ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) (z / 2)
      rw [arg_ofReal_of_nonneg hR, zero_mul, Real.exp_zero, div_one, norm_real,
        Real.norm_of_nonneg hR] at h
      simpa using h
    · rw [hξ, zero_pow (card_ne_zero.2 hA), zero_mul]
      positivity
  · have hcoord : ‖ξ‖ ^ #A * ∏ j ∈ A, ‖ξ j‖ ≤ (a + ‖ξ‖ ^ 2) ^ #A := by
      calc ‖ξ‖ ^ #A * ∏ j ∈ A, ‖ξ j‖ ≤ ‖ξ‖ ^ #A * ∏ _j ∈ A, ‖ξ‖ := by
            gcongr with j
            exact PiLp.norm_apply_le ξ j
        _ = (‖ξ‖ ^ 2) ^ #A := by rw [prod_const]; ring
        _ ≤ (a + ‖ξ‖ ^ 2) ^ #A := by gcongr; linarith
    rw [addNormSqCpowMixedDeriv_def, norm_smul, norm_mul, norm_prod, norm_prod,
      norm_cpow_eq_rpow_re_of_pos hpos, sub_re, div_ofNat_re, natCast_re]
    calc ‖ξ‖ ^ #A * ((∏ j ∈ A, ‖ξ j‖) * ((∏ k ∈ range #A, ‖z - 2 * k‖) *
          (a + ‖ξ‖ ^ 2) ^ (z.re / 2 - #A)))
        = (∏ k ∈ range #A, ‖z - 2 * k‖) *
          ((‖ξ‖ ^ #A * ∏ j ∈ A, ‖ξ j‖) * (a + ‖ξ‖ ^ 2) ^ (z.re / 2 - #A)) := by ring
      _ ≤ (∏ k ∈ range #A, ‖z - 2 * k‖) *
          ((a + ‖ξ‖ ^ 2) ^ #A * (a + ‖ξ‖ ^ 2) ^ (z.re / 2 - #A)) := by gcongr
      _ = (∏ k ∈ range #A, ‖z - 2 * k‖) * (a + ‖ξ‖ ^ 2) ^ (z.re / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos, add_sub_cancel]

/-- For an imaginary order `is`, the weighted mixed derivatives are bounded uniformly in `ξ`:
`‖ξ‖ ^ |A| ‖∂ᴬ (a + ‖ξ‖²) ^ (is / 2)‖ ≤ ∏_{k < |A|} ‖is - 2k‖`. -/
theorem norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le {a : ℝ} (ha : 0 ≤ a) (s : ℝ)
    (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ‖ ^ #A * ‖addNormSqCpowMixedDeriv a (s * I) A ξ‖ ≤ ∏ k ∈ range #A, ‖s * I - 2 * k‖ := by
  simpa using norm_pow_mul_norm_addNormSqCpowMixedDeriv_le ha (s * I) A ξ

/-- The constants of `TauCeti.norm_pow_mul_norm_addNormSqCpowMixedDeriv_le`, summed over all sets
of coordinates, are at most `(‖z‖ + d) ^ d` in dimension `d`. -/
theorem sum_prod_range_norm_sub_two_mul_le (z : ℂ) :
    ∑ A : Finset ι, ∏ k ∈ range #A, ‖z - 2 * k‖ ≤ (‖z‖ + Fintype.card ι) ^ Fintype.card ι := by
  classical
  calc ∑ A : Finset ι, ∏ k ∈ range #A, ‖z - 2 * k‖
      ≤ ∑ A ∈ (univ : Finset ι).powerset, ∏ k ∈ range #A, (‖z‖ + 2 * k) := by
        rw [powerset_univ]
        gcongr with A _ k
        refine (norm_sub_le _ _).trans_eq ?_
        simp
    _ ≤ ∏ k ∈ range (Fintype.card ι), ((‖z‖ + 1) + 2 * k) :=
        sum_powerset_prod_range_add_mul_le (norm_nonneg z) zero_le_two univ
    _ ≤ (‖z‖ + 1 + 2 * (Fintype.card ι - 1) / 2) ^ Fintype.card ι :=
        prod_range_add_mul_le_pow fun k _ ↦ by positivity
    _ = (‖z‖ + Fintype.card ι) ^ Fintype.card ι := by ring_nf

end Cpow

end TauCeti
