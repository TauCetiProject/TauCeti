/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.Mul

/-!
# Global symbol classes `S^m`

For a real order `m`, a map `a : E → F` on a real normed space is a **global symbol of order `m`**
(`TauCeti.IsGlobalSymbol m a`) when it is smooth and each of the **symbol seminorms**

`‖a‖_{m,k} = sup_ξ ⟨ξ⟩ ^ (k - m) ‖D^k a(ξ)‖`, `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`,

(`TauCeti.symbolSeminorm m k a`, valued in `ℝ≥0∞`) is finite: every derivative of order `k` is
bounded by a multiple of `⟨ξ⟩ ^ (m - k)` on the whole space. These are the symbols of type
`(1, 0)` that do not depend on a position variable, the classes `S^m` of Fourier multipliers and
of the symbols that are quantized by a representation of a Lie group, in which `E` is the dual
of the Lie algebra. Unlike `TauCeti.IsSymbolAtInfinity`, the bounds are asked for at every
point and are measured by seminorms, so that the operations below are continuous.

## Main results

* `TauCeti.isGlobalSymbol_iff`: the class in terms of explicit constants `C_k`;
* `TauCeti.symbolSeminorm_antitone`, `TauCeti.IsGlobalSymbol.mono`: `S^m ⊆ S^n` for `m ≤ n`, with
  no larger seminorms;
* `TauCeti.symbolSeminorm_fderiv`, `TauCeti.symbolSeminorm_iteratedFDeriv`,
  `TauCeti.IsGlobalSymbol.fderiv`, `TauCeti.IsGlobalSymbol.iteratedFDeriv`: a derivative of
  degree `r` maps `S^m` to `S^(m - r)`, isometrically for the seminorms;
* `TauCeti.symbolSeminorm_smul_le_of_tsupport_subset`: for `a` supported in the ball of radius
  `⟨ζ⟩ / 2` about `ζ`, the seminorm of order `0` of `⟨ζ⟩ ^ (-m) a` is at most `2 ^ |m|` times the
  seminorm of order `m` of `a`;
* `TauCeti.symbolSeminorm_bilinear_le`, `TauCeti.IsGlobalSymbol.bilinear`: for a continuous
  bilinear map `B`, `(a, b) ↦ B (a ·) (b ·)` maps `S^m × S^n` to `S^(m + n)`, with the Leibniz bound
  on the seminorms; in particular pointwise products add orders (`TauCeti.IsGlobalSymbol.mul`);
* `TauCeti.IsGlobalSymbol.sum`: finite sums stay in `S^m`;
* `TauCeti.forall_isGlobalSymbol_iff`: `⋂_m S^m` is Mathlib's Schwartz space, and
  `SchwartzMap.seminorm_le_toReal_symbolSeminorm`, `SchwartzMap.symbolSeminorm_le_seminorm` compare
  the two families of seminorms, so that the topologies agree;
* `TauCeti.symbolSeminorm_comp_smul_le`: rescaling `a ↦ a (h • ·)` with `|h| ≤ 1` does not
  increase the seminorms of order `m ≥ 0`, because `|h| ⟨ξ⟩ ≤ ⟨h ξ⟩` and `⟨h ξ⟩ ≤ ⟨ξ⟩`;
* examples: constants (`TauCeti.isGlobalSymbol_const`) have order `0` and, in positive dimension,
  no negative order (`TauCeti.not_isGlobalSymbol_const`); continuous linear maps have order `1`
  (`ContinuousLinearMap.isGlobalSymbol`) and continuous homogeneous polynomials of degree `k`
  have order `k` (`ContinuousMultilinearMap.isGlobalSymbol_apply_const`);
  `(1 + ‖ξ‖ ^ 2) ^ (s / 2)` has order `s`
  (`TauCeti.isGlobalSymbol_one_add_norm_sq_rpow`).

The semiclassical families `S^m_δ`, with constants uniform in a parameter `h`, are in
`TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Semiclassical`.

## References

* P. D. Nelson and A. Venkatesh, *The orbit method and analysis of automorphic forms*,
  Acta Math. 226 (2021), Definition 4.1 and §§4.3–4.5.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1.
-/

public section

open Finset
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace TauCeti

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-! ### The symbol seminorms -/

/-- The **symbol seminorm** `‖a‖_{m,k} = sup_ξ ⟨ξ⟩ ^ (k - m) ‖D^k a(ξ)‖` of order `m` and degree
`k`, where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`; it is `∞` when the supremum is unbounded. -/
noncomputable def symbolSeminorm (m : ℝ) (k : ℕ) (a : E → F) : ℝ≥0∞ :=
  ⨆ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖)

variable {m n : ℝ} {k : ℕ} {a : E → F} {b : E → G}

theorem ofReal_le_symbolSeminorm (m : ℝ) (k : ℕ) (a : E → F) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) ≤
      symbolSeminorm m k a :=
  le_iSup (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) *
    ‖iteratedFDeriv ℝ k a ξ‖)) ξ

theorem symbolSeminorm_le_iff {c : ℝ≥0∞} :
    symbolSeminorm m k a ≤ c ↔
      ∀ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) ≤ c :=
  iSup_le_iff

theorem symbolSeminorm_le_ofReal {C : ℝ}
    (h : ∀ ξ, (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤ C) :
    symbolSeminorm m k a ≤ ENNReal.ofReal C :=
  symbolSeminorm_le_iff.2 fun ξ ↦ ENNReal.ofReal_le_ofReal (h ξ)

/-- A pointwise bound `‖D^k a(ξ)‖ ≤ C ⟨ξ⟩ ^ (m - k)` bounds the seminorm `‖a‖_{m,k}` by `C`. -/
theorem symbolSeminorm_le_ofReal_of_norm_le {C : ℝ}
    (h : ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) :
    symbolSeminorm m k a ≤ ENNReal.ofReal C := by
  refine symbolSeminorm_le_ofReal fun ξ ↦ ?_
  calc (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖
      ≤ (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * (C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) := by
        gcongr
        exact h ξ
    _ = C := by
        rw [mul_left_comm, ← neg_sub m, one_add_norm_sq_rpow_neg_mul_rpow, mul_one]

/-- A finite seminorm `‖a‖_{m,k}` gives the pointwise bound
`‖D^k a(ξ)‖ ≤ ‖a‖_{m,k} ⟨ξ⟩ ^ (m - k)`. -/
theorem norm_iteratedFDeriv_le_toReal_symbolSeminorm (h : symbolSeminorm m k a ≠ ⊤) (ξ : E) :
    ‖iteratedFDeriv ℝ k a ξ‖ ≤ (symbolSeminorm m k a).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
  have hle : (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤
      (symbolSeminorm m k a).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_le_symbolSeminorm m k a ξ)
  calc ‖iteratedFDeriv ℝ k a ξ‖
      = (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ *
          (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
        rw [mul_comm _ ‖_‖, mul_assoc, ← neg_sub m, one_add_norm_sq_rpow_neg_mul_rpow, mul_one]
    _ ≤ (symbolSeminorm m k a).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
        gcongr

/-- The seminorm `‖a‖_{m,k}` is finite exactly when `‖D^k a(ξ)‖ ≤ C ⟨ξ⟩ ^ (m - k)` for some
constant `C`. -/
theorem symbolSeminorm_ne_top_iff :
    symbolSeminorm m k a ≠ ⊤ ↔
      ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) :=
  ⟨fun h ↦ ⟨_, norm_iteratedFDeriv_le_toReal_symbolSeminorm h⟩, fun ⟨_, hC⟩ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (symbolSeminorm_le_ofReal_of_norm_le hC)⟩

/-- **Raising the order lowers the seminorms**: `‖a‖_{n,k} ≤ ‖a‖_{m,k}` for `m ≤ n`. -/
theorem symbolSeminorm_antitone (k : ℕ) (a : E → F) :
    Antitone fun m : ℝ ↦ symbolSeminorm m k a := fun m n hmn ↦
  symbolSeminorm_le_iff.2 fun ξ ↦ (ENNReal.ofReal_le_ofReal (by
    gcongr
    · exact le_add_of_nonneg_right (by positivity))).trans (ofReal_le_symbolSeminorm m k a ξ)

/-- **Differentiation lowers the order by one**: the derivative `Da` has
`‖Da‖_{m - 1, k} = ‖a‖_{m, k + 1}`. No regularity of `a` is needed. -/
theorem symbolSeminorm_fderiv (m : ℝ) (k : ℕ) (a : E → F) :
    symbolSeminorm (m - 1) k (fderiv ℝ a) = symbolSeminorm m (k + 1) a := by
  have hexp : (k : ℝ) - (m - 1) = ((k + 1 : ℕ) : ℝ) - m := by push_cast; ring
  simp only [symbolSeminorm, norm_iteratedFDeriv_fderiv, hexp]

/-- **Differentiation of degree `r` lowers the order by `r`**: the `r`-th derivative `D^r a` has
`‖D^r a‖_{m - r, k} = ‖a‖_{m, k + r}`. No regularity of `a` is needed. -/
theorem symbolSeminorm_iteratedFDeriv (m : ℝ) (k r : ℕ) (a : E → F) :
    symbolSeminorm (m - r) k (iteratedFDeriv ℝ r a) = symbolSeminorm m (k + r) a := by
  have hexp : (k : ℝ) - (m - r) = ((k + r : ℕ) : ℝ) - m := by push_cast; ring
  simp only [symbolSeminorm, norm_iteratedFDeriv_iteratedFDeriv, hexp]

/-- The symbol seminorms are subadditive on `C^k` maps. -/
theorem symbolSeminorm_add_le {a₁ a₂ : E → F} (h₁ : ContDiff ℝ k a₁) (h₂ : ContDiff ℝ k a₂) :
    symbolSeminorm m k (a₁ + a₂) ≤ symbolSeminorm m k a₁ + symbolSeminorm m k a₂ := by
  refine symbolSeminorm_le_iff.2 fun ξ ↦ ?_
  rw [iteratedFDeriv_add_apply (h₁.contDiffAt) (h₂.contDiffAt)]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (by positivity))).trans ?_
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ofReal_le_symbolSeminorm m k a₁ ξ) (ofReal_le_symbolSeminorm m k a₂ ξ)

/-- The symbol seminorms of the zero map vanish. -/
@[simp]
theorem symbolSeminorm_zero (m : ℝ) (k : ℕ) : symbolSeminorm m k (0 : E → F) = 0 := by
  simp [symbolSeminorm]

/-- The symbol seminorms are invariant under negation. -/
@[simp]
theorem symbolSeminorm_neg (m : ℝ) (k : ℕ) (a : E → F) :
    symbolSeminorm m k (-a) = symbolSeminorm m k a := by
  simp [symbolSeminorm, iteratedFDeriv_neg]

/-- The symbol seminorms are absolutely homogeneous on `C^k` maps. -/
theorem symbolSeminorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : 𝕜) (ha : ContDiff ℝ k a) :
    symbolSeminorm m k (fun ξ ↦ c • a ξ) = ‖c‖ₑ * symbolSeminorm m k a := by
  simp only [symbolSeminorm, ENNReal.mul_iSup]
  refine iSup_congr fun ξ ↦ ?_
  rw [iteratedFDeriv_const_smul_apply' ha.contDiffAt, norm_smul, mul_left_comm,
    ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- **Order exchange for a localized symbol.** If `a` is supported in the ball of radius
`⟨ζ⟩ / 2` about `ζ`, where `⟨ξ⟩` and `⟨ζ⟩` are comparable, then the seminorm of order `0` of
`⟨ζ⟩ ^ (-m) a` is at most `2 ^ |m|` times the seminorm of order `m` of `a`. -/
theorem symbolSeminorm_smul_le_of_tsupport_subset {ζ : E} (ha : ContDiff ℝ k a)
    (hsupp : tsupport a ⊆ Metric.closedBall ζ (√(1 + ‖ζ‖ ^ 2) / 2)) (m : ℝ) :
    symbolSeminorm 0 k (fun ξ ↦ (1 + ‖ζ‖ ^ 2) ^ (-m / 2) • a ξ) ≤
      ENNReal.ofReal (2 ^ |m|) * symbolSeminorm m k a := by
  refine symbolSeminorm_le_iff.2 fun ξ ↦ ?_
  rw [iteratedFDeriv_const_smul_apply' ha.contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  by_cases hξ : ξ ∈ tsupport a
  · -- On the ball, `⟨ζ⟩ ^ (-m) ≤ 2 ^ |m| ⟨ξ⟩ ^ (-m)`.
    have hball :=
      one_add_norm_sq_le_four_mul_of_norm_sub_le (mem_closedBall_iff_norm.1 (hsupp hξ))
    have hw : (1 + ‖ζ‖ ^ 2) ^ (-m / 2) ≤ 2 ^ |m| * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := by
      simpa [abs_neg] using one_add_norm_sq_rpow_le_of_le_sq_mul one_le_two (-m)
        (by linarith [hball.2]) (by linarith [hball.1])
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - 0) / 2) *
          ((1 + ‖ζ‖ ^ 2) ^ (-m / 2) * ‖iteratedFDeriv ℝ k a ξ‖))
        ≤ ENNReal.ofReal (2 ^ |m| * ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) *
            ‖iteratedFDeriv ℝ k a ξ‖)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - 0) / 2) * ((1 + ‖ζ‖ ^ 2) ^ (-m / 2) *
                ‖iteratedFDeriv ℝ k a ξ‖)
              ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - 0) / 2) * (2 ^ |m| * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) *
                ‖iteratedFDeriv ℝ k a ξ‖) := by gcongr
            _ = 2 ^ |m| * ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - 0) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) *
                ‖iteratedFDeriv ℝ k a ξ‖) := by ring
            _ = _ := by
                rw [← Real.rpow_add (by positivity)]
                ring_nf
      _ ≤ ENNReal.ofReal (2 ^ |m|) * symbolSeminorm m k a := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact ofReal_le_symbolSeminorm m k a ξ
  · rw [Function.notMem_support.1 fun h ↦ hξ (support_iteratedFDeriv_subset k h), norm_zero]
    simp

/-- The seminorms of a constant: `‖c‖_{0,0} = ‖c‖`, and every seminorm of positive degree
vanishes. -/
theorem symbolSeminorm_const (c : F) (k : ℕ) :
    symbolSeminorm 0 k (fun _ : E ↦ c) = if k = 0 then ‖c‖ₑ else 0 := by
  unfold symbolSeminorm
  split_ifs with hk
  · subst hk
    simp
  · simp [iteratedFDeriv_const_of_ne hk]

/-- **The Leibniz bound.** For a continuous bilinear map `B` and `C^k` maps `a`, `b`, the
seminorm of order `m + n` and degree `k` of `ξ ↦ B (a ξ) (b ξ)` is at most
`‖B‖ ∑_{i ≤ k} (k choose i) ‖a‖_{m,i} ‖b‖_{n,k-i}`. -/
theorem symbolSeminorm_bilinear_le (B : F →L[ℝ] G →L[ℝ] H) (ha : ContDiff ℝ k a)
    (hb : ContDiff ℝ k b) :
    symbolSeminorm (m + n) k (fun ξ ↦ B (a ξ) (b ξ)) ≤
      ‖B‖ₑ * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ≥0∞) * symbolSeminorm m i a * symbolSeminorm n (k - i) b := by
  refine symbolSeminorm_le_iff.2 fun ξ ↦ ?_
  set w : ℝ → ℝ := fun s ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) with hw
  -- The weight of degree `k` splits as the product of the weights of the two Leibniz factors.
  have hsplit : ∀ i ∈ range (k + 1),
      w (k - (m + n)) = w (i - m) * w (((k - i : ℕ) : ℝ) - n) := fun i hi ↦ by
    rw [hw, ← one_add_norm_sq_rpow_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    ring_nf
  calc ENNReal.ofReal (w (k - (m + n)) * ‖iteratedFDeriv ℝ k (fun ξ ↦ B (a ξ) (b ξ)) ξ‖)
      ≤ ENNReal.ofReal (w (k - (m + n)) * (‖B‖ * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a ξ‖ * ‖iteratedFDeriv ℝ (k - i) b ξ‖)) := by
        gcongr
        exact B.norm_iteratedFDeriv_le_of_bilinear ha hb ξ le_rfl
    _ = ENNReal.ofReal ‖B‖ * ∑ i ∈ range (k + 1), (k.choose i : ℝ≥0∞) *
          ENNReal.ofReal (w (i - m) * ‖iteratedFDeriv ℝ i a ξ‖) *
          ENNReal.ofReal (w (((k - i : ℕ) : ℝ) - n) * ‖iteratedFDeriv ℝ (k - i) b ξ‖) := by
        rw [mul_left_comm, ENNReal.ofReal_mul (norm_nonneg B), Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hsplit i hi]
        congr 1
        ring
    _ ≤ ‖B‖ₑ * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ≥0∞) * symbolSeminorm m i a * symbolSeminorm n (k - i) b := by
        refine mul_le_mul' (ofReal_norm B).le ?_
        gcongr with i
        · exact ofReal_le_symbolSeminorm m i a ξ
        · exact ofReal_le_symbolSeminorm n (k - i) b ξ

/-! ### The class `S^m` -/

/-- A map `a : E → F` is a **global symbol of order `m`**, `a ∈ S^m`, if it is smooth and all of
its symbol seminorms `‖a‖_{m,k} = sup_ξ ⟨ξ⟩ ^ (k - m) ‖D^k a(ξ)‖` are finite. -/
def IsGlobalSymbol (m : ℝ) (a : E → F) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ k : ℕ, symbolSeminorm m k a ≠ ⊤

theorem isGlobalSymbol_def :
    IsGlobalSymbol m a ↔ ContDiff ℝ ∞ a ∧ ∀ k : ℕ, symbolSeminorm m k a ≠ ⊤ :=
  Iff.rfl

/-- A map is a global symbol of order `m` exactly when it is smooth and satisfies the estimates
`‖D^k a(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` for every `k`. -/
theorem isGlobalSymbol_iff :
    IsGlobalSymbol m a ↔ ContDiff ℝ ∞ a ∧
      ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
  simp only [isGlobalSymbol_def, symbolSeminorm_ne_top_iff]

namespace IsGlobalSymbol

theorem contDiff (ha : IsGlobalSymbol m a) : ContDiff ℝ ∞ a :=
  ha.1

theorem symbolSeminorm_ne_top (ha : IsGlobalSymbol m a) (k : ℕ) : symbolSeminorm m k a ≠ ⊤ :=
  ha.2 k

theorem norm_iteratedFDeriv_le (ha : IsGlobalSymbol m a) (k : ℕ) (ξ : E) :
    ‖iteratedFDeriv ℝ k a ξ‖ ≤ (symbolSeminorm m k a).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) :=
  norm_iteratedFDeriv_le_toReal_symbolSeminorm (ha.2 k) ξ

/-- **Inclusion**: `S^m ⊆ S^n` for `m ≤ n`. -/
theorem mono (ha : IsGlobalSymbol m a) (h : m ≤ n) : IsGlobalSymbol n a :=
  ⟨ha.1, fun k ↦ ne_top_of_le_ne_top (ha.2 k) (symbolSeminorm_antitone k a h)⟩

/-- The derivative of a symbol of order `m` is a symbol of order `m - 1`. -/
theorem fderiv (ha : IsGlobalSymbol m a) : IsGlobalSymbol (m - 1) (fderiv ℝ a) :=
  ⟨ha.1.fderiv_right (by simp), fun k ↦ by rw [symbolSeminorm_fderiv]; exact ha.2 _⟩

/-- The `r`-th derivative of a symbol of order `m` is a symbol of order `m - r`. -/
theorem iteratedFDeriv (ha : IsGlobalSymbol m a) (r : ℕ) :
    IsGlobalSymbol (m - r) (iteratedFDeriv ℝ r a) :=
  ⟨ha.1.iteratedFDeriv_right (by simp), fun k ↦ by
    rw [symbolSeminorm_iteratedFDeriv]; exact ha.2 _⟩

/-- **Products add orders**: for a continuous bilinear map `B`, if `a ∈ S^m` and `b ∈ S^n`, then
`ξ ↦ B (a ξ) (b ξ)` lies in `S^(m + n)`. -/
theorem bilinear (ha : IsGlobalSymbol m a) (hb : IsGlobalSymbol n b) (B : F →L[ℝ] G →L[ℝ] H) :
    IsGlobalSymbol (m + n) fun ξ ↦ B (a ξ) (b ξ) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp (ha.1.prodMk hb.1), fun k ↦ ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_sum_choose_mul_mul_ne_top eNorm_ne_top ha.2 hb.2 k)
    (symbolSeminorm_bilinear_le B (ha.1.of_le (by simp)) (hb.1.of_le (by simp)))

/-- The zero map is a symbol of every order. -/
theorem zero : IsGlobalSymbol m (0 : E → F) :=
  ⟨contDiff_zero_fun, fun k ↦ (symbolSeminorm_zero m k).trans_ne ENNReal.zero_ne_top⟩

theorem add {a₁ a₂ : E → F} (h₁ : IsGlobalSymbol m a₁) (h₂ : IsGlobalSymbol m a₂) :
    IsGlobalSymbol m (a₁ + a₂) :=
  ⟨h₁.1.add h₂.1, fun k ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₁.2 k, h₂.2 k⟩)
    (symbolSeminorm_add_le (h₁.1.of_le (by simp)) (h₂.1.of_le (by simp)))⟩

theorem neg (ha : IsGlobalSymbol m a) : IsGlobalSymbol m (-a) :=
  ⟨ha.1.neg, fun k ↦ by rw [symbolSeminorm_neg]; exact ha.2 k⟩

theorem sub {a₁ a₂ : E → F} (h₁ : IsGlobalSymbol m a₁) (h₂ : IsGlobalSymbol m a₂) :
    IsGlobalSymbol m (a₁ - a₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

end IsGlobalSymbol

/-- Constants are symbols of order `0`. -/
theorem isGlobalSymbol_const (c : F) : IsGlobalSymbol 0 fun _ : E ↦ c :=
  ⟨contDiff_const, fun k ↦ by rw [symbolSeminorm_const]; split_ifs <;> simp⟩

/-- In positive dimension, a nonzero constant is not a symbol of negative order: it does not decay
at infinity. -/
theorem not_isGlobalSymbol_const [Nontrivial E] {c : F} (hc : c ≠ 0) (hm : m < 0) :
    ¬IsGlobalSymbol m fun _ : E ↦ c := by
  intro h
  obtain ⟨C, hC⟩ := (isGlobalSymbol_iff.1 h).2 0
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at hC
  -- Along a ray, `⟨ξ⟩ ^ m → 0`, so the constant bound `‖c‖ ≤ C ⟨ξ⟩ ^ m` fails far out.
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hray : Filter.Tendsto (fun t : ℝ ↦ 1 + ‖t • v‖ ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_add_const_left _ 1 ((Filter.tendsto_pow_atTop two_ne_zero).comp ?_)
    simp_rw [norm_smul]
    exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hv)
  have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (m / 2)) Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop (y := -(m / 2)) (by linarith)
  have htend : Filter.Tendsto (fun t : ℝ ↦ C * (1 + ‖t • v‖ ^ 2) ^ (m / 2)) Filter.atTop
      (nhds 0) := by
    simpa using (hpow.comp hray).const_mul C
  obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds (norm_pos_iff.2 hc))).exists
  exact (hC (t • v)).not_gt ht

/-- A continuous linear map is a symbol of order `1`. -/
theorem _root_.ContinuousLinearMap.isGlobalSymbol (L : E →L[ℝ] F) : IsGlobalSymbol 1 L :=
  isGlobalSymbol_iff.2 ⟨L.contDiff, fun k ↦ ⟨‖L‖, L.norm_iteratedFDeriv_le_one_add_norm_sq_rpow k⟩⟩

/-- The bracket power `⟨ξ⟩ ^ s = (1 + ‖ξ‖ ^ 2) ^ (s / 2)` on an inner product space is a symbol of
order `s`. -/
theorem isGlobalSymbol_one_add_norm_sq_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) :
    IsGlobalSymbol s fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  refine isGlobalSymbol_iff.2 ⟨contDiff_one_add_norm_sq_rpow _, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) k
  exact ⟨C, fun ξ ↦ (hC ξ).trans_eq (by ring_nf)⟩

namespace IsGlobalSymbol

/-- Scalar multiples of a symbol by a smooth scalar symbol add orders. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {c : E → 𝕜} (hc : IsGlobalSymbol m c) (ha : IsGlobalSymbol n a) :
    IsGlobalSymbol (m + n) fun ξ ↦ c ξ • a ξ :=
  hc.bilinear ha (ContinuousLinearMap.lsmul ℝ 𝕜)

/-- A constant multiple of a symbol of order `m` is a symbol of order `m`. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (ha : IsGlobalSymbol m a) (c : 𝕜) :
    IsGlobalSymbol m fun ξ ↦ c • a ξ :=
  ⟨ha.1.const_smul c, fun k ↦ by
    rw [symbolSeminorm_const_smul c (ha.1.of_le (by simp))]
    exact ENNReal.mul_ne_top eNorm_ne_top (ha.2 k)⟩

/-- Pointwise products of symbols add orders. -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b : E → A}
    (ha : IsGlobalSymbol m a) (hb : IsGlobalSymbol n b) :
    IsGlobalSymbol (m + n) fun ξ ↦ a ξ * b ξ :=
  ha.bilinear hb (ContinuousLinearMap.mul ℝ A)

/-- A finite sum of symbols of order `m` is a symbol of order `m`. -/
theorem sum {ι : Type*} (s : Finset ι) {a : ι → E → F} (ha : ∀ i ∈ s, IsGlobalSymbol m (a i)) :
    IsGlobalSymbol m fun ξ ↦ ∑ i ∈ s, a i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (mem_insert_self i s)).add (ih fun j hj ↦ ha j (mem_insert_of_mem hj))

end IsGlobalSymbol

/-- A continuous homogeneous polynomial of degree `k`, `ξ ↦ μ (ξ, …, ξ)` for a continuous
`k`-multilinear map `μ`, is a symbol of order `k`: its `r`-th derivative is bounded by
`k! / (k - r)! ‖μ‖ ‖ξ‖ ^ (k - r)` and vanishes for `r > k`. -/
theorem _root_.ContinuousMultilinearMap.isGlobalSymbol_apply_const {k : ℕ}
    (μ : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    IsGlobalSymbol k fun ξ ↦ μ fun _ ↦ ξ := by
  set D : E →L[ℝ] Fin k → E := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  have hDξ (ξ : E) : ‖D ξ‖ ≤ ‖ξ‖ := by
    have h : D ξ = fun _ ↦ ξ := by ext; simp [D]
    rw [h]
    exact pi_norm_const_le ξ
  have hD : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one fun ξ ↦ by simpa using hDξ ξ
  have hf : (fun ξ ↦ μ fun _ ↦ ξ) = μ ∘ D := funext fun ξ ↦ by simp [D]
  refine isGlobalSymbol_iff.2 ⟨μ.contDiff.comp D.contDiff,
    fun r ↦ ⟨k.descFactorial r * ‖μ‖, fun ξ ↦ ?_⟩⟩
  rw [hf, D.iteratedFDeriv_comp_right (μ.contDiff (n := ⊤)) ξ le_top]
  have h₁ := (iteratedFDeriv ℝ r μ (D ξ)).norm_compContinuousLinearMap_le fun _ ↦ D
  have h₂ := μ.norm_iteratedFDeriv_le r (D ξ)
  have hprod : ∏ _ : Fin r, ‖D‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hD
  rw [Fintype.card_fin] at h₂
  refine h₁.trans ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans (h₂.trans ?_))
  rcases le_or_gt r k with hr | hr
  · -- `‖ξ‖ ^ (k - r) ≤ ⟨ξ⟩ ^ (k - r)`.
    gcongr
    calc ‖D ξ‖ ^ (k - r) ≤ ‖ξ‖ ^ (k - r) := by gcongr; exact hDξ ξ
      _ = |‖ξ‖| ^ ((k - r : ℕ) : ℝ) := by rw [abs_norm, Real.rpow_natCast]
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((k - r : ℕ) / 2 : ℝ) :=
        Real.abs_rpow_le_one_add_sq_rpow _ (Nat.cast_nonneg _)
      _ = (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - r) / 2) := by rw [Nat.cast_sub hr]
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 hr]

/-! ### Rescaling -/

/-- **Rescaling does not increase the seminorms of nonnegative order.** For `0 ≤ m` and
`|h| ≤ 1`, `‖a (h • ·)‖_{m,k} ≤ ‖a‖_{m,k}`, because `|h| ⟨ξ⟩ ≤ ⟨h ξ⟩` and `⟨h ξ⟩ ≤ ⟨ξ⟩`. No
regularity of `a` is needed. -/
theorem symbolSeminorm_comp_smul_le (hm : 0 ≤ m) {h : ℝ} (hh : |h| ≤ 1) (k : ℕ) (a : E → F) :
    symbolSeminorm m k (fun ξ ↦ a (h • ξ)) ≤ symbolSeminorm m k a := by
  refine symbolSeminorm_le_iff.2 fun ξ ↦ (ENNReal.ofReal_le_ofReal ?_).trans
    (ofReal_le_symbolSeminorm m k a (h • ξ))
  rw [norm_iteratedFDeriv_comp_const_smul, Real.norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [abs_nonneg h, sq_abs h]
  have hnorm : ‖h • ξ‖ ^ 2 = h ^ 2 * ‖ξ‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [sub_eq_add_neg, one_add_norm_sq_rpow_add, one_add_norm_sq_rpow_add, mul_right_comm]
  gcongr ?_ * ?_
  · -- `⟨ξ⟩ ^ k |h| ^ k = (h ^ 2 (1 + ‖ξ‖ ^ 2)) ^ (k / 2) ≤ (1 + ‖h ξ‖ ^ 2) ^ (k / 2)`.
    rw [← Real.rpow_natCast |h| k, ← Real.sq_rpow_div_two (abs_nonneg h), sq_abs,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    nlinarith [sq_nonneg ‖ξ‖]
  · -- `⟨ξ⟩ ^ (-m) ≤ ⟨h ξ⟩ ^ (-m)`, since `⟨h ξ⟩ ≤ ⟨ξ⟩` and `-m ≤ 0`.
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    nlinarith [sq_nonneg ‖ξ‖]

/-- Rescaling by `h` with `|h| ≤ 1` maps `S^m` into `S^m` for `0 ≤ m`. -/
theorem IsGlobalSymbol.comp_smul {h : ℝ} (ha : IsGlobalSymbol m a) (hm : 0 ≤ m) (hh : |h| ≤ 1) :
    IsGlobalSymbol m fun ξ ↦ a (h • ξ) :=
  ⟨ha.1.comp (contDiff_const_smul h), fun k ↦
    ne_top_of_le_ne_top (ha.2 k) (symbolSeminorm_comp_smul_le hm hh k a)⟩

/-- The symbol seminorm of order `-n` and degree `k` dominates the Schwartz weight:
`‖ξ‖ ^ n ‖D^k a(ξ)‖ ≤ ‖a‖_{-n,k}`. -/
theorem ofReal_norm_pow_mul_le_symbolSeminorm (n k : ℕ) (a : E → F) (ξ : E) :
    ENNReal.ofReal (‖ξ‖ ^ n * ‖iteratedFDeriv ℝ k a ξ‖) ≤ symbolSeminorm (-n) k a := by
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))).trans
    (ofReal_le_symbolSeminorm (-n) k a ξ)
  -- `‖ξ‖ ^ n ≤ (1 + ‖ξ‖ ^ 2) ^ (n / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ ((k + n) / 2)`.
  calc ‖ξ‖ ^ n ≤ (1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2) := by
        simpa [abs_norm, Real.rpow_natCast] using
          Real.abs_rpow_le_one_add_sq_rpow ‖ξ‖ (Nat.cast_nonneg n)
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((k - -(n : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
          (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

end TauCeti

/-! ### Schwartz functions -/

namespace SchwartzMap

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The symbol seminorm `‖f‖_{m,k}` of a Schwartz function is bounded by `2 ^ N` times the
Schwartz seminorms of degree at most `(N, k)`, for any `N ≥ k - m`. -/
theorem symbolSeminorm_le_seminorm (f : 𝓢(E, F)) (m : ℝ) (k N : ℕ) (hN : k - m ≤ N) :
    symbolSeminorm m k f ≤
      ENNReal.ofReal
        (2 ^ N * (Finset.Iic (N, k)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) f) := by
  refine symbolSeminorm_le_ofReal fun ξ ↦ ?_
  refine (mul_le_mul_of_nonneg_right (one_add_norm_sq_rpow_le_one_add_norm_pow_of_le ξ hN)
    (norm_nonneg _)).trans ?_
  exact one_add_le_sup_seminorm_apply (m := (N, k)) le_rfl le_rfl f ξ

/-- A Schwartz function is a symbol of every order. -/
theorem isGlobalSymbol (f : 𝓢(E, F)) (m : ℝ) : IsGlobalSymbol m f :=
  ⟨f.smooth ⊤, fun k ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (f.symbolSeminorm_le_seminorm m k ⌈k - m⌉₊ (Nat.le_ceil _))⟩

/-- The Schwartz seminorm `sup_ξ ‖ξ‖ ^ n ‖D^k f(ξ)‖` is bounded by the symbol seminorm of order
`-n` and degree `k`. Together with `SchwartzMap.symbolSeminorm_le_seminorm`, the Schwartz
topology is the topology of the symbol seminorms of all orders. -/
theorem seminorm_le_toReal_symbolSeminorm (f : 𝓢(E, F)) (n k : ℕ) :
    SchwartzMap.seminorm ℝ n k f ≤ (symbolSeminorm (-n) k f).toReal := by
  refine seminorm_le_bound ℝ n k f ENNReal.toReal_nonneg fun ξ ↦ ?_
  exact (ENNReal.ofReal_le_iff_le_toReal ((f.isGlobalSymbol (-n)).2 k)).1
    (ofReal_norm_pow_mul_le_symbolSeminorm n k f ξ)

end SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **`⋂_m S^m` is the Schwartz space**: a map is a symbol of every order exactly when it is a
Schwartz function. -/
theorem forall_isGlobalSymbol_iff {a : E → F} :
    (∀ m, IsGlobalSymbol m a) ↔ ∃ f : 𝓢(E, F), ⇑f = a := by
  refine ⟨fun h ↦ ⟨⟨a, (h 0).1, fun n k ↦ ?_⟩, rfl⟩, fun ⟨f, hf⟩ m ↦ hf ▸ f.isGlobalSymbol m⟩
  -- The bound of order `-n` and degree `k` dominates `‖ξ‖ ^ n ‖D^k a(ξ)‖`.
  exact ⟨(symbolSeminorm (-n) k a).toReal, fun ξ ↦ (ENNReal.ofReal_le_iff_le_toReal
    ((h (-n)).2 k)).1 (ofReal_norm_pow_mul_le_symbolSeminorm n k a ξ)⟩

end TauCeti
