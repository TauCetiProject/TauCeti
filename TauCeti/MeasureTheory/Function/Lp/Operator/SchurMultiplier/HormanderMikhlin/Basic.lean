/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.Calculus.ContDiff.OffDiagonal
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.WeightedENorm
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.EssSup.Prod
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.Measure.Prod.Map

/-!
# The Hörmander–Mikhlin–Schur norm of a symbol

Let `E` be a real inner product space of finite dimension `n`, with its Lebesgue measure, and put
`σ = ⌊n / 2⌋ + 1`, the least integer greater than `n / 2`. The **Hörmander–Mikhlin–Schur norm** of
a symbol `M` on `E × E` is

`|||M||| = ∑_{k ≤ σ} ess sup |x - y| ^ k (‖D_x^k M (x, y)‖ + ‖D_y^k M (x, y)‖) ∈ [0, ∞]`

(`TauCeti.hmsNorm`), where `D_x^k` and `D_y^k` are the `k`-th Fréchet derivatives in the first and
in the second variable, with their operator norms. Symbols are meant to be of class `C^σ` off the
diagonal, where they may be singular; the diagonal is null when `n ≥ 1`, so that the values there
do not matter (`TauCeti.hmsNorm_congr`). Finiteness of this norm is the hypothesis of the
Hörmander–Mikhlin–Schur theorem, which bounds the Schur multiplier with symbol `M` on the Schatten
classes `S_p`, `1 < p < ∞`.

The same sums with only one of the two derivatives are the **row part**
`TauCeti.hmsRowNorm` (derivatives in `x`) and the **column part** `TauCeti.hmsColNorm`
(derivatives in `y`).

## Main results

* `max |||M|||_r |||M|||_c ≤ |||M||| ≤ |||M|||_r + |||M|||_c` (`TauCeti.hmsRowNorm_le_hmsNorm`,
  `TauCeti.hmsColNorm_le_hmsNorm`, `TauCeti.hmsNorm_le_hmsRowNorm_add_hmsColNorm`).
* `ess sup |M|` is at most `|||M|||_r`, `|||M|||_c` and `|||M||| / 2`
  (`TauCeti.essSup_eNorm_le_hmsNorm_div_two`). So a symbol of finite norm that is almost
  everywhere strongly measurable, for instance continuous off the diagonal, is a class in `L^∞`
  (`TauCeti.memLp_top_of_hmsNorm_ne_top`), and its Schur multiplier on Hilbert–Schmidt
  operators has norm at most `|||M||| / 2`
  (`TauCeti.eNorm_schurMultiplierOperator_toLp_le_hmsNorm_div_two`).
* The norm is absolutely homogeneous (`TauCeti.hmsNorm_const_smul`) and subadditive on symbols
  of class `C^σ` off the diagonal (`TauCeti.hmsNorm_add_le`), and so are its row and column parts
  (`TauCeti.hmsRowNorm_add_le`, `TauCeti.hmsColNorm_add_le`).
* The norm is unchanged by transposing the symbol (`TauCeti.hmsNorm_swap`), by conjugating it
  (`TauCeti.hmsNorm_conj`), by a common similarity `(x, y) ↦ (t x + a, t y + a)`
  (`TauCeti.hmsNorm_comp_smul_add`) and by a common linear isometry
  (`TauCeti.hmsNorm_comp_linearIsometryEquiv`). Transposition exchanges the row and the column
  parts (`TauCeti.hmsRowNorm_swap`, `TauCeti.hmsColNorm_swap`).
* For a Toeplitz symbol `M (x, y) = m (x - y)` the norm is twice the Mihlin norm of order `σ`:
  `|||M||| = 2 ∑_{k ≤ σ} sup_{ξ ≠ 0} |ξ| ^ k ‖D^k m ξ‖` (`TauCeti.hmsNorm_toeplitz`). On the real
  line this is `2 (sup |m| + sup |ξ m' ξ|)` (`TauCeti.hmsNorm_toeplitz_real`).
* A symbol `M (x, y) = f x` of one variable has infinite norm once `f` is `C^1` near a point
  where `D f ≠ 0` (`TauCeti.hmsNorm_comp_fst_eq_top`).

## References

* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) **198** (2023), 1229–1260, Theorem A.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter
open scoped ENNReal ComplexConjugate Topology

namespace TauCeti

variable {α E F G 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [RCLike 𝕜]

/-! ### The integrands -/

/-- The integrand of the row part of order `k`: `|x - y| ^ k ‖D_x^k M (x, y)‖`. -/
private def rowTerm (k : ℕ) (M : E × E → F) (q : E × E) : ℝ≥0∞ :=
  ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ

/-- The integrand of the column part of order `k`: `|x - y| ^ k ‖D_y^k M (x, y)‖`. -/
private def colTerm (k : ℕ) (M : E × E → F) (q : E × E) : ℝ≥0∞ :=
  ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ

private theorem rowTerm_zero (M : E × E → F) (q : E × E) : rowTerm 0 M q = ‖M q‖ₑ := by
  simp [rowTerm, eNorm_eq_nnNorm, ← NNReal.coe_inj]

private theorem colTerm_zero (M : E × E → F) (q : E × E) : colTerm 0 M q = ‖M q‖ₑ := by
  simp [colTerm, eNorm_eq_nnNorm, ← NNReal.coe_inj]

private theorem rowTerm_zero_symbol (k : ℕ) : rowTerm k (0 : E × E → F) = 0 := by
  ext q
  simp [rowTerm, ← ofReal_norm]

private theorem colTerm_zero_symbol (k : ℕ) : colTerm k (0 : E × E → F) = 0 := by
  ext q
  simp [colTerm, ← ofReal_norm]

private theorem rowTerm_toeplitz (k : ℕ) (m : E → F) (q : E × E) :
    rowTerm k (fun q ↦ m (q.1 - q.2)) q =
      ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k m (q.1 - q.2)‖ₑ := by
  simp only [rowTerm, iteratedFDeriv_comp_sub]

private theorem colTerm_toeplitz (k : ℕ) (m : E → F) (q : E × E) :
    colTerm k (fun q ↦ m (q.1 - q.2)) q =
      ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k m (q.1 - q.2)‖ₑ := by
  simp only [colTerm, iteratedFDeriv_comp_const_sub, eNorm_smul, eNorm_pow, eNorm_neg, eNorm_one,
    one_pow, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Definitions -/

/-- The **row part** `∑_{k ≤ σ} ess sup |x - y| ^ k ‖D_x^k M (x, y)‖` of the
Hörmander–Mikhlin–Schur norm, with `σ = ⌊n / 2⌋ + 1` and `n = dim E`. -/
def hmsRowNorm (M : E × E → F) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
    essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ)
      ((volume : Measure E).prod volume)

/-- The **column part** `∑_{k ≤ σ} ess sup |x - y| ^ k ‖D_y^k M (x, y)‖` of the
Hörmander–Mikhlin–Schur norm, with `σ = ⌊n / 2⌋ + 1` and `n = dim E`. -/
def hmsColNorm (M : E × E → F) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
    essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ)
      ((volume : Measure E).prod volume)

/-- The **Hörmander–Mikhlin–Schur norm** of a symbol `M` on `E × E`, with `n = dim E` and
`σ = ⌊n / 2⌋ + 1`:
`|||M||| = ∑_{k ≤ σ} ess sup |x - y| ^ k (‖D_x^k M (x, y)‖ + ‖D_y^k M (x, y)‖) ∈ [0, ∞]`.
The derivatives are Fréchet derivatives in one variable with their operator norms, and the
essential supremum is for Lebesgue measure on `E × E`. -/
def hmsNorm (M : E × E → F) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
    essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k *
      (‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ +
        ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ))
      ((volume : Measure E).prod volume)

theorem hmsRowNorm_def (M : E × E → F) :
    hmsRowNorm M = ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
      essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ)
        ((volume : Measure E).prod volume) :=
  (rfl)

theorem hmsColNorm_def (M : E × E → F) :
    hmsColNorm M = ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
      essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ)
        ((volume : Measure E).prod volume) :=
  (rfl)

theorem hmsNorm_def (M : E × E → F) :
    hmsNorm M = ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
      essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k *
        (‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ +
          ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ))
        ((volume : Measure E).prod volume) :=
  (rfl)

private theorem hmsRowNorm_eq (M : E × E → F) :
    hmsRowNorm M = ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
      essSup (rowTerm k M) ((volume : Measure E).prod volume) :=
  (rfl)

private theorem hmsColNorm_eq (M : E × E → F) :
    hmsColNorm M = ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
      essSup (colTerm k M) ((volume : Measure E).prod volume) :=
  (rfl)

private theorem hmsNorm_eq (M : E × E → F) :
    hmsNorm M = ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
      essSup (rowTerm k M + colTerm k M) ((volume : Measure E).prod volume) := by
  simp only [hmsNorm_def, rowTerm, colTerm, Pi.add_def, mul_add]

/-! ### Comparison of the three norms -/

/-- The term of order `k ≤ σ` of the row part is at most the row part. -/
theorem essSup_iteratedFDeriv_le_hmsRowNorm {k : ℕ} (hk : k ≤ finrank ℝ E / 2 + 1)
    (M : E × E → F) :
    essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ)
      ((volume : Measure E).prod volume) ≤ hmsRowNorm M :=
  Finset.single_le_sum_of_canonicallyOrdered (f := fun k ↦ essSup (rowTerm k M) _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- The term of order `k ≤ σ` of the column part is at most the column part. -/
theorem essSup_iteratedFDeriv_le_hmsColNorm {k : ℕ} (hk : k ≤ finrank ℝ E / 2 + 1)
    (M : E × E → F) :
    essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ)
      ((volume : Measure E).prod volume) ≤ hmsColNorm M :=
  Finset.single_le_sum_of_canonicallyOrdered (f := fun k ↦ essSup (colTerm k M) _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- The term of order `k ≤ σ` of the Hörmander–Mikhlin–Schur norm is at most the norm. -/
theorem essSup_iteratedFDeriv_le_hmsNorm {k : ℕ} (hk : k ≤ finrank ℝ E / 2 + 1)
    (M : E × E → F) :
    essSup (fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ k *
      (‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ +
        ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ))
      ((volume : Measure E).prod volume) ≤ hmsNorm M :=
  Finset.single_le_sum_of_canonicallyOrdered (f := fun k ↦ essSup (fun q : E × E ↦
      ‖q.1 - q.2‖ₑ ^ k * (‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ +
        ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ)) _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- The row part is at most the Hörmander–Mikhlin–Schur norm. -/
theorem hmsRowNorm_le_hmsNorm (M : E × E → F) : hmsRowNorm M ≤ hmsNorm M := by
  rw [hmsRowNorm_eq, hmsNorm_eq]
  exact Finset.sum_le_sum fun k _ ↦ essSup_mono_ae (.of_forall fun q ↦ by simp)

/-- The column part is at most the Hörmander–Mikhlin–Schur norm. -/
theorem hmsColNorm_le_hmsNorm (M : E × E → F) : hmsColNorm M ≤ hmsNorm M := by
  rw [hmsColNorm_eq, hmsNorm_eq]
  exact Finset.sum_le_sum fun k _ ↦ essSup_mono_ae (.of_forall fun q ↦ by simp)

/-- The Hörmander–Mikhlin–Schur norm is at most the sum of its row and column parts. -/
theorem hmsNorm_le_hmsRowNorm_add_hmsColNorm (M : E × E → F) :
    hmsNorm M ≤ hmsRowNorm M + hmsColNorm M := by
  rw [hmsRowNorm_eq, hmsColNorm_eq, hmsNorm_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ ENNReal.essSup_add_le _ _

/-- The Hörmander–Mikhlin–Schur norm is finite exactly when its row and column parts are. -/
theorem hmsNorm_ne_top_iff {M : E × E → F} :
    hmsNorm M ≠ ∞ ↔ hmsRowNorm M ≠ ∞ ∧ hmsColNorm M ≠ ∞ :=
  ⟨fun h ↦ ⟨ne_top_of_le_ne_top h (hmsRowNorm_le_hmsNorm M),
    ne_top_of_le_ne_top h (hmsColNorm_le_hmsNorm M)⟩,
  fun h ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 h) (hmsNorm_le_hmsRowNorm_add_hmsColNorm M)⟩

/-! ### The essential supremum of the symbol -/

/-- The essential supremum of a symbol is at most the row part of its norm. -/
theorem essSup_eNorm_le_hmsRowNorm (M : E × E → F) :
    essSup (fun q ↦ ‖M q‖ₑ) ((volume : Measure E).prod volume) ≤ hmsRowNorm M := by
  rw [← funext (rowTerm_zero M)]
  exact essSup_iteratedFDeriv_le_hmsRowNorm (Nat.zero_le _) M

/-- The essential supremum of a symbol is at most the column part of its norm. -/
theorem essSup_eNorm_le_hmsColNorm (M : E × E → F) :
    essSup (fun q ↦ ‖M q‖ₑ) ((volume : Measure E).prod volume) ≤ hmsColNorm M := by
  rw [← funext (colTerm_zero M)]
  exact essSup_iteratedFDeriv_le_hmsColNorm (Nat.zero_le _) M

/-- **The essential supremum of a symbol is at most half its Hörmander–Mikhlin–Schur norm**: the
term `k = 0` of the norm is `2 ess sup |M|`. -/
theorem essSup_eNorm_le_hmsNorm_div_two (M : E × E → F) :
    essSup (fun q ↦ ‖M q‖ₑ) ((volume : Measure E).prod volume) ≤ hmsNorm M / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ← ENNReal.essSup_const_mul]
  have h : (fun q ↦ 2 * ‖M q‖ₑ) = fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ 0 *
      (‖iteratedFDeriv ℝ 0 (fun x ↦ M (x, q.2)) q.1‖ₑ +
        ‖iteratedFDeriv ℝ 0 (fun y ↦ M (q.1, y)) q.2‖ₑ) := by
    ext q
    rw [mul_add, two_mul]
    exact congrArg₂ (· + ·) (rowTerm_zero M q).symm (colTerm_zero M q).symm
  rw [h]
  exact essSup_iteratedFDeriv_le_hmsNorm (Nat.zero_le _) M

/-! ### The class in `L^∞` and the Schur multiplier -/

/-- **An almost everywhere strongly measurable symbol of finite Hörmander–Mikhlin–Schur norm is
essentially bounded**: it defines a class in `L^∞(E × E)`. When `dim E ≥ 1`, continuity off the
diagonal gives the measurability (`ContinuousOn.aestronglyMeasurable_prod_of_fst_ne_snd`). -/
theorem memLp_top_of_hmsNorm_ne_top {M : E × E → F}
    (hM : AEStronglyMeasurable M ((volume : Measure E).prod volume)) (h : hmsNorm M ≠ ∞) :
    MemLp M ∞ ((volume : Measure E).prod volume) := by
  rw [memLp_exponent_top hM]
  exact (essSup_eNorm_le_hmsNorm_div_two M).trans_lt (ENNReal.div_lt_top h (by simp))

/-- **The Schur multiplier of a symbol of finite Hörmander–Mikhlin–Schur norm** acts on
Hilbert–Schmidt operators with norm at most half the norm of the symbol. -/
theorem eNorm_schurMultiplierOperator_toLp_le_hmsNorm_div_two {M : E × E → 𝕜}
    (hM : MemLp M ∞ ((volume : Measure E).prod volume)) :
    ‖schurMultiplierOperator (hM.toLp M)‖ₑ ≤ hmsNorm M / 2 := by
  rw [← ofReal_norm, norm_schurMultiplierOperator, ofReal_norm, Lp.eNorm_toLp,
    eLpNorm_exponent_top hM.aestronglyMeasurable]
  exact essSup_eNorm_le_hmsNorm_div_two M

/-! ### Dependence on the values off the diagonal -/

/-- Symbols that agree off the diagonal have almost everywhere the same integrands. -/
private theorem ae_rowTerm_eq_and_colTerm_eq [Nontrivial E] {M N : E × E → F}
    (h : ∀ q : E × E, q.1 ≠ q.2 → M q = N q) (k : ℕ) :
    ∀ᵐ q ∂(volume : Measure E).prod volume,
      rowTerm k M q = rowTerm k N q ∧ colTerm k M q = colTerm k N q := by
  filter_upwards [Measure.ae_fst_ne_snd_prod (volume : Measure E) volume] with q hq
  have h₁ : (fun x ↦ M (x, q.2)) =ᶠ[𝓝 q.1] fun x ↦ N (x, q.2) := by
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx using h (x, q.2) hx
  have h₂ : (fun y ↦ M (q.1, y)) =ᶠ[𝓝 q.2] fun y ↦ N (q.1, y) := by
    filter_upwards [isOpen_ne.mem_nhds hq.symm] with y hy using h (q.1, y) (Ne.symm hy)
  simp only [rowTerm, colTerm, (h₁.iteratedFDeriv ℝ k).eq_of_nhds,
    (h₂.iteratedFDeriv ℝ k).eq_of_nhds, and_self]

/-- The row part depends only on the values of the symbol off the diagonal. -/
theorem hmsRowNorm_congr [Nontrivial E] {M N : E × E → F}
    (h : ∀ q : E × E, q.1 ≠ q.2 → M q = N q) : hmsRowNorm M = hmsRowNorm N := by
  rw [hmsRowNorm_eq, hmsRowNorm_eq]
  exact Finset.sum_congr rfl fun k _ ↦
    essSup_congr_ae ((ae_rowTerm_eq_and_colTerm_eq h k).mono fun _ hq ↦ hq.1)

/-- The column part depends only on the values of the symbol off the diagonal. -/
theorem hmsColNorm_congr [Nontrivial E] {M N : E × E → F}
    (h : ∀ q : E × E, q.1 ≠ q.2 → M q = N q) : hmsColNorm M = hmsColNorm N := by
  rw [hmsColNorm_eq, hmsColNorm_eq]
  exact Finset.sum_congr rfl fun k _ ↦
    essSup_congr_ae ((ae_rowTerm_eq_and_colTerm_eq h k).mono fun _ hq ↦ hq.2)

/-- The Hörmander–Mikhlin–Schur norm depends only on the values of the symbol off the
diagonal. -/
theorem hmsNorm_congr [Nontrivial E] {M N : E × E → F} (h : ∀ q : E × E, q.1 ≠ q.2 → M q = N q) :
    hmsNorm M = hmsNorm N := by
  rw [hmsNorm_eq, hmsNorm_eq]
  exact Finset.sum_congr rfl fun k _ ↦ essSup_congr_ae
    ((ae_rowTerm_eq_and_colTerm_eq h k).mono fun _ hq ↦ by rw [Pi.add_apply, hq.1, hq.2]; rfl)

/-! ### Linear structure -/

@[simp]
theorem hmsRowNorm_zero : hmsRowNorm (0 : E × E → F) = 0 := by
  simp [hmsRowNorm_eq, rowTerm_zero_symbol]

@[simp]
theorem hmsColNorm_zero : hmsColNorm (0 : E × E → F) = 0 := by
  simp [hmsColNorm_eq, colTerm_zero_symbol]

@[simp]
theorem hmsNorm_zero : hmsNorm (0 : E × E → F) = 0 := by
  simp [hmsNorm_eq, rowTerm_zero_symbol, colTerm_zero_symbol]

private theorem hms_const_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass ℝ 𝕜' F] (c : 𝕜') (M : E × E → F) :
    hmsRowNorm (c • M) = ‖c‖ₑ * hmsRowNorm M ∧ hmsColNorm (c • M) = ‖c‖ₑ * hmsColNorm M ∧
      hmsNorm (c • M) = ‖c‖ₑ * hmsNorm M := by
  have := SMulCommClass.symm ℝ 𝕜' F
  have hD (k : ℕ) (f : E → F) (x : E) :
      ‖iteratedFDeriv ℝ k (fun y ↦ c • f y) x‖ₑ = ‖c‖ₑ * ‖iteratedFDeriv ℝ k f x‖ₑ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [← ofReal_norm]
    have h := (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : F ≃L[ℝ] F)
      |>.iteratedFDeriv_comp_left (f := f) (x := x) (i := k)
    have h' : iteratedFDeriv ℝ k (fun y ↦ c • f y) x = c • iteratedFDeriv ℝ k f x := by
      ext v
      simpa [Function.comp_def] using congrArg (fun L ↦ L v) h
    rw [h', eNorm_smul]
  have hr (k : ℕ) : rowTerm k (c • M) = fun q ↦ ‖c‖ₑ * rowTerm k M q := by
    ext q
    simp only [rowTerm, Pi.smul_apply, hD]
    ring
  have hl (k : ℕ) : colTerm k (c • M) = fun q ↦ ‖c‖ₑ * colTerm k M q := by
    ext q
    simp only [colTerm, Pi.smul_apply, hD]
    ring
  simp only [hmsRowNorm_eq, hmsColNorm_eq, hmsNorm_eq, Finset.mul_sum, ← ENNReal.essSup_const_mul,
    Pi.add_def, hr, hl, mul_add, and_self]

/-- The row part is absolutely homogeneous. -/
theorem hmsRowNorm_const_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass ℝ 𝕜' F] (c : 𝕜') (M : E × E → F) :
    hmsRowNorm (c • M) = ‖c‖ₑ * hmsRowNorm M :=
  (hms_const_smul c M).1

/-- The column part is absolutely homogeneous. -/
theorem hmsColNorm_const_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass ℝ 𝕜' F] (c : 𝕜') (M : E × E → F) :
    hmsColNorm (c • M) = ‖c‖ₑ * hmsColNorm M :=
  (hms_const_smul c M).2.1

/-- The Hörmander–Mikhlin–Schur norm is absolutely homogeneous. -/
theorem hmsNorm_const_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass ℝ 𝕜' F] (c : 𝕜') (M : E × E → F) :
    hmsNorm (c • M) = ‖c‖ₑ * hmsNorm M :=
  (hms_const_smul c M).2.2

private theorem hms_add_le {M N : E × E → F}
    (hM : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) M {q | q.1 ≠ q.2})
    (hN : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) N {q | q.1 ≠ q.2}) :
    hmsRowNorm (M + N) ≤ hmsRowNorm M + hmsRowNorm N ∧
      hmsColNorm (M + N) ≤ hmsColNorm M + hmsColNorm N ∧
        hmsNorm (M + N) ≤ hmsNorm M + hmsNorm N := by
  have h (k : ℕ) (hk : k ∈ Finset.range (finrank ℝ E / 2 + 2)) :
      ∀ᵐ q ∂(volume : Measure E).prod volume,
        rowTerm k (M + N) q ≤ rowTerm k M q + rowTerm k N q ∧
          colTerm k (M + N) q ≤ colTerm k M q + colTerm k N q := by
    have hk' : (k : WithTop ℕ∞) ≤ (finrank ℝ E / 2 + 1 : ℕ) := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    filter_upwards [hM.ae_contDiffAt_slices, hN.ae_contDiffAt_slices] with q hMq hNq
    have h₁ := fun_iteratedFDeriv_add_apply (hMq.1.of_le hk') (hNq.1.of_le hk')
    have h₂ := fun_iteratedFDeriv_add_apply (hMq.2.of_le hk') (hNq.2.of_le hk')
    simp only [Pi.add_apply, rowTerm, colTerm, h₁, h₂, ← mul_add]
    have hadd (A B : E [×k]→L[ℝ] F) : ‖A + B‖ₑ ≤ ‖A‖ₑ + ‖B‖ₑ := eNorm_add_le A B
    exact ⟨mul_le_mul_right (hadd _ _) _, mul_le_mul_right (hadd _ _) _⟩
  simp only [hmsRowNorm_eq, hmsColNorm_eq, hmsNorm_eq, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩ <;> refine Finset.sum_le_sum fun k hk ↦
    (essSup_mono_ae ?_).trans (ENNReal.essSup_add_le _ _)
  · exact (h k hk).mono fun q hq ↦ hq.1
  · exact (h k hk).mono fun q hq ↦ hq.2
  · filter_upwards [h k hk] with q hq
    simp only [Pi.add_apply]
    rw [add_add_add_comm]
    exact add_le_add hq.1 hq.2

/-- The row part is subadditive on symbols of class `C^σ` off the diagonal,
`σ = ⌊n / 2⌋ + 1`. -/
theorem hmsRowNorm_add_le {M N : E × E → F}
    (hM : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) M {q | q.1 ≠ q.2})
    (hN : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) N {q | q.1 ≠ q.2}) :
    hmsRowNorm (M + N) ≤ hmsRowNorm M + hmsRowNorm N :=
  (hms_add_le hM hN).1

/-- The column part is subadditive on symbols of class `C^σ` off the diagonal,
`σ = ⌊n / 2⌋ + 1`. -/
theorem hmsColNorm_add_le {M N : E × E → F}
    (hM : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) M {q | q.1 ≠ q.2})
    (hN : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) N {q | q.1 ≠ q.2}) :
    hmsColNorm (M + N) ≤ hmsColNorm M + hmsColNorm N :=
  (hms_add_le hM hN).2.1

/-- **Subadditivity** on symbols of class `C^σ` off the diagonal, `σ = ⌊n / 2⌋ + 1`. -/
theorem hmsNorm_add_le {M N : E × E → F}
    (hM : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) M {q | q.1 ≠ q.2})
    (hN : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) N {q | q.1 ≠ q.2}) :
    hmsNorm (M + N) ≤ hmsNorm M + hmsNorm N :=
  (hms_add_le hM hN).2.2

/-! ### Invariances -/

/-- An essential supremum is unchanged by a change of variables that scales the measure by a
nonzero factor. -/
private theorem essSup_comp_eq_of_map_eq_smul {β : Type*} [MeasurableSpace β] {μ : Measure β}
    {e : β → β} (hem : MeasurableEmbedding e) {c : ℝ≥0∞} (hc : c ≠ 0) (he : μ.map e = c • μ)
    (f : β → ℝ≥0∞) : essSup (fun q ↦ f (e q)) μ = essSup f μ := by
  rw [← essSup_ennreal_smul_measure hc f, ← he, hem.essSup_map_measure]
  rfl

/-- A change of variables that scales Lebesgue measure and transforms the integrands of the norm
does not change the norm nor its two parts. -/
private theorem hms_congr {M : E × E → F} {M' : E × E → G} {e : E × E → E × E}
    (hem : MeasurableEmbedding e) {c : ℝ≥0∞} (hc : c ≠ 0)
    (he : ((volume : Measure E).prod volume).map e = c • (volume : Measure E).prod volume)
    (hr : ∀ k q, rowTerm k M' q = rowTerm k M (e q))
    (hl : ∀ k q, colTerm k M' q = colTerm k M (e q)) :
    hmsRowNorm M' = hmsRowNorm M ∧ hmsColNorm M' = hmsColNorm M ∧ hmsNorm M' = hmsNorm M := by
  have key := essSup_comp_eq_of_map_eq_smul hem hc he
  simp only [hmsRowNorm_eq, hmsColNorm_eq, hmsNorm_eq, ← key (rowTerm _ M), ← key (colTerm _ M),
    Pi.add_def, ← hr, ← hl, true_and]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [hr, hl, key fun q ↦ rowTerm k M q + colTerm k M q]

/-- Transposing the symbol exchanges the row and the column part. -/
@[simp]
theorem hmsRowNorm_swap (M : E × E → F) :
    hmsRowNorm (fun q ↦ M (q.2, q.1)) = hmsColNorm M := by
  rw [hmsRowNorm_eq, hmsColNorm_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : rowTerm k (fun q ↦ M (q.2, q.1)) = colTerm k M ∘ Prod.swap := by
    ext q
    simp [rowTerm, colTerm, eNorm_sub_rev q.1]
  rw [h]
  exact essSup_comp_eq_of_map_eq_smul (e := Prod.swap) MeasurableEquiv.prodComm.measurableEmbedding
    one_ne_zero (by simpa using Measure.prod_swap) _

/-- Transposing the symbol exchanges the row and the column part. -/
@[simp]
theorem hmsColNorm_swap (M : E × E → F) :
    hmsColNorm (fun q ↦ M (q.2, q.1)) = hmsRowNorm M :=
  (hmsRowNorm_swap fun q ↦ M (q.2, q.1)).symm

/-- **Transposing the symbol does not change its norm**: `|||Mᵗ||| = |||M|||`. -/
@[simp]
theorem hmsNorm_swap (M : E × E → F) : hmsNorm (fun q ↦ M (q.2, q.1)) = hmsNorm M := by
  rw [hmsNorm_eq, hmsNorm_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : rowTerm k (fun q ↦ M (q.2, q.1)) + colTerm k (fun q ↦ M (q.2, q.1)) =
      (rowTerm k M + colTerm k M) ∘ Prod.swap := by
    ext q
    simp [rowTerm, colTerm, eNorm_sub_rev q.1, add_comm]
  rw [h]
  exact essSup_comp_eq_of_map_eq_smul (e := Prod.swap) MeasurableEquiv.prodComm.measurableEmbedding
    one_ne_zero (by simpa using Measure.prod_swap) _

private theorem hms_linearIsometryEquiv_comp (L : F ≃ₗᵢ[ℝ] G) (M : E × E → F) :
    hmsRowNorm (fun q ↦ L (M q)) = hmsRowNorm M ∧ hmsColNorm (fun q ↦ L (M q)) = hmsColNorm M ∧
      hmsNorm (fun q ↦ L (M q)) = hmsNorm M := by
  have hD (k : ℕ) (f : E → F) (x : E) :
      ‖iteratedFDeriv ℝ k (fun y ↦ L (f y)) x‖ₑ = ‖iteratedFDeriv ℝ k f x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ (L.norm_iteratedFDeriv_comp_left f x k)
  exact hms_congr .id one_ne_zero (by simp) (fun k q ↦ by simp [rowTerm, hD])
    fun k q ↦ by simp [colTerm, hD]

/-- Applying a linear isometry to the values of a symbol does not change its row part. -/
@[simp]
theorem hmsRowNorm_linearIsometryEquiv_comp (L : F ≃ₗᵢ[ℝ] G) (M : E × E → F) :
    hmsRowNorm (fun q ↦ L (M q)) = hmsRowNorm M :=
  (hms_linearIsometryEquiv_comp L M).1

/-- Applying a linear isometry to the values of a symbol does not change its column part. -/
@[simp]
theorem hmsColNorm_linearIsometryEquiv_comp (L : F ≃ₗᵢ[ℝ] G) (M : E × E → F) :
    hmsColNorm (fun q ↦ L (M q)) = hmsColNorm M :=
  (hms_linearIsometryEquiv_comp L M).2.1

/-- Applying a linear isometry to the values of a symbol does not change its norm. -/
@[simp]
theorem hmsNorm_linearIsometryEquiv_comp (L : F ≃ₗᵢ[ℝ] G) (M : E × E → F) :
    hmsNorm (fun q ↦ L (M q)) = hmsNorm M :=
  (hms_linearIsometryEquiv_comp L M).2.2

/-- Conjugating the symbol does not change its row part. -/
@[simp]
theorem hmsRowNorm_conj (M : E × E → 𝕜) : hmsRowNorm (fun q ↦ conj (M q)) = hmsRowNorm M := by
  simpa only [RCLike.conjLIE_apply] using hmsRowNorm_linearIsometryEquiv_comp RCLike.conjLIE M

/-- Conjugating the symbol does not change its column part. -/
@[simp]
theorem hmsColNorm_conj (M : E × E → 𝕜) : hmsColNorm (fun q ↦ conj (M q)) = hmsColNorm M := by
  simpa only [RCLike.conjLIE_apply] using hmsColNorm_linearIsometryEquiv_comp RCLike.conjLIE M

/-- **Conjugating the symbol does not change its norm.** With `TauCeti.hmsNorm_swap`, neither does
the conjugate transpose `(x, y) ↦ conj (M (y, x))`. -/
@[simp]
theorem hmsNorm_conj (M : E × E → 𝕜) : hmsNorm (fun q ↦ conj (M q)) = hmsNorm M := by
  simpa only [RCLike.conjLIE_apply] using hmsNorm_linearIsometryEquiv_comp RCLike.conjLIE M

private theorem hms_comp_smul_add {t : ℝ} (ht : t ≠ 0) (a : E) (M : E × E → F) :
    hmsRowNorm (fun q ↦ M (t • q.1 + a, t • q.2 + a)) = hmsRowNorm M ∧
      hmsColNorm (fun q ↦ M (t • q.1 + a, t • q.2 + a)) = hmsColNorm M ∧
        hmsNorm (fun q ↦ M (t • q.1 + a, t • q.2 + a)) = hmsNorm M := by
  have hem : MeasurableEmbedding fun x : E ↦ t • x + a :=
    ((Homeomorph.smulOfNeZero t ht).trans (Homeomorph.addRight a)).measurableEmbedding
  have he : (volume : Measure E).map (fun x ↦ t • x + a) =
      ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| • volume := by
    rw [← Function.comp_def (· + a) (t • ·),
      ← Measure.map_map (measurable_add_const a) (measurable_const_smul t),
      Measure.map_addHaar_smul _ ht, Measure.map_smul, map_add_right_eq_self]
    exact (measurable_add_const a).aemeasurable
  have hc : ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| ≠ 0 := by simp [ht]
  have hD (k : ℕ) (f : E → F) (x : E) : ‖iteratedFDeriv ℝ k (fun y ↦ f (t • y + a)) x‖ₑ =
      ‖t‖ₑ ^ k * ‖iteratedFDeriv ℝ k f (t • x + a)‖ₑ := by
    rw [← iteratedFDeriv_comp_add_right, ← eNorm_pow, ← eNorm_smul,
      ← iteratedFDeriv_comp_const_smul_apply (fun z ↦ f (z + a))]
  have hd (x y : E) : ‖t • x + a - (t • y + a)‖ₑ = ‖t‖ₑ * ‖x - y‖ₑ := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, eNorm_smul]
  refine hms_congr (hem.prodMap hem) (mul_ne_zero hc hc)
    (Measure.map_prodMap_eq_smul hem.measurable.aemeasurable hem.measurable.aemeasurable he he)
    (fun k q ↦ ?_) fun k q ↦ ?_
  · simp only [rowTerm, hD k (fun x ↦ M (x, t • q.2 + a))]
    simp only [Prod.map_fst, Prod.map_snd, hd, mul_pow]
    ring
  · simp only [colTerm, hD k (fun y ↦ M (t • q.1 + a, y))]
    simp only [Prod.map_fst, Prod.map_snd, hd, mul_pow]
    ring

/-- The row part is invariant under a common dilation and translation of the two variables. -/
theorem hmsRowNorm_comp_smul_add {t : ℝ} (ht : t ≠ 0) (a : E) (M : E × E → F) :
    hmsRowNorm (fun q ↦ M (t • q.1 + a, t • q.2 + a)) = hmsRowNorm M :=
  (hms_comp_smul_add ht a M).1

/-- The column part is invariant under a common dilation and translation of the two variables. -/
theorem hmsColNorm_comp_smul_add {t : ℝ} (ht : t ≠ 0) (a : E) (M : E × E → F) :
    hmsColNorm (fun q ↦ M (t • q.1 + a, t • q.2 + a)) = hmsColNorm M :=
  (hms_comp_smul_add ht a M).2.1

/-- **Invariance under similarities**: the symbol `(x, y) ↦ M (t x + a, t y + a)`, `t ≠ 0`, has
the same norm as `M`. -/
theorem hmsNorm_comp_smul_add {t : ℝ} (ht : t ≠ 0) (a : E) (M : E × E → F) :
    hmsNorm (fun q ↦ M (t • q.1 + a, t • q.2 + a)) = hmsNorm M :=
  (hms_comp_smul_add ht a M).2.2

private theorem hms_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (M : E × E → F) :
    hmsRowNorm (fun q ↦ M (U q.1, U q.2)) = hmsRowNorm M ∧
      hmsColNorm (fun q ↦ M (U q.1, U q.2)) = hmsColNorm M ∧
        hmsNorm (fun q ↦ M (U q.1, U q.2)) = hmsNorm M := by
  have hD (k : ℕ) (f : E → F) (x : E) :
      ‖iteratedFDeriv ℝ k (fun y ↦ f (U y)) x‖ₑ = ‖iteratedFDeriv ℝ k f (U x)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ (U.norm_iteratedFDeriv_comp_right f x k)
  have hd (x y : E) : ‖U x - U y‖ₑ = ‖x - y‖ₑ := by rw [← map_sub, LinearIsometryEquiv.eNorm_map]
  have hU : (volume : Measure E).map U = (1 : ℝ≥0∞) • volume := by
    simpa using U.measurePreserving.map_eq
  refine hms_congr (U.toHomeomorph.measurableEmbedding.prodMap U.toHomeomorph.measurableEmbedding)
    (by simp) (Measure.map_prodMap_eq_smul U.toHomeomorph.measurable.aemeasurable
      U.toHomeomorph.measurable.aemeasurable hU hU) (fun k q ↦ ?_) fun k q ↦ ?_
  · simp [rowTerm, hD k (fun x ↦ M (x, U q.2)), hd]
  · simp [colTerm, hD k (fun y ↦ M (U q.1, y)), hd]

/-- The row part is invariant under a common linear isometry of the two variables. -/
theorem hmsRowNorm_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (M : E × E → F) :
    hmsRowNorm (fun q ↦ M (U q.1, U q.2)) = hmsRowNorm M :=
  (hms_comp_linearIsometryEquiv U M).1

/-- The column part is invariant under a common linear isometry of the two variables. -/
theorem hmsColNorm_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (M : E × E → F) :
    hmsColNorm (fun q ↦ M (U q.1, U q.2)) = hmsColNorm M :=
  (hms_comp_linearIsometryEquiv U M).2.1

/-- **Invariance under orthogonal maps**: the symbol `(x, y) ↦ M (U x, U y)` has the same norm as
`M`. -/
theorem hmsNorm_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (M : E × E → F) :
    hmsNorm (fun q ↦ M (U q.1, U q.2)) = hmsNorm M :=
  (hms_comp_linearIsometryEquiv U M).2.2

/-! ### Toeplitz symbols -/

/-- The row part of the norm of a Toeplitz symbol `(x, y) ↦ m (x - y)` is the **Mihlin norm**
`∑_{k ≤ σ} sup_{ξ ≠ 0} |ξ| ^ k ‖D^k m ξ‖` of order `σ = ⌊n / 2⌋ + 1`, for `m` of class `C^σ` off the
origin. -/
theorem hmsRowNorm_toeplitz [Nontrivial E] {m : E → F}
    (hm : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) m {0}ᶜ) :
    hmsRowNorm (fun q : E × E ↦ m (q.1 - q.2)) =
      ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
        ⨆ (ξ : E) (_ : ξ ≠ 0), ‖ξ‖ₑ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ₑ := by
  rw [hmsRowNorm_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : (k : WithTop ℕ∞) ≤ (finrank ℝ E / 2 + 1 : ℕ) := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [funext (rowTerm_toeplitz k m), essSup_comp_fst_sub_snd fun ξ hξ ↦
    ContDiffAt.continuousAt_eNorm_pow_mul_eNorm_iteratedFDeriv
      (hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)) hk']

/-- The column part of the norm of a Toeplitz symbol equals its row part. -/
theorem hmsColNorm_toeplitz_eq_hmsRowNorm (m : E → F) :
    hmsColNorm (fun q : E × E ↦ m (q.1 - q.2)) = hmsRowNorm (fun q : E × E ↦ m (q.1 - q.2)) := by
  simp only [hmsRowNorm_eq, hmsColNorm_eq, funext (rowTerm_toeplitz _ m),
    funext (colTerm_toeplitz _ m)]

/-- The norm of a Toeplitz symbol is twice its row part. -/
theorem hmsNorm_toeplitz_eq_two_mul_hmsRowNorm (m : E → F) :
    hmsNorm (fun q : E × E ↦ m (q.1 - q.2)) =
      2 * hmsRowNorm (fun q : E × E ↦ m (q.1 - q.2)) := by
  rw [hmsRowNorm_eq, hmsNorm_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ENNReal.essSup_const_mul, funext (rowTerm_toeplitz k m), funext (colTerm_toeplitz k m)]
  simp only [Pi.add_def, two_mul]

/-- **The Hörmander–Mikhlin–Schur norm of a Toeplitz symbol** `(x, y) ↦ m (x - y)` is twice the
Mihlin norm of `m` of order `σ = ⌊n / 2⌋ + 1`:
`|||M||| = 2 ∑_{k ≤ σ} sup_{ξ ≠ 0} |ξ| ^ k ‖D^k m ξ‖`, for `m` of class `C^σ` off the origin. -/
theorem hmsNorm_toeplitz [Nontrivial E] {m : E → F}
    (hm : ContDiffOn ℝ (finrank ℝ E / 2 + 1 : ℕ) m {0}ᶜ) :
    hmsNorm (fun q : E × E ↦ m (q.1 - q.2)) =
      2 * ∑ k ∈ Finset.range (finrank ℝ E / 2 + 2),
        ⨆ (ξ : E) (_ : ξ ≠ 0), ‖ξ‖ₑ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ₑ := by
  rw [hmsNorm_toeplitz_eq_two_mul_hmsRowNorm, hmsRowNorm_toeplitz hm]

/-- **The Hörmander–Mikhlin–Schur norm of a Toeplitz symbol on the real line**, where `σ = 1`:
`|||M||| = 2 (sup_{ξ ≠ 0} |m ξ| + sup_{ξ ≠ 0} |ξ| |m' ξ|)`, for `m` of class `C^1` off the
origin. -/
theorem hmsNorm_toeplitz_real {m : ℝ → F} (hm : ContDiffOn ℝ 1 m {0}ᶜ) :
    hmsNorm (fun q : ℝ × ℝ ↦ m (q.1 - q.2)) =
      2 * ((⨆ (ξ : ℝ) (_ : ξ ≠ 0), ‖m ξ‖ₑ) + ⨆ (ξ : ℝ) (_ : ξ ≠ 0), ‖ξ‖ₑ * ‖deriv m ξ‖ₑ) := by
  have h₀ (ξ : ℝ) : ‖iteratedFDeriv ℝ 0 m ξ‖ₑ = ‖m ξ‖ₑ := by
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  have h₁ (ξ : ℝ) : ‖iteratedFDeriv ℝ 1 m ξ‖ₑ = ‖deriv m ξ‖ₑ := by
    rw [← ofReal_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, ofReal_norm]
  rw [hmsNorm_toeplitz (by simpa using hm), finrank_self, show 1 / 2 + 2 = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [h₀, h₁, pow_zero, pow_one, one_mul]

/-! ### Symbols of one variable -/

/-- **A symbol `f x` of one variable has infinite Hörmander–Mikhlin–Schur norm when `f` is `C^1`
near a point where its derivative does not vanish.** If `f` is `C^1` near `x₀` with
`D f x₀ ≠ 0`, then `(x, y) ↦ f x` has infinite norm: the term `|x₀ - y| ‖D f x₀‖` is unbounded in
`y`. -/
theorem hmsNorm_comp_fst_eq_top {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀)
    (h₀ : fderiv ℝ f x₀ ≠ 0) : hmsNorm (fun q : E × E ↦ f q.1) = ∞ := by
  have : Nontrivial E := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact h₀ (Subsingleton.elim _ _)
  set g : E × E → ℝ≥0∞ := fun q ↦ ‖q.1 - q.2‖ₑ * ‖fderiv ℝ f q.1‖ₑ
  have hterm : rowTerm 1 (fun q : E × E ↦ f q.1) = g := by
    ext q
    rw [rowTerm, pow_one, ← ofReal_norm (iteratedFDeriv ℝ 1 _ _), norm_iteratedFDeriv_one,
      ofReal_norm]
  have hle : essSup g ((volume : Measure E).prod volume) ≤ hmsNorm fun q : E × E ↦ f q.1 := by
    rw [← hterm]
    exact (essSup_iteratedFDeriv_le_hmsRowNorm (Nat.le_add_left 1 _) fun q : E × E ↦ f q.1).trans
      (hmsRowNorm_le_hmsNorm _)
  -- the essential supremum dominates the continuous function `g` at every point `(x₀, y)`
  have hpt (y : E) : ‖x₀ - y‖ₑ * ‖fderiv ℝ f x₀‖ₑ ≤ hmsNorm fun q : E × E ↦ f q.1 := by
    refine le_trans ?_ hle
    have hD : ContinuousAt (fun x ↦ ‖fderiv ℝ f x‖ₑ) x₀ :=
      (hf.continuousAt_fderiv one_ne_zero).eNorm
    have hsub : Continuous fun q : E × E ↦ ‖q.1 - q.2‖ₑ := by fun_prop
    have hc : ContinuousAt g (x₀, y) :=
      ENNReal.Tendsto.mul hsub.continuousAt (.inr eNorm_ne_top)
        (hD.tendsto.comp continuous_fst.continuousAt) (.inr eNorm_ne_top)
    exact le_essSup_of_lowerSemicontinuousAt hc.lowerSemicontinuousAt
      (by simp only [Measure.support_eq_univ, mem_univ])
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hD0 : 0 < ‖fderiv ℝ f x₀‖ := norm_pos_iff.2 h₀
  obtain ⟨v, hv⟩ := exists_norm_eq E (div_nonneg r.coe_nonneg hD0.le)
  refine le_trans (le_of_eq ?_) (hpt (x₀ - v))
  rw [sub_sub_cancel, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), hv,
    div_mul_cancel₀ _ hD0.ne']
  exact ENNReal.ofReal_coe_nnreal.symm

end TauCeti
