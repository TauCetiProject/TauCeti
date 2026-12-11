/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Sup

/-!
# Interleaving a filtration with independent information

Let `ℱ` be a filtration indexed by `ℕ` and let `𝓛 0, 𝓛 1, …` be σ-algebras. The filtration
`ℱ.interleave 𝓛` reveals, after each level `ℱ j`, the σ-algebra `𝓛 j`:

`ℱ.interleave 𝓛 (2 j) = ℱ j ⊔ ⨆ i < j, 𝓛 i`,
`ℱ.interleave 𝓛 (2 j + 1) = ℱ j ⊔ ⨆ i ≤ j, 𝓛 i`.

When the `𝓛 i` are independent of each other and of a σ-algebra `ℬ` containing every level of
`ℱ`, the step from `2 j` to `2 j + 1` reveals `𝓛 j` and nothing else. For a `ℬ`-measurable
scalar `a` and a bounded `𝓛 j`-measurable vector `g`, the conditional difference of `a • g` at
this step is, by `ProbabilityTheory.Indep.condExp_smul_sup_sub_eq`,

`E[a • g | ℱ.interleave 𝓛 (2 j + 1)] - E[a • g | ℱ.interleave 𝓛 (2 j)] = E[a | ℱ j] • (g - E g)`.

Thus a scalar test on `ℱ` becomes a vector-valued test on the interleaved filtration whose
conditional differences are the conditional expectations `E[a | ℱ j]` times the centred
fresh vector `g - E g`. This is how the sharp constant of the dual Doob inequality transfers to
conditional difference projections on mixed `Lʳ(ℓ¹)` norms.

## Main declarations

* `MeasureTheory.Filtration.interleave`: the interleaved filtration.
* `MeasureTheory.Filtration.le_interleave`, `MeasureTheory.Filtration.le_interleave_of_lt`,
  `MeasureTheory.Filtration.interleave_le_iff`: what a level contains and what contains it.
* `MeasureTheory.Filtration.condExp_interleave_sub_ae_eq`: the conditional difference at the
  step revealing `𝓛 j`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace MeasureTheory.Filtration

/-! ### The interleaved filtration -/

/-- The filtration that reveals, after each level `ℱ j` of `ℱ`, the σ-algebra `𝓛 j`: its level
`2 j` is `ℱ j ⊔ ⨆ i < j, 𝓛 i` and its level `2 j + 1` is `ℱ j ⊔ ⨆ i ≤ j, 𝓛 i`. -/
def interleave (ℱ : Filtration ℕ m₀) (𝓛 : ℕ → MeasurableSpace Ω) (h𝓛 : ∀ i, 𝓛 i ≤ m₀) :
    Filtration ℕ m₀ where
  seq n := ℱ (n / 2) ⊔ ⨆ i < (n + 1) / 2, 𝓛 i
  mono' n k hnk := sup_le_sup (ℱ.mono (Nat.div_le_div_right hnk))
    (biSup_mono fun _ hi => hi.trans_le (Nat.div_le_div_right (by omega)))
  le' n := sup_le (ℱ.le _) (iSup₂_le fun i _ => h𝓛 i)

variable {ℱ : Filtration ℕ m₀} {𝓛 : ℕ → MeasurableSpace Ω} {h𝓛 : ∀ i, 𝓛 i ≤ m₀}

/-- Level `n` of the interleaved filtration reveals `ℱ (n / 2)` and the `𝓛 i` with
`i < (n + 1) / 2`. Simplification prefers the parity rules `interleave_two_mul` and
`interleave_two_mul_add_one`, so this rule has low priority. -/
@[simp low]
theorem interleave_apply (n : ℕ) :
    ℱ.interleave 𝓛 h𝓛 n = ℱ (n / 2) ⊔ ⨆ i < (n + 1) / 2, 𝓛 i := (rfl)

/-- The even levels of the interleaved filtration: the level `ℱ j` together with the
σ-algebras `𝓛 i` revealed before it. -/
@[simp]
theorem interleave_two_mul (j : ℕ) : ℱ.interleave 𝓛 h𝓛 (2 * j) = ℱ j ⊔ ⨆ i < j, 𝓛 i := by
  have h₁ : 2 * j / 2 = j := by omega
  have h₂ : (2 * j + 1) / 2 = j := by omega
  rw [interleave_apply, h₁, h₂]

/-- The odd levels of the interleaved filtration: the even level `2 j` together with `𝓛 j`. -/
@[simp]
theorem interleave_two_mul_add_one (j : ℕ) :
    ℱ.interleave 𝓛 h𝓛 (2 * j + 1) = ℱ.interleave 𝓛 h𝓛 (2 * j) ⊔ 𝓛 j := by
  have h₁ : (2 * j + 1) / 2 = j := by omega
  have h₂ : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  rw [interleave_two_mul, interleave_apply, h₁, h₂, Nat.iSup_lt_succ, sup_assoc]

/-- Level `n` of the interleaved filtration contains the level `ℱ (n / 2)`. -/
theorem le_interleave (n : ℕ) : ℱ (n / 2) ≤ ℱ.interleave 𝓛 h𝓛 n := by
  rw [interleave_apply]
  exact le_sup_left

/-- Level `n` of the interleaved filtration contains the σ-algebras `𝓛 i` with
`i < (n + 1) / 2`. -/
theorem le_interleave_of_lt {i n : ℕ} (hi : i < (n + 1) / 2) : 𝓛 i ≤ ℱ.interleave 𝓛 h𝓛 n := by
  rw [interleave_apply]
  exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)

/-- Level `n` of the interleaved filtration lies below `m` if and only if `ℱ (n / 2)` and the
`𝓛 i` with `i < (n + 1) / 2` do. -/
theorem interleave_le_iff {n : ℕ} {m : MeasurableSpace Ω} :
    ℱ.interleave 𝓛 h𝓛 n ≤ m ↔ ℱ (n / 2) ≤ m ∧ ∀ i < (n + 1) / 2, 𝓛 i ≤ m := by
  rw [interleave_apply, sup_le_iff, iSup₂_le_iff]

/-- Interleaving a σ-finite filtration keeps it σ-finite: level `n` contains `ℱ (n / 2)`. -/
instance [SigmaFiniteFiltration μ ℱ] : SigmaFiniteFiltration μ (ℱ.interleave 𝓛 h𝓛) :=
  ⟨fun n => sigmaFiniteTrim_mono ((ℱ.interleave 𝓛 h𝓛).le n) (le_interleave n)⟩

/-! ### Conditional differences of the interleaved filtration -/

section Independent

variable {ℬ : MeasurableSpace Ω} {a : Ω → ℝ} {g : Ω → E}

/-- **The conditional difference at a revealing step.** Let `ℬ` be a σ-algebra containing the
level `ℱ j`, such that `ℬ, 𝓛 0, 𝓛 1, …` are independent. Let `a` be an integrable
`ℬ`-measurable scalar and `g` a bounded `𝓛 j`-measurable vector. Then the conditional
difference of `a • g` at the step of the interleaved filtration that reveals `𝓛 j` is
`E[a | ℱ j] • (g - E g)`. -/
theorem condExp_interleave_sub_ae_eq {j : ℕ} (hℬ : ℬ ≤ m₀) (hℱ : ℱ j ≤ ℬ)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (ha : AEStronglyMeasurable[ℬ] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[𝓛 j] g μ) (hgb : MemLp g ∞ μ) :
    μ[a • g | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] - μ[a • g | ℱ.interleave 𝓛 h𝓛 (2 * j)] =ᵐ[μ]
      fun ω => μ[a | ℱ j] ω • (g ω - ∫ x, g x ∂μ) := by
  have := hind.isProbabilityMeasure
  have hstep := (hind.indep_sup_iSup_lt_elim_some hℬ h𝓛 j).condExp_smul_sup_sub_eq
    (m := ℱ.interleave 𝓛 h𝓛 (2 * j))
    (by rw [interleave_two_mul]; exact sup_le_sup_right hℱ _)
    (sup_le hℬ (iSup₂_le fun i _ => h𝓛 i)) (h𝓛 j) (ha.mono le_sup_left) hai hg hgb
  rw [← interleave_two_mul_add_one] at hstep
  -- Forgetting the independent labels revealed before step `j` does not change `E[a | ·]`.
  have hforget : μ[a | ℱ.interleave 𝓛 h𝓛 (2 * j)] =ᵐ[μ] μ[a | ℱ j] := by
    rw [interleave_two_mul]
    exact (hind.indep_elim_none_iSup_lt hℬ h𝓛 j).condExp_sup_eq hℱ hℬ
      (iSup₂_le fun i _ => h𝓛 i) ha
  filter_upwards [hstep, hforget] with ω h₁ h₂
  rw [h₁, h₂]

end Independent

end MeasureTheory.Filtration
