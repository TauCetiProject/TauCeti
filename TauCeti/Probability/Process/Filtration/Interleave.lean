/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp

/-!
# Interleaving a filtration with independent information

Let `ℱ` be a filtration indexed by `ℕ` and let `𝓛 0, 𝓛 1, …` be σ-algebras. The filtration
`ℱ.interleave 𝓛` reveals, after each level `ℱ j`, the σ-algebra `𝓛 j`:

`ℱ.interleave 𝓛 (2 j) = ℱ j ⊔ ⨆ i < j, 𝓛 i`,
`ℱ.interleave 𝓛 (2 j + 1) = ℱ j ⊔ ⨆ i ≤ j, 𝓛 i`.

When the `𝓛 i` are independent of each other and of a σ-algebra `ℬ` containing every level of
`ℱ`, the step from `2 j` to `2 j + 1` reveals `𝓛 j` and nothing else. For a `ℬ`-measurable
scalar `a` and a bounded `𝓛 j`-measurable vector `g`, the conditional difference of `a • g` at
this step is

`E[a • g | ℱ.interleave 𝓛 (2 j + 1)] - E[a • g | ℱ.interleave 𝓛 (2 j)] = E[a | ℱ j] • (g - E g)`.

Thus a scalar test on `ℱ` becomes a vector-valued test on the interleaved filtration whose
conditional differences are the conditional expectations `E[a | ℱ j]` times the centred
fresh vector `g - E g`. This is how the sharp constant of the dual Doob inequality transfers to
conditional difference projections on mixed `Lʳ(ℓ¹)` norms.

## Main declarations

* `MeasureTheory.Filtration.interleave`: the interleaved filtration.
* `TauCeti.condExp_smul_sup_ae_eq_of_indep`, `TauCeti.condExp_smul_ae_eq_of_indep`: conditioning
  `a • g` with and without the information carried by `g`, when `g` is independent of `a`.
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

namespace TauCeti

/-! ### Conditioning a product with an independent factor -/

variable {m ℋ 𝓛 : MeasurableSpace Ω} {a : Ω → ℝ} {g : Ω → E}

/-- **Conditioning on the information of an independent factor.** Let `m ≤ ℋ`, let `a` be
integrable and `ℋ`-measurable, and let `g` be bounded and measurable for a σ-algebra `𝓛`
independent of `ℋ`. Given `m ⊔ 𝓛`, the factor `g` is known and the best prediction of `a` is
still `E[a | m]`. -/
theorem condExp_smul_sup_ae_eq_of_indep (hmℋ : m ≤ ℋ) (hℋ : ℋ ≤ m₀) (h𝓛 : 𝓛 ≤ m₀)
    (hind : Indep ℋ 𝓛 μ) (ha : AEStronglyMeasurable[ℋ] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[𝓛] g μ) (hgb : MemLp g ∞ μ) :
    μ[a • g | m ⊔ 𝓛] =ᵐ[μ] μ[a | m] • g := by
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := m ⊔ 𝓛) hai
    (hai.smul_of_top_left hgb) (hg.mono le_sup_right)
  filter_upwards [hpull, hind.condExp_sup_eq hmℋ hℋ h𝓛 ha] with ω h₁ h₂
  rw [h₁, Pi.smul_apply', Pi.smul_apply', h₂]

/-- **Conditioning a product with an independent bounded factor.** Let `m ≤ ℋ`, let `a` be
integrable and `ℋ`-measurable, and let `g` be bounded and measurable for a σ-algebra `𝓛`
independent of `ℋ`. Then `E[a • g | m] = E[a | m] • E g`. -/
theorem condExp_smul_ae_eq_of_indep [IsFiniteMeasure μ] (hmℋ : m ≤ ℋ) (hℋ : ℋ ≤ m₀)
    (h𝓛 : 𝓛 ≤ m₀) (hind : Indep ℋ 𝓛 μ) (ha : AEStronglyMeasurable[ℋ] a μ)
    (hai : Integrable a μ) (hg : AEStronglyMeasurable[𝓛] g μ) (hgb : MemLp g ∞ μ) :
    μ[a • g | m] =ᵐ[μ] fun ω => μ[a | m] ω • ∫ x, g x ∂μ := by
  have hm : m ≤ m₀ := hmℋ.trans hℋ
  -- Condition first on `m ⊔ 𝓛`, where `g` is known, then on `m`, which is independent of `g`.
  have htower := condExp_condExp_of_le (μ := μ) (f := a • g) le_sup_left (sup_le hm h𝓛)
  have hsup := condExp_congr_ae (m := m) (condExp_smul_sup_ae_eq_of_indep hmℋ hℋ h𝓛 hind ha
    hai hg hgb)
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m := m) (f := μ[a | m])
    stronglyMeasurable_condExp.aestronglyMeasurable (integrable_condExp.smul_of_top_left hgb)
    (hgb.integrable le_top)
  have hindg : μ[g | m] =ᵐ[μ] fun _ => ∫ x, g x ∂μ := by
    have h := condExp_indep_eq h𝓛 hm hg.stronglyMeasurable_mk
      (indep_of_indep_of_le_right hind.symm hmℋ)
    have hmk : g =ᵐ[μ] hg.mk g := hg.ae_eq_mk
    filter_upwards [condExp_congr_ae (m := m) hmk, h] with ω h₁ h₂
    rw [h₁, h₂, integral_congr_ae hmk]
  filter_upwards [htower, hsup, hpull, hindg] with ω h₁ h₂ h₃ h₄
  rw [← h₁, h₂, h₃, Pi.smul_apply', h₄]

/-- **The conditional difference revealing an independent factor.** Under the hypotheses of
`TauCeti.condExp_smul_ae_eq_of_indep`, adjoining `𝓛` to `m` changes the conditional expectation
of `a • g` by `E[a | m] • (g - E g)`. -/
theorem condExp_smul_sup_sub_ae_eq_of_indep [IsFiniteMeasure μ] (hmℋ : m ≤ ℋ) (hℋ : ℋ ≤ m₀)
    (h𝓛 : 𝓛 ≤ m₀) (hind : Indep ℋ 𝓛 μ) (ha : AEStronglyMeasurable[ℋ] a μ)
    (hai : Integrable a μ) (hg : AEStronglyMeasurable[𝓛] g μ) (hgb : MemLp g ∞ μ) :
    μ[a • g | m ⊔ 𝓛] - μ[a • g | m] =ᵐ[μ]
      fun ω => μ[a | m] ω • (g ω - ∫ x, g x ∂μ) := by
  filter_upwards [condExp_smul_sup_ae_eq_of_indep hmℋ hℋ h𝓛 hind ha hai hg hgb,
    condExp_smul_ae_eq_of_indep hmℋ hℋ h𝓛 hind ha hai hg hgb] with ω h₁ h₂
  rw [Pi.sub_apply, h₁, h₂, Pi.smul_apply', smul_sub]

end TauCeti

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
`i < (n + 1) / 2`. -/
theorem interleave_apply (n : ℕ) :
    ℱ.interleave 𝓛 h𝓛 n = ℱ (n / 2) ⊔ ⨆ i < (n + 1) / 2, 𝓛 i := (rfl)

/-- The even levels of the interleaved filtration: the level `ℱ j` together with the
σ-algebras `𝓛 i` revealed before it. -/
theorem interleave_two_mul (j : ℕ) : ℱ.interleave 𝓛 h𝓛 (2 * j) = ℱ j ⊔ ⨆ i < j, 𝓛 i := by
  rw [interleave_apply, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]

/-- The odd levels of the interleaved filtration: the even level `2 j` together with `𝓛 j`. -/
theorem interleave_two_mul_add_one (j : ℕ) :
    ℱ.interleave 𝓛 h𝓛 (2 * j + 1) = ℱ.interleave 𝓛 h𝓛 (2 * j) ⊔ 𝓛 j := by
  rw [interleave_two_mul, interleave_apply, show (2 * j + 1) / 2 = j by omega,
    show (2 * j + 1 + 1) / 2 = j + 1 by omega, Nat.iSup_lt_succ, sup_assoc]

/-! ### Conditional differences of the interleaved filtration -/

section Independent

variable {ℬ : MeasurableSpace Ω} {a : Ω → ℝ} {g : Ω → E}

/-- From the independence of `ℬ` and the `𝓛 i`, the σ-algebra `ℬ` is independent of the
information `⨆ i < j, 𝓛 i` revealed before step `j`. -/
private theorem indep_base_iSup_lt (h𝓛 : ∀ i, 𝓛 i ≤ m₀) (hℬ : ℬ ≤ m₀)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (j : ℕ) : Indep ℬ (⨆ i < j, 𝓛 i) μ := by
  have hle : ∀ o : Option ℕ, o.elim ℬ 𝓛 ≤ m₀ := fun o => by cases o <;> simp [hℬ, h𝓛]
  refine indep_of_indep_of_le (indep_iSup_of_disjoint hle hind
    (S := {none}) (T := {none}ᶜ) disjoint_compl_right) ?_ ?_
  · exact le_iSup₂_of_le (f := fun o (_ : o ∈ ({none} : Set (Option ℕ))) => o.elim ℬ 𝓛) none
      rfl le_rfl
  · exact iSup₂_le fun i _ => le_iSup₂_of_le
      (f := fun o (_ : o ∈ ({none}ᶜ : Set (Option ℕ))) => o.elim ℬ 𝓛) (some i)
      (by simp) le_rfl

/-- From the independence of `ℬ` and the `𝓛 i`, the σ-algebra `𝓛 j` is independent of `ℬ`
together with the information `⨆ i < j, 𝓛 i` revealed before it. -/
private theorem indep_sup_iSup_lt (h𝓛 : ∀ i, 𝓛 i ≤ m₀) (hℬ : ℬ ≤ m₀)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ) (j : ℕ) :
    Indep (ℬ ⊔ ⨆ i < j, 𝓛 i) (𝓛 j) μ := by
  have hle : ∀ o : Option ℕ, o.elim ℬ 𝓛 ≤ m₀ := fun o => by cases o <;> simp [hℬ, h𝓛]
  refine indep_of_indep_of_le (indep_iSup_of_disjoint hle hind
    (S := {some j}ᶜ) (T := {some j}) disjoint_compl_left) ?_ ?_
  · refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · exact le_iSup₂_of_le (f := fun o (_ : o ∈ ({some j}ᶜ : Set (Option ℕ))) => o.elim ℬ 𝓛)
        none (by simp) le_rfl
    · exact le_iSup₂_of_le (f := fun o (_ : o ∈ ({some j}ᶜ : Set (Option ℕ))) => o.elim ℬ 𝓛)
        (some i) (by simp [hi.ne]) le_rfl
  · exact le_iSup₂_of_le (f := fun o (_ : o ∈ ({some j} : Set (Option ℕ))) => o.elim ℬ 𝓛)
      (some j) rfl le_rfl

/-- **The conditional difference at a revealing step.** Let `ℬ` be a σ-algebra containing every
level of `ℱ`, such that `ℬ, 𝓛 0, 𝓛 1, …` are independent. Let `a` be an integrable
`ℬ`-measurable scalar and `g` a bounded `𝓛 j`-measurable vector. Then the conditional
difference of `a • g` at the step of the interleaved filtration that reveals `𝓛 j` is
`E[a | ℱ j] • (g - E g)`. -/
theorem condExp_interleave_sub_ae_eq (hℬ : ℬ ≤ m₀) (hℱ : ∀ j, ℱ j ≤ ℬ)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ) (j : ℕ)
    (ha : AEStronglyMeasurable[ℬ] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[𝓛 j] g μ) (hgb : MemLp g ∞ μ) :
    μ[a • g | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] - μ[a • g | ℱ.interleave 𝓛 h𝓛 (2 * j)] =ᵐ[μ]
      fun ω => μ[a | ℱ j] ω • (g ω - ∫ x, g x ∂μ) := by
  have := hind.isProbabilityMeasure
  have hstep := TauCeti.condExp_smul_sup_sub_ae_eq_of_indep (m := ℱ.interleave 𝓛 h𝓛 (2 * j))
    (ℋ := ℬ ⊔ ⨆ i < j, 𝓛 i) (by rw [interleave_two_mul]; exact sup_le_sup_right (hℱ j) _)
    (sup_le hℬ (iSup₂_le fun i _ => h𝓛 i)) (h𝓛 j) (indep_sup_iSup_lt h𝓛 hℬ hind j)
    (ha.mono le_sup_left) hai hg hgb
  rw [← interleave_two_mul_add_one] at hstep
  -- Forgetting the independent labels revealed before step `j` does not change `E[a | ·]`.
  have hforget : μ[a | ℱ.interleave 𝓛 h𝓛 (2 * j)] =ᵐ[μ] μ[a | ℱ j] := by
    rw [interleave_two_mul]
    exact (indep_base_iSup_lt h𝓛 hℬ hind j).condExp_sup_eq (hℱ j) hℬ (iSup₂_le fun i _ => h𝓛 i) ha
  filter_upwards [hstep, hforget] with ω h₁ h₂
  rw [h₁, h₂]

end Independent

end MeasureTheory.Filtration
