/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Independence of a join of σ-algebras

If `m₁` is independent of `m` and `m₂` is independent of `m₁ ⊔ m`, then the join `m₁ ⊔ m₂` is
independent of `m`. The proof checks independence on the π-system of intersections generating the
join.

If `ℬ, 𝓛 0, 𝓛 1, …` are independent, then `ℬ` is independent of the join `⨆ i < j, 𝓛 i` of the
first `j` of the `𝓛 i`, and `𝓛 j` is independent of `ℬ ⊔ ⨆ i < j, 𝓛 i`.

## Main declarations

* `ProbabilityTheory.Indep.sup_left`: if `m₁` is independent of `m` and `m₂` is independent of
  `m₁ ⊔ m`, then `m₁ ⊔ m₂` is independent of `m`.
* `ProbabilityTheory.iIndep.indep_elim_none_iSup_lt`,
  `ProbabilityTheory.iIndep.indep_sup_iSup_lt_elim_some`: independence of `ℬ`, of the first `j`
  of the `𝓛 i` and of `𝓛 j`, for an independent family `ℬ, 𝓛 0, 𝓛 1, …`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `m₁` is independent of `m` and `m₂` is independent of `m₁ ⊔ m`, then the join `m₁ ⊔ m₂` is
independent of `m`. -/
theorem Indep.sup_left [IsZeroOrProbabilityMeasure μ] {m₁ m₂ m : MeasurableSpace Ω}
    (h₁ : Indep m₁ m μ) (h₂ : Indep m₂ (m₁ ⊔ m) μ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hm : m ≤ mΩ) : Indep (m₁ ⊔ m₂) m μ := by
  refine IndepSets.indep (sup_le hm₁ hm₂) hm
    (MeasurableSpace.isPiSystem_inter_measurableSet m₁ m₂)
    (@MeasurableSpace.isPiSystem_measurableSet Ω m)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m₁ m₂)
    (@MeasurableSpace.generateFrom_measurableSet Ω m).symm ?_
  rw [IndepSets_iff]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have ha' : MeasurableSet[m₁ ⊔ m] a := le_sup_left (b := m) _ ha
  have hac : MeasurableSet[m₁ ⊔ m] (a ∩ c) := ha'.inter (le_sup_right (a := m₁) _ hc)
  have hset : a ∩ b ∩ c = b ∩ (a ∩ c) := by grind
  calc μ (a ∩ b ∩ c) = μ (b ∩ (a ∩ c)) := by rw [hset]
    -- `b ∈ m₂` is independent of `a ∩ c ∈ m₁ ⊔ m`
    _ = μ b * μ (a ∩ c) := (Indep_iff _ _ _).1 h₂ b _ hb hac
    -- `a ∈ m₁` is independent of `c ∈ m`
    _ = μ b * (μ a * μ c) := by rw [(Indep_iff _ _ _).1 h₁ a c ha hc]
    -- `b ∈ m₂` is independent of `a ∈ m₁ ⊔ m`
    _ = μ (b ∩ a) * μ c := by rw [(Indep_iff _ _ _).1 h₂ b a hb ha', mul_assoc]
    _ = μ (a ∩ b) * μ c := by rw [Set.inter_comm]

section OptionElim

variable {ℬ : MeasurableSpace Ω} {𝓛 : ℕ → MeasurableSpace Ω}

/-- Each member of the family `ℬ, 𝓛 0, 𝓛 1, …` is a sub-σ-algebra of the ambient one. -/
private theorem elim_le (hℬ : ℬ ≤ mΩ) (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (o : Option ℕ) : o.elim ℬ 𝓛 ≤ mΩ := by
  cases o <;> simp [hℬ, h𝓛]

/-- A member of the family `ℬ, 𝓛 0, 𝓛 1, …` with index in `S` lies below the join over `S`. -/
private theorem elim_le_biSup {S : Set (Option ℕ)} {o : Option ℕ} (ho : o ∈ S) :
    o.elim ℬ 𝓛 ≤ ⨆ o ∈ S, o.elim ℬ 𝓛 :=
  le_iSup₂ (f := fun o (_ : o ∈ S) => o.elim ℬ 𝓛) o ho

/-- If `ℬ, 𝓛 0, 𝓛 1, …` are independent, then `ℬ` is independent of the join `⨆ i < j, 𝓛 i` of
the first `j` of the `𝓛 i`. -/
theorem iIndep.indep_elim_none_iSup_lt (h : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (hℬ : ℬ ≤ mΩ) (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (j : ℕ) : Indep ℬ (⨆ i < j, 𝓛 i) μ :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (elim_le hℬ h𝓛) h
      (S := {none}) (T := {none}ᶜ) disjoint_compl_right)
    (elim_le_biSup (o := none) rfl)
    (iSup₂_le fun i _ => elim_le_biSup (o := some i) (by simp))

/-- If `ℬ, 𝓛 0, 𝓛 1, …` are independent, then `𝓛 j` is independent of `ℬ` together with the
first `j` of the `𝓛 i`. -/
theorem iIndep.indep_sup_iSup_lt_elim_some (h : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (hℬ : ℬ ≤ mΩ) (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (j : ℕ) : Indep (ℬ ⊔ ⨆ i < j, 𝓛 i) (𝓛 j) μ :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (elim_le hℬ h𝓛) h
      (S := {some j}ᶜ) (T := {some j}) disjoint_compl_left)
    (sup_le (elim_le_biSup (o := none) (by simp))
      (iSup₂_le fun i hi => elim_le_biSup (o := some i) (by simp [hi.ne])))
    (elim_le_biSup (o := some j) rfl)

end OptionElim

end ProbabilityTheory
