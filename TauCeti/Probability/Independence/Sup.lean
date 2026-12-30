/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import TauCeti.Data.Option.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Independence of a join of σ-algebras

If `m₁` is independent of `m` and `m₂` is independent of `m₁ ⊔ m`, then the join `m₁ ⊔ m₂` is
independent of `m`. The proof checks independence on the π-system of intersections generating the
join. Here and below, all σ-algebras are sub-σ-algebras of the ambient measurable space, which
carries the measure.

Independence is also preserved by joining across two independent blocks: if `m₁` is independent of
`n₁`, `m₂` is independent of `n₂` and the block `m₁ ⊔ n₁` is independent of the block `m₂ ⊔ n₂`,
then `m₁ ⊔ m₂` is independent of `n₁ ⊔ n₂`. Likewise two independent families of σ-algebras that
are independent of each other can be joined index by index.

If the sub-σ-algebras `m i` are independent and the sub-σ-algebra `n` is independent of their join,
then for disjoint sets `S` and `T` of indices `n ⊔ ⨆ i ∈ S, m i` is independent of `⨆ i ∈ T, m i`.
In particular the next member of an independent sequence is independent of the past enlarged by `n`.

If `ℬ, 𝓛 0, 𝓛 1, …` are independent, then `ℬ` is independent of the join `⨆ i < j, 𝓛 i` of the
first `j` of the `𝓛 i`, and `𝓛 j` is independent of `ℬ ⊔ ⨆ i < j, 𝓛 i`.

## Main declarations

* `ProbabilityTheory.Indep.sup_left`: if `m₁` is independent of `m` and `m₂` is independent of
  `m₁ ⊔ m`, then `m₁ ⊔ m₂` is independent of `m`.
* `ProbabilityTheory.IndepFun.prodMk_left`: the same for random variables. If `X` is independent of
  `Z` and `Y` is independent of `(X, Z)`, then `(X, Y)` is independent of `Z`.
* `ProbabilityTheory.Indep.sup_sup`: joining two independent pairs from independent blocks.
* `ProbabilityTheory.iIndep.sup`: joining two independent families, independent of each other,
  index by index.
* `ProbabilityTheory.iIndep.indep_sup_iSup_of_disjoint`: independence of `n ⊔ ⨆ i ∈ S, m i` and
  `⨆ i ∈ T, m i` for disjoint sets `S` and `T` of indices, where `n` and the `m i` are
  sub-σ-algebras of the ambient measurable space, the `m i` are independent, and `n` is independent
  of their join.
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

/-- If `X` is independent of `Z` and `Y` is independent of the pair `(X, Z)`, then the pair `(X, Y)`
is independent of `Z`. -/
theorem IndepFun.prodMk_left [IsZeroOrProbabilityMeasure μ] {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXZ : IndepFun X Z μ) (hY : IndepFun Y (fun ω ↦ (X ω, Z ω)) μ) (hXm : AEMeasurable X μ)
    (hYm : AEMeasurable Y μ) (hZm : AEMeasurable Z μ) :
    IndepFun (fun ω ↦ (X ω, Y ω)) Z μ := by
  -- Pass to measurable versions, whose σ-algebras lie below the ambient one.
  have hXZ' := (IndepFun_iff_Indep _ _ _).1 (hXZ.congr hXm.ae_eq_mk hZm.ae_eq_mk)
  have hY' := (IndepFun_iff_Indep _ _ _).1
    (hY.congr hYm.ae_eq_mk (hXm.ae_eq_mk.prodMk hZm.ae_eq_mk))
  rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk] at hY'
  have h := hXZ'.sup_left hY' hXm.measurable_mk.comap_le hYm.measurable_mk.comap_le
    hZm.measurable_mk.comap_le
  rw [← MeasurableSpace.comap_prodMk] at h
  exact ((IndepFun_iff_Indep _ _ _).2 h).congr (hXm.ae_eq_mk.prodMk hYm.ae_eq_mk).symm
    hZm.ae_eq_mk.symm

/-- If `m₁` is independent of `n₁`, `m₂` is independent of `n₂`, and the two blocks `m₁ ⊔ n₁` and
`m₂ ⊔ n₂` are independent, then `m₁ ⊔ m₂` is independent of `n₁ ⊔ n₂`. -/
theorem Indep.sup_sup [IsZeroOrProbabilityMeasure μ] {m₁ m₂ n₁ n₂ : MeasurableSpace Ω}
    (h₁ : Indep m₁ n₁ μ) (h₂ : Indep m₂ n₂ μ) (h : Indep (m₁ ⊔ n₁) (m₂ ⊔ n₂) μ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hn₁ : n₁ ≤ mΩ) (hn₂ : n₂ ≤ mΩ) :
    Indep (m₁ ⊔ m₂) (n₁ ⊔ n₂) μ := by
  -- `n₁ ⊔ n₂` is independent of `m₁`, and `m₂` is independent of the join of the other three.
  have hm₁n : Indep (n₁ ⊔ n₂) m₁ μ := h₁.symm.sup_left
    (indep_of_indep_of_le h.symm le_sup_right (sup_comm n₁ m₁).le) hn₁ hn₂ hm₁
  have hm₂n : Indep (n₂ ⊔ (m₁ ⊔ n₁)) m₂ μ := h₂.symm.sup_left
    (indep_of_indep_of_le_right h (sup_comm n₂ m₂).le) hn₂ (sup_le hm₁ hn₁) hm₂
  have hle : m₁ ⊔ (n₁ ⊔ n₂) ≤ n₂ ⊔ (m₁ ⊔ n₁) :=
    sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right le_sup_right) le_sup_left)
  exact hm₁n.symm.sup_left (indep_of_indep_of_le_right hm₂n.symm hle) hm₁ hm₂ (sup_le hn₁ hn₂)

/-- If `(m i)` and `(n i)` are independent families of σ-algebras and their joins `⨆ i, m i` and
`⨆ i, n i` are independent, then the σ-algebras `m i ⊔ n i` are independent. -/
theorem iIndep.sup {ι : Type*} {m n : ι → MeasurableSpace Ω} (hm : iIndep m μ) (hn : iIndep n μ)
    (h : Indep (⨆ i, m i) (⨆ i, n i) μ) (hm_le : ∀ i, m i ≤ mΩ) (hn_le : ∀ i, n i ≤ mΩ) :
    iIndep (fun i ↦ m i ⊔ n i) μ := by
  refine iIndepSets.iIndep (fun i ↦ sup_le (hm_le i) (hn_le i)) _
    (fun i ↦ MeasurableSpace.isPiSystem_inter_measurableSet (m i) (n i))
    (fun i ↦ MeasurableSpace.sup_eq_generateFrom_inter_measurableSet (m i) (n i)) ?_
  rw [iIndepSets_iff]
  intro s f hf
  choose! a b ha hb hab using hf
  have hsplit (t : Finset ι) (ht : t ⊆ s) :
      μ ((⋂ i ∈ t, a i) ∩ ⋂ i ∈ t, b i) = (∏ i ∈ t, μ (a i)) * ∏ i ∈ t, μ (b i) := by
    rw [← hm.meas_biInter fun i hi ↦ ha i (ht hi), ← hn.meas_biInter fun i hi ↦ hb i (ht hi)]
    exact (Indep_iff _ _ _).1 h _ _
      (.biInter t.countable_toSet fun i hi ↦ le_iSup m i _ (ha i (ht hi)))
      (.biInter t.countable_toSet fun i hi ↦ le_iSup n i _ (hb i (ht hi)))
  calc μ (⋂ i ∈ s, f i) = μ ((⋂ i ∈ s, a i) ∩ ⋂ i ∈ s, b i) := by
        simp_rw [← Set.iInter_inter_distrib]
        exact congrArg μ (Set.iInter₂_congr hab)
    _ = ∏ i ∈ s, μ (a i) * μ (b i) := by rw [hsplit s subset_rfl, Finset.prod_mul_distrib]
    _ = ∏ i ∈ s, μ (f i) := Finset.prod_congr rfl fun i hi ↦ by
        simpa [hab i hi] using (hsplit {i} (Finset.singleton_subset_iff.2 hi)).symm

/-- Let `n` and all the `m i` be sub-σ-algebras of the ambient measurable space. If the `m i` are
independent and `n` is independent of their join `⨆ i, m i`, then for disjoint sets `S` and `T` of
indices the join of `n` and of the `m i` with `i ∈ S` is independent of the join of the `m i` with
`i ∈ T`. -/
theorem iIndep.indep_sup_iSup_of_disjoint {ι : Type*} {m : ι → MeasurableSpace Ω}
    {n : MeasurableSpace Ω} (hm : iIndep m μ) (hn : Indep n (⨆ i, m i) μ)
    (hm_le : ∀ i, m i ≤ mΩ) (hn_le : n ≤ mΩ) {S T : Set ι} (hST : Disjoint S T) :
    Indep (n ⊔ ⨆ i ∈ S, m i) (⨆ i ∈ T, m i) μ := by
  have := hm.isProbabilityMeasure
  rw [sup_comm]
  exact (indep_iSup_of_disjoint hm_le hm hST).sup_left
    (indep_of_indep_of_le_right hn (sup_le (iSup₂_le fun i _ ↦ le_iSup m i)
      (iSup₂_le fun i _ ↦ le_iSup m i)))
    (iSup₂_le fun i _ ↦ hm_le i) hn_le (iSup₂_le fun i _ ↦ hm_le i)

section OptionElim

variable {ℬ : MeasurableSpace Ω} {𝓛 : ℕ → MeasurableSpace Ω}

/-- If `ℬ, 𝓛 0, 𝓛 1, …` are independent, then `ℬ` is independent of the join `⨆ i < j, 𝓛 i` of
the first `j` of the `𝓛 i`. -/
theorem iIndep.indep_elim_none_iSup_lt (h : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (hℬ : ℬ ≤ mΩ) (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (j : ℕ) : Indep ℬ (⨆ i < j, 𝓛 i) μ :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (Option.elim_le hℬ h𝓛) h
      (S := {none}) (T := {none}ᶜ) disjoint_compl_right)
    (le_iSup₂ (f := fun o _ => o.elim ℬ 𝓛) none (Set.mem_singleton _))
    (iSup₂_le fun i _ => le_iSup₂ (f := fun o _ => o.elim ℬ 𝓛) (some i) (by simp))

/-- If `ℬ, 𝓛 0, 𝓛 1, …` are independent, then `𝓛 j` is independent of `ℬ` together with the
first `j` of the `𝓛 i`. -/
theorem iIndep.indep_sup_iSup_lt_elim_some (h : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (hℬ : ℬ ≤ mΩ) (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (j : ℕ) : Indep (ℬ ⊔ ⨆ i < j, 𝓛 i) (𝓛 j) μ :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (Option.elim_le hℬ h𝓛) h
      (S := {some j}ᶜ) (T := {some j}) disjoint_compl_left)
    (sup_le (le_iSup₂ (f := fun o _ => o.elim ℬ 𝓛) none (by simp))
      (iSup₂_le fun i hi => le_iSup₂ (f := fun o _ => o.elim ℬ 𝓛) (some i) (by simp [hi.ne])))
    (le_iSup₂ (f := fun o _ => o.elim ℬ 𝓛) (some j) (Set.mem_singleton _))

end OptionElim

end ProbabilityTheory
