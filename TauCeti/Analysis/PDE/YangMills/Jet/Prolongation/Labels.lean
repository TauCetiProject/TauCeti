/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Independent equation labels at a finite prolongation

At field order `m + 2`, use all equations except the temporal equations
differentiated at least once in time. The temporal components are indexed by
`α`. The remaining components, indexed by `β`, can include scalar matter.
Multi-indices are ordinary derivative counts, with `none` the time direction.

## References

* G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
  §5.1.3, equations (5.10)–(5.13), for the split in flat coordinates.
-/

public section

namespace TauCeti.YangMillsJet.Prolongation

/-- Derivative counts up to total order `m`. -/
abbrev Multi (σ : Type*) (m : ℕ) := {I : σ →₀ ℕ // I.degree ≤ m}

/-- Field component and spacetime derivative. The same labels index equations
two stages higher in field order. -/
abbrev Slot (σ α β : Type*) (m : ℕ) := (α ⊕ β) × Multi (Option σ) m

/-- The retained temporal equations take only spatial derivatives.
All derivatives of the remaining equations are kept. -/
abbrev Row (σ α β : Type*) (m : ℕ) := (α × Multi σ m) ⊕ (β × Multi (Option σ) m)

variable {σ α β : Type*} {m n : ℕ}

/-- Include derivatives in a larger stage without changing any count. -/
@[expose] def raise (h : m ≤ n) (I : Multi σ m) : Multi σ n := ⟨I.val, I.property.trans h⟩

@[simp] theorem raise_refl (I : Multi σ m) : raise le_rfl I = I := (rfl)

@[simp] theorem raise_raise {l : ℕ} (h : m ≤ n) (g : n ≤ l) (I : Multi σ m) :
    raise g (raise h I) = raise (h.trans g) I := (rfl)

/-- Regard a purely spatial derivative as a spacetime derivative. -/
noncomputable def spatial (I : Multi σ m) : Multi (Option σ) m :=
  ⟨I.val.optionElim 0, by simpa [Finsupp.degree_optionElim] using I.property⟩

@[simp] theorem spatial_time (I : Multi σ m) : (spatial I).val none = 0 :=
  Finsupp.optionElim_apply_none _ _

@[simp] theorem spatial_some (I : Multi σ m) (i : σ) :
    (spatial I).val (some i) = I.val i :=
  Finsupp.optionElim_apply_some _ _ _

@[simp] theorem degree_spatial (I : Multi σ m) : (spatial I).val.degree = I.val.degree := by
  simp [spatial, Finsupp.degree_optionElim]

@[simp] theorem spatial_raise (h : m ≤ n) (I : Multi σ m) :
    spatial (raise h I) = raise h (spatial I) := (rfl)

/-- Inserting a zero time count preserves distinct spatial multi-indices. -/
theorem spatial_injective : Function.Injective (spatial (σ := σ) (m := m)) := by
  intro I J h
  exact Subtype.ext (Finsupp.ext fun i ↦ by simpa using congrArg (fun K ↦ K.val (some i)) h)

/-- A spacetime derivative is purely spatial precisely when its time count vanishes. -/
theorem mem_range_spatial (I : Multi (Option σ) m) :
    I ∈ Set.range spatial ↔ I.val none = 0 := by
  constructor
  · rintro ⟨J, rfl⟩
    exact spatial_time _
  intro hi
  have he : I.val.some.optionElim 0 = I.val := by
    simpa only [hi] using Finsupp.optionElim_some I.val
  refine ⟨⟨I.val.some, ?_⟩, Subtype.ext he⟩
  simpa [Finsupp.degree_optionElim] using (show (I.val.some.optionElim 0).degree ≤ m by
    rw [he]
    exact I.property)

/-- The equation component and derivative specified by a row. -/
noncomputable def label : Row σ α β m → Slot σ α β m
  | .inl (a, I) => (.inl a, spatial I)
  | .inr (b, I) => (.inr b, I)

@[simp] theorem label_inl (a : α) (I : Multi σ m) :
    label (.inl (a, I) : Row σ α β m) = (.inl a, spatial I) := (rfl)

@[simp] theorem label_inr (b : β) (I : Multi (Option σ) m) :
    label (.inr (b, I) : Row σ α β m) = (.inr b, I) := (rfl)

/-- Distinct retained rows have distinct equation labels. -/
theorem label_injective : Function.Injective (label (σ := σ) (α := α) (β := β) (m := m)) := by
  rintro (⟨a, I⟩ | ⟨b, I⟩) (⟨a', J⟩ | ⟨b', J⟩) <;>
    simp [label, spatial_injective.eq_iff]

/-- The omitted labels are exactly the temporal equations with a time derivative.
Dependence of the corresponding equations requires additional differential identities. -/
theorem not_mem_range_label (s : Slot σ α β m) :
    s ∉ Set.range label ↔ (∃ a, s.1 = .inl a) ∧ 0 < s.2.val none := by
  obtain ⟨a | b, I⟩ := s
  · have he : ((Sum.inl a, I) : Slot σ α β m) ∈ Set.range label ↔ I ∈ Set.range spatial := by
      constructor
      · rintro ⟨⟨_, J⟩ | ⟨_, J⟩, h⟩
        · exact ⟨J, congrArg Prod.snd h⟩
        · simp [label] at h
      rintro ⟨J, rfl⟩
      exact ⟨.inl (a, J), rfl⟩
    rw [he, mem_range_spatial]
    simp [Nat.pos_iff_ne_zero]
  have hb : ((Sum.inr b, I) : Slot σ α β m) ∈ Set.range label := ⟨.inr (b, I), rfl⟩
  simp [hb]

/-- Include independent equation labels at a higher order. -/
def raiseRow (h : m ≤ n) : Row σ α β m → Row σ α β n
  | .inl (a, I) => .inl (a, raise h I)
  | .inr (b, I) => .inr (b, raise h I)

/-- Include jet labels at a higher order. -/
@[expose] def raiseSlot (h : m ≤ n) (s : Slot σ α β m) : Slot σ α β n := (s.1, raise h s.2)

@[simp] theorem raiseSlot_refl (s : Slot σ α β m) : raiseSlot le_rfl s = s := (rfl)

@[simp] theorem raiseSlot_raiseSlot {l : ℕ} (h : m ≤ n) (g : n ≤ l) (s : Slot σ α β m) :
    raiseSlot g (raiseSlot h s) = raiseSlot (h.trans g) s := (rfl)

@[simp] theorem raiseRow_refl (i : Row σ α β m) : raiseRow le_rfl i = i := by
  cases i <;> rfl

@[simp] theorem raiseRow_raiseRow {l : ℕ} (h : m ≤ n) (g : n ≤ l) (i : Row σ α β m) :
    raiseRow g (raiseRow h i) = raiseRow (h.trans g) i := by
  cases i <;> rfl

@[simp] theorem raiseRow_inl (h : m ≤ n) (a : α) (I : Multi σ m) :
    raiseRow h (.inl (a, I) : Row σ α β m) = .inl (a, raise h I) := (rfl)

@[simp] theorem raiseRow_inr (h : m ≤ n) (b : β) (I : Multi (Option σ) m) :
    raiseRow h (.inr (b, I) : Row σ α β m) = .inr (b, raise h I) := (rfl)

@[simp] theorem label_raiseRow (h : m ≤ n) (i : Row σ α β m) :
    label (raiseRow h i) = raiseSlot h (label i) := by
  rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Exact number of scalar equation coordinates for gauge and matter components. -/
theorem card_row (σ α τ : Type*) [Fintype σ] [Fintype α] [Fintype τ] (m : ℕ) :
    Nat.card (Row σ α ((α × σ) ⊕ τ) m) =
      Fintype.card α * (Fintype.card σ * (m + (Fintype.card σ + 1)).choose
        (Fintype.card σ + 1) + (m + Fintype.card σ).choose (Fintype.card σ)) +
      Fintype.card τ * (m + (Fintype.card σ + 1)).choose (Fintype.card σ + 1) := by
  classical
  unfold Row Multi
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_sum, Nat.card_prod,
    Finsupp.card_degree_le_eq_choose, Finsupp.card_degree_le_eq_choose]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  ring

end TauCeti.YangMillsJet.Prolongation
