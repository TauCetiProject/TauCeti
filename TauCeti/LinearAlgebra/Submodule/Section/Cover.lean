/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Section.Iterated
public import Mathlib.RingTheory.Artinian.Defs

/-!
# Detecting elements by sections

A family of sections detects elements if every nonzero vector belongs to
some upper endpoint but misses the corresponding lower endpoint. For
comparison of two filtrations we also need detection on quotients.
This stronger condition passes to the family induced on any section factor.

On an Artinian module, ordered sections detecting elements already detect
all nonzero cosets. Only the lower endpoints need to satisfy a descending
chain condition. In particular the ordered index set may be infinite.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, §§6–7, 10.
-/

public section

namespace Submodule.Section

variable {ι : Type*} {R M : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] {S : ι → Section R M}

/-- Every nonzero element survives in at least one section factor. -/
def Separates (S : ι → Section R M) : Prop :=
  ∀ x : M, x ≠ 0 → ∃ i, x ∈ (S i).snd ∧ x ∉ (S i).fst

/-- After adjoining any submodule X to both endpoints, the sections detect
every element outside X. Over rings this means every nonzero coset modulo X
meets some upper endpoint without meeting the corresponding lower endpoint. -/
def SeparatesCosets (S : ι → Section R M) : Prop :=
  ∀ (X : Submodule R M) (x : M), x ∉ X →
    ∃ i, x ∈ X ⊔ (S i).snd ∧ x ∉ X ⊔ (S i).fst

theorem separates_iff :
    Separates S ↔ ∀ x : M, x ≠ 0 → ∃ i, x ∈ (S i).snd ∧ x ∉ (S i).fst := Iff.rfl

theorem separatesCosets_iff :
    SeparatesCosets S ↔ ∀ (X : Submodule R M) (x : M), x ∉ X →
      ∃ i, x ∈ X ⊔ (S i).snd ∧ x ∉ X ⊔ (S i).fst := Iff.rfl

/-- Apply coset separation to the zero submodule. -/
theorem SeparatesCosets.separates (h : SeparatesCosets S) : Separates S := by
  intro x hx
  simpa using h ⊥ x (by simpa using hx)

/-- Each earlier upper endpoint lies in every later lower endpoint. -/
def IsOrdered [LT ι] (S : ι → Section R M) : Prop :=
  ∀ ⦃i j⦄, i < j → (S i).snd ≤ (S j).fst

theorem isOrdered_iff [LT ι] :
    IsOrdered S ↔ ∀ ⦃i j⦄, i < j → (S i).snd ≤ (S j).fst := Iff.rfl

/-- To detect a coset, descend to a smaller lower endpoint whenever
the element still belongs to the lower endpoint enlarged by X. -/
theorem Separates.separatesCosets_of_wellFounded [LinearOrder ι]
    (h : Separates S) (ho : IsOrdered S)
    (hw : WellFounded fun i j ↦ (S i).fst < (S j).fst) : SeparatesCosets S := by
  intro X x hx
  have step (i : ι) (hi : x ∈ X ⊔ (S i).fst) :
      ∃ j, (S j).fst < (S i).fst ∧ x ∈ X ⊔ (S j).snd := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hi
    obtain ⟨j, hj, hj'⟩ := h b (by rintro rfl; exact hx (by simpa using ha))
    have hji : j < i := by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact hlt
      · exact (hj' hb).elim
      · exact (hj' (ho hgt ((S i).fst_le_snd hb))).elim
    refine ⟨j, lt_of_le_of_ne ((S j).fst_le_snd.trans (ho hji)) ?_,
      mem_sup.mpr ⟨a, ha, b, hj, rfl⟩⟩
    intro he
    exact hj' (he.symm ▸ hb)
  obtain ⟨i, hi, _⟩ := h x (by rintro rfl; exact hx X.zero_mem)
  have aux (k : ι) : x ∈ X ⊔ (S k).snd →
      ∃ i, x ∈ X ⊔ (S i).snd ∧ x ∉ X ⊔ (S i).fst := by
    induction k using hw.induction with
    | h k ih =>
      intro hk
      by_cases hl : x ∈ X ⊔ (S k).fst
      · obtain ⟨j, hj, hj'⟩ := step k hl
        exact ih j hj hj'
      · exact ⟨k, hk, hl⟩
  exact aux i (mem_sup_right hi)

/-- On an Artinian module, an ordered family detecting nonzero vectors
detects all nonzero cosets. No finiteness of the index set is required. -/
theorem Separates.separatesCosets [LinearOrder ι] [IsArtinian R M]
    (h : Separates S) (ho : IsOrdered S) : SeparatesCosets S :=
  h.separatesCosets_of_wellFounded ho (InvImage.wf (fun i ↦ (S i).fst) wellFounded_lt)

end Semiring

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] {S : ι → Section R M}

/-- A family separating cosets still separates cosets after restriction to
an upper endpoint and projection to the corresponding factor. -/
theorem SeparatesCosets.induced (h : SeparatesCosets S) (B : Section R M) :
    SeparatesCosets fun i ↦ B.induced (S i) := by
  intro X z hz
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  let q : B.snd →ₗ[R] B.Factor := (B.fst.comap B.snd.subtype).mkQ
  let Y := (X.comap q).map B.snd.subtype
  have transfer (U : Submodule R M) :
      (x : M) ∈ Y ⊔ U ↔ q x ∈ X ⊔ B.imageInFactor U := by
    constructor
    · intro hx
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := mem_sup.mp hx
      have hb' : (x : M) - a ∈ U := by
        rw [← hab, subtype_apply, add_sub_cancel_left]
        exact hb
      exact mem_sup.mpr ⟨q a, ha, q (x - a),
        (B.mem_imageInFactor).mpr ⟨x - a, hb', rfl⟩, by rw [map_sub, add_sub_cancel]⟩
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp hx
      obtain ⟨y, hy, rfl⟩ := (B.mem_imageInFactor).mp hb
      have hxy : q (x - y) = a := by
        rw [map_sub, ← hab]
        exact add_sub_cancel_right _ _
      exact mem_sup.mpr ⟨↑(x - y), ⟨x - y, mem_comap.mpr (hxy.symm ▸ ha), rfl⟩,
        y, hy, by rw [Submodule.coe_sub, sub_add_cancel]⟩
  have hxy : (x : M) ∉ Y := by
    rintro ⟨y, hy, he⟩
    exact hz (B.snd.subtype_injective he ▸ hy)
  obtain ⟨i, hi, hi'⟩ := h Y x hxy
  refine ⟨i, ?_, ?_⟩
  · rw [induced_snd]; exact (transfer _).mp hi
  · rw [induced_fst]; exact mt (transfer _).mpr hi'

end Ring

end Submodule.Section
