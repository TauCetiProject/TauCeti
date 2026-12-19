/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Section.Comparison

/-!
# Refining one section by another

Adding the first lower endpoint to both endpoints of a paired section
realizes its factor inside the original filtration. These refinements
inherit lexicographic ordering and detect cosets. The inclusion of the
intersection induces a natural isomorphism from the paired factor.

This is the comparison of the functors F and G and the abstract covering
step of W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, §7 and Lemma 10.5.
-/

public section

namespace Submodule.Section

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (B D : Section R M)

/-- Refine the section B by intersecting with D and adjoining the lower endpoint of B. -/
@[expose] def refineBy : Section R M :=
  ⟨⟨B.fst ⊔ B.snd ⊓ D.fst, B.fst ⊔ B.snd ⊓ D.snd⟩,
    sup_le_sup_left (inf_le_inf_left _ D.fst_le_snd) _⟩

theorem refineBy_fst : (B.refineBy D).fst = B.fst ⊔ B.snd ⊓ D.fst := rfl

theorem refineBy_snd : (B.refineBy D).snd = B.fst ⊔ B.snd ⊓ D.snd := rfl

/-- A refinement stays inside the first section. -/
theorem refineBy_le : B.refineBy D ≤ B :=
  ⟨le_sup_left, sup_le B.fst_le_snd inf_le_left⟩

/-- The identity takes the paired section into the refined section. -/
theorem mapsTo_refineBy : (B.pair D).MapsTo (B.refineBy D) LinearMap.id :=
  ⟨sup_le le_sup_right (inf_le_left.trans le_sup_left), le_sup_right⟩

/-- A map preserving both sections also preserves their refinement. -/
theorem MapsTo.refineBy {B D : Section R M} {C E : Section R N} {f : M →ₗ[R] N}
    (h : B.MapsTo C f) (k : D.MapsTo E f) : (B.refineBy D).MapsTo (C.refineBy E) f := by
  constructor
  · exact sup_le (fun _ hx ↦ mem_sup_left (h.1 hx))
      (fun _ hx ↦ mem_sup_right (mem_inf.mpr ⟨h.2 hx.1, k.1 hx.2⟩))
  · exact sup_le (fun _ hx ↦ mem_sup_left (h.1 hx))
      (fun _ hx ↦ mem_sup_right (mem_inf.mpr ⟨h.2 hx.1, k.2 hx.2⟩))

/-- The refined sections are ordered lexicographically by the two original orders. -/
theorem IsOrdered.refineBy {ι κ : Type*} [LT ι] [LT κ]
    {S : ι → Section R M} {T : κ → Section R M} (hs : IsOrdered S) (ht : IsOrdered T) :
    IsOrdered fun p : ι ×ₗ κ ↦ (S p.1).refineBy (T p.2) := by
  intro p q hpq
  cases hpq with
  | left _ _ h => exact (refineBy_le _ _).2.trans ((hs h).trans (refineBy_le _ _).1)
  | right _ h => exact sup_le_sup le_rfl (inf_le_inf_left _ (ht h))

end Semiring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (B D : Section R M)

/-- Adjoining the first lower endpoint to the upper and lower pieces
does not change the factor. -/
theorem bijective_factorMap_refineBy :
    Function.Bijective (B.mapsTo_refineBy D).factorMap := by
  constructor
  · rw [MapsTo.factorMap_injective_iff]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (mem_comap.mp hx.2)
    exact mem_sup.mpr ⟨b, hb, a, ⟨ha, by
      simpa using D.snd.sub_mem hx.1.2 (D.fst_le_snd hb.2)⟩, add_comm ..⟩
  · rw [MapsTo.factorMap_surjective_iff, map_id, refineBy_snd, pair_snd]
    exact sup_le (le_sup_left.trans le_sup_right) le_sup_left

/-- The natural comparison between the paired and refined factors. -/
noncomputable def pairEquivRefineBy : (B.pair D).Factor ≃ₗ[R] (B.refineBy D).Factor :=
  LinearEquiv.ofBijective _ (B.bijective_factorMap_refineBy D)

@[simp]
theorem pairEquivRefineBy_mk (x : (B.pair D).snd) :
    B.pairEquivRefineBy D (Quotient.mk x) =
      Quotient.mk (⟨x, mem_sup_right x.property⟩ : (B.refineBy D).snd) :=
  (B.mapsTo_refineBy D).factorMap_mk x

/-- Comparing paired with refined factors commutes with the maps on both. -/
theorem pairEquivRefineBy_natural {B D : Section R M} {C E : Section R N}
    {f : M →ₗ[R] N} (h : B.MapsTo C f) (k : D.MapsTo E f) (z : (B.pair D).Factor) :
    C.pairEquivRefineBy E ((h.pair k).factorMap z) =
      (h.refineBy k).factorMap (B.pairEquivRefineBy D z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  simp only [MapsTo.factorMap_mk, pairEquivRefineBy_mk]

/-- Refining two families which separate cosets gives another family
separating cosets in the ambient module. -/
theorem SeparatesCosets.refineBy {ι κ : Type*}
    {S : ι → Section R M} {T : κ → Section R M} (hs : SeparatesCosets S)
    (ht : SeparatesCosets T) :
    SeparatesCosets fun p : ι ×ₗ κ ↦ (S p.1).refineBy (T p.2) := by
  intro X x hx
  obtain ⟨i, hi, hi'⟩ := hs X x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hi
  let Y := (X ⊓ (S i).snd) ⊔ (S i).fst
  have hY : Y ≤ X ⊔ (S i).fst := sup_le_sup inf_le_left le_rfl
  have hb' : b ∉ Y := fun h ↦ hi' (add_mem (mem_sup_left ha) (hY h))
  obtain ⟨j, hj, hj'⟩ := ht Y b hb'
  refine ⟨toLex (i, j), ?_, ?_⟩
  · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup.mp hj
    have hc' : c ∈ (S i).snd := sup_le inf_le_right (S i).fst_le_snd hc
    have hd' : d ∈ (S i).snd := by simpa using (S i).snd.sub_mem hb hc'
    rw [refineBy_snd, ← sup_assoc]
    exact add_mem (mem_sup_left (mem_sup_left ha))
      (add_mem (mem_sup_left (hY hc)) (mem_sup_right ⟨hd', hd⟩))
  · intro hn
    obtain ⟨c, hc, d, hd, he⟩ := mem_sup.mp hn
    have hd' : d ∈ (S i).snd :=
      ((S i).refineBy_le (T j)).2 (((S i).refineBy (T j)).fst_le_snd hd)
    have hcd : b - d = c - a := by rw [sub_eq_sub_iff_add_eq_add, add_comm b, he]
    have hmem : b - d ∈ Y :=
      mem_sup_left ⟨hcd.symm ▸ X.sub_mem hc ha, (S i).snd.sub_mem hb hd'⟩
    have hle : ((S i).refineBy (T j)).fst ≤ Y ⊔ (T j).fst :=
      sup_le (le_sup_right.trans le_sup_left) (inf_le_right.trans le_sup_right)
    apply hj'
    simpa using add_mem (mem_sup_left hmem) (hle hd)

end Submodule.Section
