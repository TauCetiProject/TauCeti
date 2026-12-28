/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Section.Cover
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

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
def refineBy : Section R M :=
  ⟨⟨B.fst ⊔ B.snd ⊓ D.fst, B.fst ⊔ B.snd ⊓ D.snd⟩,
    sup_le_sup_left (inf_le_inf_left _ D.fst_le_snd) _⟩

@[simp]
theorem refineBy_fst : (B.refineBy D).fst = B.fst ⊔ B.snd ⊓ D.fst := (rfl)

@[simp]
theorem refineBy_snd : (B.refineBy D).snd = B.fst ⊔ B.snd ⊓ D.snd := (rfl)

theorem mem_refineBy_fst {x : M} :
    x ∈ (B.refineBy D).fst ↔ ∃ a ∈ B.fst, ∃ b ∈ B.snd ⊓ D.fst, a + b = x :=
  mem_sup

theorem mem_refineBy_snd {x : M} :
    x ∈ (B.refineBy D).snd ↔ ∃ a ∈ B.fst, ∃ b ∈ B.snd ⊓ D.snd, a + b = x :=
  mem_sup

/-- A refinement stays inside the first section. -/
theorem refineBy_le : B.refineBy D ≤ B :=
  ⟨le_sup_left, sup_le B.fst_le_snd inf_le_left⟩

/-- The identity takes the paired section into the refined section. -/
theorem mapsTo_refineBy : (B.pair D).MapsTo (B.refineBy D) LinearMap.id := by
  rw [mapsTo_iff, pair_fst, pair_snd]
  exact ⟨sup_le le_sup_right (inf_le_left.trans le_sup_left), le_sup_right⟩

/-- A map preserving both sections also preserves their refinement. -/
theorem MapsTo.refineBy {B D : Section R M} {C E : Section R N} {f : M →ₗ[R] N}
    (h : B.MapsTo C f) (k : D.MapsTo E f) : (B.refineBy D).MapsTo (C.refineBy E) f := by
  apply mapsTo_iff.mpr
  constructor
  · exact sup_le (fun _ hx ↦ mem_sup_left (h.fst_le hx))
      (fun _ hx ↦ mem_sup_right (mem_inf.mpr ⟨h.snd_le hx.1, k.fst_le hx.2⟩))
  · exact sup_le (fun _ hx ↦ mem_sup_left (h.fst_le hx))
      (fun _ hx ↦ mem_sup_right (mem_inf.mpr ⟨h.snd_le hx.1, k.snd_le hx.2⟩))

/-- The refined sections are ordered lexicographically by the two original orders. -/
theorem IsOrdered.refineBy {ι κ : Type*} [LT ι] [LT κ]
    {S : ι → Section R M} {T : κ → Section R M} (hs : IsOrdered S) (ht : IsOrdered T) :
    IsOrdered fun p : ι ×ₗ κ ↦ (S p.1).refineBy (T p.2) := by
  apply isOrdered_iff.mpr
  rintro ⟨i, j⟩ ⟨i', j'⟩ hpq
  rcases Prod.Lex.lt_iff.mp hpq with h | ⟨rfl, h⟩
  · exact (refineBy_le _ _).2.trans ((isOrdered_iff.mp hs h).trans (refineBy_le _ _).1)
  · exact sup_le_sup le_rfl (inf_le_inf_left _ (isOrdered_iff.mp ht h))

end Semiring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (B D : Section R M)

/-- The natural comparison between the paired and refined factors. -/
noncomputable def pairEquivRefineBy : (B.pair D).Factor ≃ₗ[R] (B.refineBy D).Factor := by
  have h₁ : (B.pair D).fst = (B.refineBy D).fst ⊓ D.snd := by
    rw [pair_fst, refineBy_fst, sup_comm B.fst,
      sup_inf_assoc_of_le B.fst (inf_le_right.trans D.fst_le_snd)]
  have h₂ : (B.pair D).snd = (B.refineBy D).snd ⊓ D.snd := by
    rw [pair_snd, refineBy_snd, sup_comm B.fst, sup_inf_assoc_of_le B.fst inf_le_right,
      sup_eq_left.mpr (inf_le_inf_right _ B.fst_le_snd)]
  have hp : (B.refineBy D).snd ≤ (B.refineBy D).fst ⊔ D.snd := by
    rw [refineBy_snd, refineBy_fst]
    exact sup_le (le_sup_left.trans le_sup_left) (inf_le_right.trans le_sup_right)
  exact (subquotientEquivOfEq _ _ _ _ h₁ h₂).trans
    (infSubquotientEquivOfLeSup (B.refineBy D).fst_le_snd hp)

@[simp]
theorem pairEquivRefineBy_mk (x : (B.pair D).snd) :
    B.pairEquivRefineBy D (Quotient.mk x) =
      Quotient.mk (⟨x, (B.mapsTo_refineBy D).snd_le x.property⟩ : (B.refineBy D).snd) := by
  rw [pairEquivRefineBy, LinearEquiv.trans_apply, subquotientEquivOfEq_mk,
    infSubquotientEquivOfLeSup_apply_mk]
  exact congrArg Quotient.mk (Subtype.ext rfl)

/-- The inverse sends the class of a vector in both upper endpoints back to its paired class. -/
@[simp]
theorem pairEquivRefineBy_symm_mk (x : (B.pair D).snd) :
    (B.pairEquivRefineBy D).symm
      (Quotient.mk (⟨x, (B.mapsTo_refineBy D).snd_le x.property⟩ : (B.refineBy D).snd)) =
        Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (B.pairEquivRefineBy_mk D x).symm

/-- Comparing paired with refined factors commutes with the maps on both. -/
theorem pairEquivRefineBy_factorMap {B D : Section R M} {C E : Section R N}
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
  apply separatesCosets_iff.mpr
  intro X x hx
  obtain ⟨i, hi, hi'⟩ := separatesCosets_iff.mp hs X x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hi
  let Y := (X ⊓ (S i).snd) ⊔ (S i).fst
  have hY : Y ≤ X ⊔ (S i).fst := sup_le_sup inf_le_left le_rfl
  have hb' : b ∉ Y := fun h ↦ hi' (add_mem (mem_sup_left ha) (hY h))
  obtain ⟨j, hj, hj'⟩ := separatesCosets_iff.mp ht Y b hb'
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
