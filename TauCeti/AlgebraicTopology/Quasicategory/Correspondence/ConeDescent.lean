/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.LimitRestriction
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.Order.SupClosed

/-!
# Extending prescribed cones over a finite union

Given one limit cone whose restrictions to the nonempty finite intersections
of the pieces are limiting, the whole space of cones restricts by a trivial
fibration to the union. Thus a prescribed partial cone extends strictly. A
single limiting restriction is enough to ensure the extension is a limit.
-/

public section

universe u v

open CategoryTheory MorphismProperty Simplicial

namespace SSet.slice

variable {C K L : SSet.{u}} [Quasicategory C] {p : K ⟶ C} {q : L ⟶ C}
  {ι : Type v} [Finite ι] [Nonempty ι]

/-- Descent for restriction of cones over a finite union of subcomplexes. -/
theorem IsLimit.rlp_map_ι_iSup {c : (slice p) _⦋0⦌} (hc : IsLimit p c)
    (V : ι → K.Subcomplex)
    (h : ∀ S : Finset ι, S.Nonempty → IsLimit ((S.inf V).ι ≫ p)
      ((map (S.inf V).ι (𝟙 C) (by simp)).app _ c)) :
    (monomorphisms SSet.{u}).rlp
      (map (⨆ i, V i).ι (𝟙 C) (by simp) : slice p ⟶ slice ((⨆ i, V i).ι ≫ p)) := by
  classical
  have := Fintype.ofFinite ι
  let R : Set K.Subcomplex := {A | (monomorphisms SSet.{u}).rlp
    (map A.ι (𝟙 C) (by simp) : slice p ⟶ slice (A.ι ≫ p))}
  let F : Set K.Subcomplex := {A | ∃ S : Finset ι, S.Nonempty ∧ A = S.inf V}
  have hr : Finset.univ.sup V ∈ R := by
    refine TauCeti.finset_sup_mem_of_inf_closed (𝓥 := F)
      (fun _ hA _ hB hAB ↦ rlp_map_ι_sup hA hB hAB) ?_ ?_ Finset.univ_nonempty V
      (fun j _ ↦ ⟨{j}, by simp⟩)
    · rintro _ ⟨S, hS, rfl⟩
      exact (hc.isLimit_map_iff_rlp _ _).mp (h S hS)
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, -, rfl⟩
      exact ⟨S ∪ T, hS.mono Finset.subset_union_left, Finset.inf_union.symm⟩
  rw [Finset.sup_eq_iSup] at hr
  simp only [Finset.mem_univ, iSup_pos] at hr
  exact hr

omit [Quasicategory C] in
/-- A trivial fibration of cone categories lifts a prescribed cone exactly. -/
lemma exists_cone_of_rlp_map (i : L ⟶ K) (h : i ≫ p ≫ 𝟙 C = q)
    (ht : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) h)) (d : (slice q) _⦋0⦌) :
    ∃ c : (slice p) _⦋0⦌, (map i (𝟙 C) h).app _ c = d := by
  have := isSplitEpi_of_rlp_monomorphisms ht
  exact ⟨(section_ (map i (𝟙 C) h)).app _ d, by
    rw [← types_comp_apply, ← NatTrans.comp_app, IsSplitEpi.id]
    rfl⟩

/-- Extend a prescribed family of cones along a finite union. A limiting
restriction to one piece forces the extended cone to be limiting. -/
theorem IsLimit.exists_extension_iSup {c : (slice p) _⦋0⦌} (hc : IsLimit p c)
    (V : ι → K.Subcomplex)
    (h : ∀ S : Finset ι, S.Nonempty → IsLimit ((S.inf V).ι ≫ p)
      ((map (S.inf V).ι (𝟙 C) (by simp)).app _ c))
    (d : (slice ((⨆ i, V i).ι ≫ p)) _⦋0⦌) (j : ι)
    (hd : IsLimit ((V j).ι ≫ p)
      ((map (Subcomplex.homOfLE (le_iSup V j)) (𝟙 C) (by simp)).app _ d)) :
    ∃ e : (slice p) _⦋0⦌, IsLimit p e ∧
      (map (⨆ i, V i).ι (𝟙 C) (by simp)).app _ e = d := by
  obtain ⟨e, he⟩ := exists_cone_of_rlp_map _ _ (hc.rlp_map_ι_iSup V h) d
  refine ⟨e, ?_, he⟩
  have hj : IsLimit ((V j).ι ≫ p)
      ((map (V j).ι (𝟙 C) (by simp)).app _ c) := by
    let R (A : K.Subcomplex) := IsLimit (A.ι ≫ p) ((map A.ι (𝟙 C) (by simp)).app _ c)
    change R (V j)
    rw [← Finset.inf_singleton (f := V) (b := j)]
    exact h {j} (Finset.singleton_nonempty j)
  rw [isLimit_iff_of_rlp_map _ _ ((hc.isLimit_map_iff_rlp _ _).mp hj)]
  rw [← he, ← types_comp_apply, ← NatTrans.comp_app, map_comp] at hd
  simpa using hd

end SSet.slice
