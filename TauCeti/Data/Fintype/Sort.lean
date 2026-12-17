/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.WellFounded

/-!
# Sorting permutations of a finite linear order

Exactly one permutation of a finite linear order sorts the values of an injective map to a linear
order (`Equiv.Perm.existsUnique_strictMono_comp`). It is obtained from the order isomorphism of
the domain with the range given by Mathlib's `Fintype.orderIsoFinOfCardEq`.

For a map `g` on a well-founded linear order, a permutation `w` whose inverse is increasing on every
fiber of `g` is determined by `g ∘ w`, since a strictly increasing map on a fiber is determined by
its range (`Equiv.Perm.eq_of_comp_eq_comp_of_inv_strictMonoOn_fibers`).

Under any order isomorphism `e : n ≃o Fin N`, the image of a down-closed finset `T : Finset n` is
the initial segment `{j : Fin N | j.val < #T}` (`Finset.image_orderIso_eq_filter_lt`).

Every function on a finite type to a linear order is antitone along some listing of the type
(`Fintype.exists_equiv_fin_antitone_comp_symm`), by Mathlib's `Tuple.sortDesc`.
-/

public section

namespace Equiv.Perm

/-- Exactly one permutation of a finite linear order `α` sorts the values of an injective map
`f : α → β` to a linear order, that is, makes `f ∘ p` strictly increasing. -/
theorem existsUnique_strictMono_comp {α β : Type*} [LinearOrder α] [Finite α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) : ∃! p : Perm α, StrictMono (f ∘ p) := by
  have := Fintype.ofFinite α
  classical
  -- The order isomorphism of `α` with the range of `f` gives the sorting permutation.
  let o : α ≃o Set.range f := (Fintype.orderIsoFinOfCardEq α rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq (Set.range f) (Set.card_range_of_injective hf))
  let p : Perm α := o.toEquiv.trans (Equiv.ofInjective f hf).symm
  have hp : StrictMono (f ∘ p) := fun a b hab => by
    simpa [p, Equiv.apply_ofInjective_symm hf] using o.strictMono hab
  refine ⟨p, hp, fun q hq => Equiv.ext fun a => hf ?_⟩
  -- Two sorting permutations give strictly increasing maps with the same range.
  have hrange : Set.range (f ∘ q) = Set.range (f ∘ p) := by
    rw [Set.range_comp, Set.range_comp, q.range_eq_univ, p.range_eq_univ]
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT hq hp).1 hrange) a

/-- **A permutation whose inverse is increasing on the fibers of `g` is determined by `g ∘ w`**:
if `w⁻¹` and `w'⁻¹` are both strictly increasing on every fiber of `g`, and `g ∘ w = g ∘ w'`, then
`w = w'`. The order has to be well-founded, for instance finite; no order on the target of `g` is
involved. -/
theorem eq_of_comp_eq_comp_of_inv_strictMonoOn_fibers {α ι : Type*} [LinearOrder α]
    [WellFoundedLT α] {g : α → ι} {w w' : Perm α}
    (hw : ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b)
    (hw' : ∀ ⦃a b⦄, a < b → g a = g b → w'⁻¹ a < w'⁻¹ b) (h : g ∘ w = g ∘ w') : w = w' := by
  refine inv_injective (Equiv.ext fun a => ?_)
  -- On the fiber of `a`, both inverses are strictly increasing with range `{x | g (w x) = g a}`.
  have hrange (v : Perm α) :
      Set.range (fun b : {b // g b = g a} => v⁻¹ b) = {x | (g ∘ v) x = g a} := by
    ext x
    simp [Equiv.symm_apply_eq]
  have hmono {v : Perm α} (hv : ∀ ⦃b c⦄, b < c → g b = g c → v⁻¹ b < v⁻¹ c) :
      StrictMono fun b : {b // g b = g a} => v⁻¹ b :=
    fun b c hbc => hv hbc (b.property.trans c.property.symm)
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT (hmono hw) (hmono hw')).1
    (by rw [hrange, hrange, h])) ⟨a, rfl⟩

end Equiv.Perm

namespace Finset

/-- The image of a down-closed finset `T` under an order isomorphism `e : n ≃o Fin N` is the
initial segment `{j : Fin N | j.val < #T}`. -/
theorem image_orderIso_eq_filter_lt {n : Type*} [LinearOrder n] {N : ℕ}
    (T : Finset n) (e : n ≃o Fin N) (hT : ∀ a b : n, a ≤ b → b ∈ T → a ∈ T) :
    T.image e = Finset.univ.filter fun j : Fin N ↦ j.val < #T := by
  let p : Fin N → Prop := (· ∈ T.map e.toEquiv.toEmbedding)
  have hp : ∀ i j : Fin N, j ≤ i → p i → p j := fun i j hji hi ↦ by
    simp only [p, Finset.mem_map_equiv] at hi ⊢
    exact hT _ _ (e.symm.monotone hji) hi
  have hmap : T.image e = T.map e.toEquiv.toEmbedding :=
    (Finset.map_eq_image e.toEquiv.toEmbedding T).symm
  rw [hmap]
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_map e.toEquiv.toEmbedding]
  have h := (Fin.lt_card_filter_univ_iff_apply_of_imp p hp (j := j)).symm
  simpa only [p, Finset.filter_mem_eq_inter, Finset.univ_inter] using h

end Finset

namespace Fintype

/-- Every function `w` on a finite type to a linear order is antitone along some listing of the
type: there is `σ : α ≃ Fin (card α)` such that `w ∘ σ.symm` is antitone. -/
theorem exists_equiv_fin_antitone_comp_symm {α β : Type*} [Fintype α] [LinearOrder β]
    (w : α → β) : ∃ σ : α ≃ Fin (card α), Antitone (w ∘ σ.symm) := by
  refine ⟨((Tuple.sortDesc (w ∘ (equivFin α).symm)).trans (equivFin α).symm).symm, ?_⟩
  rw [Equiv.symm_symm, Equiv.coe_trans, ← Function.comp_assoc]
  exact Tuple.antitone_sortDesc _

end Fintype
