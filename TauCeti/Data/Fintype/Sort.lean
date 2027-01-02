/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Monotone.Monovary
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lemmas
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

A nonempty finite linear order is isomorphic to some `Fin (n + 1)` (`Fintype.orderIsoFinSucc`).

Under any order isomorphism `e : n ≃o Fin N`, the image of a down-closed finset `T : Finset n` is
the initial segment `{j : Fin N | j.val < #T}` (`Finset.image_orderIso_eq_filter_lt`).

Every function on a finite type to a linear order is antitone along some listing of the type
(`Fintype.exists_equiv_fin_antitone_comp_symm`), by Mathlib's `Tuple.sortDesc`, and likewise
monotone along another one (`Fintype.exists_equiv_fin_monotone_comp_symm`). On a finite partial
order, a monotone function is monotone along some linear extension, a monotone listing of the
poset (`Monotone.exists_monotone_equiv_fin_monotone_comp_symm`): ties between values are broken
by the number of strictly smaller elements. For a constant function this says that every finite
partial order has a linear extension.

An injective word `w : Fin k → α` in a finite linear order is the increasing enumeration of its
image followed by a unique permutation of `Fin k`. So a sum over all words of a function that
vanishes on the non-injective ones is a double sum over the `k`-element subsets `s` of `α` and the
permutations `σ` of `Fin k`, at the words `s.orderEmbOfFin _ ∘ σ`
(`Fintype.sum_eq_sum_orderEmbOfFin_comp_perm`). This is how alternating sums over words collect
into sums over subsets, as in the expansion of a product of linear forms in an exterior algebra.

Finitely many functions into a preorder, any two of which are strictly ordered in the same way at
every point, can be listed so that the list is strictly increasing at every point
(`Set.Finite.exists_strictMono_range_eq_of_pairwise`).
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

/-- A nonempty finite linear order `α` is isomorphic to `Fin (n + 1)`, where `n + 1` is its
cardinality. This is the form of `Fintype.orderIsoFinOfCardEq` for statements about the types
`Fin (n + 1)`. -/
noncomputable def orderIsoFinSucc (α : Type*) [Fintype α] [LinearOrder α] [Nonempty α] :
    α ≃o Fin (card α - 1 + 1) :=
  (orderIsoFinOfCardEq α (Nat.sub_add_cancel card_pos).symm).symm

/-- Every function `w` on a finite type to a linear order is antitone along some listing of the
type: there is `σ : α ≃ Fin (card α)` such that `w ∘ σ.symm` is antitone. -/
theorem exists_equiv_fin_antitone_comp_symm {α β : Type*} [Fintype α] [LinearOrder β]
    (w : α → β) : ∃ σ : α ≃ Fin (card α), Antitone (w ∘ σ.symm) := by
  refine ⟨((Tuple.sortDesc (w ∘ (equivFin α).symm)).trans (equivFin α).symm).symm, ?_⟩
  rw [Equiv.symm_symm, Equiv.coe_trans, ← Function.comp_assoc]
  exact Tuple.antitone_sortDesc _

/-- Every function `w` on a finite type to a linear order is monotone along some listing of the
type: there is `σ : α ≃ Fin (card α)` such that `w ∘ σ.symm` is monotone. -/
theorem exists_equiv_fin_monotone_comp_symm {α β : Type*} [Fintype α] [LinearOrder β]
    (w : α → β) : ∃ σ : α ≃ Fin (card α), Monotone (w ∘ σ.symm) :=
  (exists_equiv_fin_antitone_comp_symm (OrderDual.toDual ∘ w)).imp fun _ h ↦
    antitone_toDual_comp_iff.1 (by rwa [Function.comp_assoc] at h)

/-- On a finite type, permuting the arguments of `y` can make it vary in the same order as `x`. -/
theorem exists_perm_monovary_comp {ι α β : Type*} [Finite ι] [LinearOrder α] [LinearOrder β]
    (x : ι → α) (y : ι → β) : ∃ σ : Equiv.Perm ι, Monovary x (y ∘ σ) := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := exists_equiv_fin_antitone_comp_symm x
  obtain ⟨t, ht⟩ := exists_equiv_fin_antitone_comp_symm y
  refine ⟨s.trans t.symm, ?_⟩
  simpa [Function.comp_def] using (hs.monovary ht).comp_right s

/-- **Products over injective words.** If `F` is `1` at every non-injective word
`w : Fin k → α` in a finite linear order `α`, then its product over all words is the product, over
the `k`-element subsets `s` of `α` and the permutations `σ` of `Fin k`, of `F` at the word
`s.orderEmbOfFin _ ∘ σ` listing `s` in the order given by `σ`. -/
@[to_additive /-- **Sums over injective words.** If `F` vanishes at every non-injective word
`w : Fin k → α` in a finite linear order `α`, then its sum over all words is the sum, over the
`k`-element subsets `s` of `α` and the permutations `σ` of `Fin k`, of `F` at the word
`s.orderEmbOfFin _ ∘ σ` listing `s` in the order given by `σ`. -/]
theorem prod_eq_prod_orderEmbOfFin_comp_perm {α M : Type*} [Fintype α] [LinearOrder α]
    [CommMonoid M] {k : ℕ} (F : (Fin k → α) → M)
    (hF : ∀ w, ¬ Function.Injective w → F w = 1) :
    ∏ w, F w =
      ∏ s : {s : Finset α // s.card = k}, ∏ σ : Equiv.Perm (Fin k),
        F (s.val.orderEmbOfFin s.prop ∘ σ) := by
  classical
  rw [← prod_prod_type']
  refine (prod_of_injective (fun p : {s : Finset α // s.card = k} × Equiv.Perm (Fin k) =>
    p.fst.val.orderEmbOfFin p.fst.prop ∘ p.snd) ?_ _ _ ?_ fun _ => rfl).symm
  · -- The word `s.orderEmbOfFin _ ∘ σ` has image `s`, and determines `σ`.
    rintro ⟨⟨s, hs⟩, σ⟩ ⟨⟨t, ht⟩, τ⟩ h
    obtain rfl : s = t := by
      simpa [← Finset.image_image] using congrArg (Finset.univ.image ·) h
    simp only [Prod.mk.injEq, true_and]
    exact Equiv.ext fun i => (s.orderEmbOfFin hs).injective (congrFun h i)
  · -- An injective word, sorted by a permutation `p`, is the enumeration of its image.
    intro w hw
    refine hF w fun hinj => hw ?_
    have hs : (Finset.univ.image w).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_fin]
    obtain ⟨p, hp, -⟩ := Equiv.Perm.existsUnique_strictMono_comp hinj
    have hwp := Finset.orderEmbOfFin_unique hs
      (fun i => Finset.mem_image_of_mem w (Finset.mem_univ (p i))) hp
    refine ⟨(⟨_, hs⟩, p⁻¹), funext fun i => ?_⟩
    simp [← hwp]

end Fintype

namespace Monotone

open Finset in
/-- A monotone function `f` from a finite partial order to a linear order is monotone along some
linear extension of `P`: there is a monotone bijection `e : P ≃ Fin (card P)` such that
`f ∘ e.symm` is monotone. -/
theorem exists_monotone_equiv_fin_monotone_comp_symm {P β : Type*} [PartialOrder P] [Fintype P]
    [LinearOrder β] {f : P → β} (hf : Monotone f) :
    ∃ e : P ≃ Fin (Fintype.card P), Monotone e ∧ Monotone (f ∘ e.symm) := by
  classical
  -- Ties between the values of `f` are broken by the number of strictly smaller elements, which
  -- makes the sorting key strictly monotone on `P`.
  let k : P → β ×ₗ ℕ := fun x ↦ toLex (f x, #{y | y < x})
  have hk : StrictMono k := by
    intro x y hxy
    refine Prod.Lex.toLex_lt_toLex.2 ((hf hxy.le).lt_or_eq.imp_right fun h ↦ ⟨h, ?_⟩)
    refine card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨x, by simpa using hxy, by simp⟩)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.trans hxy
  obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_monotone_comp_symm k
  refine ⟨e, fun x y hxy ↦ ?_, fun i j hij ↦ by
    simpa [k] using Prod.Lex.monotone_fst _ _ (he hij)⟩
  rcases hxy.lt_or_eq with hxy | rfl
  · exact le_of_not_gt fun h ↦ (hk hxy).not_ge (by simpa using he h.le)
  · exact le_rfl

end Monotone

namespace Set.Finite

/-- A finite set `G` of functions into a preorder, any two of which are strictly ordered in the same
way at every point, can be listed as `θ₀, θ₁, …, θₖ₋₁` with `θ₀ x < θ₁ x < ⋯ < θₖ₋₁ x` at every
point `x`. -/
theorem exists_strictMono_range_eq_of_pairwise {B Y : Type*} [Preorder Y] {G : Set (B → Y)}
    (hG : G.Finite) (h : G.Pairwise fun f g ↦ (∀ x, f x < g x) ∨ ∀ x, g x < f x) :
    ∃ k, ∃ θ : Fin k → B → Y, Set.range θ = G ∧ ∀ x, StrictMono fun i ↦ θ i x := by
  classical
  -- Over an empty base every listing will do.
  rcases isEmpty_or_nonempty B with hB | ⟨⟨x₀⟩⟩
  · obtain ⟨k, θ, -, hθ⟩ := hG.fin_param
    exact ⟨k, θ, hθ, fun x ↦ (hB.false x).elim⟩
  -- Otherwise "smaller at every point" is a strict total order on `G`.
  let r (f g : G) : Prop := ∀ x, f.val x < g.val x
  have : IsStrictTotalOrder G r :=
    { trichotomous f g hfg hgf := by
        by_contra hne
        exact (h.subtype _ _ hne).elim hfg hgf
      irrefl f hf := (hf x₀).false
      trans f g k hfg hgk x := (hfg x).trans (hgk x) }
  have := hG.fintype
  -- The order is passed explicitly, as `G` also carries the pointwise order of `B → Y`.
  have hlist {α : Type _} [LinearOrder α] [Fintype α] :
      ∃ e : Fin (Fintype.card α) → α, Function.Surjective e ∧ StrictMono e :=
    ⟨monoEquivOfFin α rfl, (monoEquivOfFin α rfl).surjective, (monoEquivOfFin α rfl).strictMono⟩
  obtain ⟨e, he, hmono⟩ := @hlist G (linearOrderOfSTO r) _
  exact ⟨_, fun i ↦ (e i).val, (he.range_comp _).trans Subtype.range_coe,
    fun x i j hij ↦ hmono hij x⟩

end Set.Finite
