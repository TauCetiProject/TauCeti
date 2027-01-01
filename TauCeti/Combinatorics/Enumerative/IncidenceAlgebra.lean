/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Atoms
import TauCeti.Order.Atoms.Interval
import TauCeti.Order.Interval.Finset.Basic

/-!
# Order invariance, converse Möbius inversion and Weisner's theorem

The Möbius function is invariant under order embeddings with order-connected range
(`OrderEmbedding.mu_map`), in particular under order isomorphisms (`OrderIso.mu_map`), and additive
maps preserving `1` carry it from one coefficient group to another (`IncidenceAlgebra.map_mu`).
Hence the Möbius function of an order-connected subset, such as an interval, is the restriction of
that of the ambient order (`IncidenceAlgebra.mu_subtype`), and `μ(a, b)` only depends on the
isomorphism type of the interval `[a, b]` (`OrderIso.mu_eq_mu_of_Icc`). The value `μ(a, b)` in a
subset only depends on the elements of the subset strictly between `a` and `b`
(`TauCeti.mu_subtype_congr`).

Mathlib's `IncidenceAlgebra.moebius_inversion_bot` recovers `f` from its lower sums
`g x = ∑_{y ≤ x} f y` as `f x = ∑_{y ≤ x} μ(y, x) g y`. This file proves the converse direction:
summing the Möbius transform `x ↦ ∑_{z ≤ x} μ(z, x) g z` over the lower set of `x` gives back
`g x`.

It also proves Weisner's theorem: in a locally finite join-semilattice, the values `μ(c, x)`
summed over the elements `x ∈ [c, d]` whose join with a fixed `a` is `d` cancel, provided
`¬a ≤ c`. The coefficients only need an additive commutative group with a distinguished `1`, the
level at which `μ` is defined: the statement is proved over `ℤ` and transported along
`n ↦ n • 1`. In a finite
lattice, taking `c = ⊥`, `d = ⊤` and `a` an atom turns this into a recurrence for `μ(⊥, ⊤)` in
terms of the Möbius function on smaller intervals; this is how the Möbius function of the lattice
of noncrossing partitions is computed.

From Weisner's theorem follows P. Hall's theorem: in a locally finite join-semilattice with a
bottom element, if `μ(⊥, x) ≠ 0` then `x` is the join of the atoms below it. The proof is by
strong induction on `x`, applying Weisner's theorem to the join `a` of the atoms below `x`: a term
`y < x` with `μ(⊥, y) ≠ 0` is a join of atoms, so `y ≤ a`; hence if `a < x`, only the term
`y = x` is left and `μ(⊥, x) = 0`.

## Main results

* `OrderEmbedding.mu_map` — an order embedding `f` with order-connected range satisfies
  `μ(f a, f b) = μ(a, b)`. For given `a` and `b` it suffices that the range contains all elements
  strictly between `f a` and `f b` (`OrderEmbedding.mu_map_of_forall_mem_range`).
* `OrderIso.mu_map_subtype` — an order isomorphism onto an order-connected subset preserves `μ`.
* `IncidenceAlgebra.mu_subtype` — on an order-connected subset `s`, `μ_s(a, b) = μ(a, b)`.
* `OrderIso.mu_eq_mu_of_Icc` — if `[a, b] ≃o [c, d]`, then `μ(a, b) = μ(c, d)`.
* `TauCeti.mu_subtype_congr` — two subsets with the same elements strictly between `a` and `b` have
  the same Möbius value at `(a, b)`.
* `IncidenceAlgebra.map_mu` — an additive map `f : 𝕜 → 𝕝` with `f 1 = 1` satisfies
  `f (μ_𝕜(a, b)) = μ_𝕝(a, b)`.
* `IncidenceAlgebra.mu_eq_of_sum_Icc_eq` — if `∑_{y ∈ [a, x]} g y` is `1` for `x = a` and `0` for
  every other `x ∈ [a, b]`, then `μ(a, b) = g b`.
* `IncidenceAlgebra.mu_toDual_toDual` — the Möbius function of the order dual reverses the
  arguments.
* `IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul` — `∑_{y ≤ x} ∑_{z ≤ y} μ(z, y) g z = g x`.
* `IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero` — *Weisner's theorem*: for `¬a ≤ c`,
  `∑_{x ∈ [c, d], x ⊔ a = d} μ(c, x) = 0`.
* `TauCeti.exists_finset_isAtom_sup_eq_of_mu_ne_zero` — *P. Hall's theorem*: if `μ(⊥, x) ≠ 0`,
  then `x` is the supremum of a finite set of atoms.
* `IncidenceAlgebra.le_of_mu_ne_zero_of_forall_covBy_le`: if `μ(s, t) ≠ 0`, `s ≤ u` and each `a`
  with `s ⋖ a ≤ t` lies below `u`, then `t ≤ u`.
* `IncidenceAlgebra.mu_eq_zero_of_forall_covBy_le`: if `s ≤ u < t` and each `a` with
  `s ⋖ a ≤ t` lies below `u`, then `μ(s, t) = 0`.
* `IncidenceAlgebra.mu_eq_zero_of_forall_le_covBy`: if `s < u ≤ t` and each `c` with
  `s ≤ c ⋖ t` lies above `u`, then `μ(s, t) = 0`.
* `IncidenceAlgebra.mu_bot_top_eq_zero_of_inf_coatoms_ne_bot`: if the meet of the coatoms of a
  finite bounded meet-semilattice is not `⊥`, then `μ(⊥, ⊤) = 0`.
* `IncidenceAlgebra.mu_eq_zero_of_lt_of_lt`: in a linear order, `s < x < t` gives `μ(s, t) = 0`.
* `IncidenceAlgebra.mu_linearOrder`: in a linear order, `μ(s, t)` is `1` if `s = t`, `-1` if
  `s ⋖ t`, and `0` otherwise.

## References

* L. Weisner, *Abstract theory of inversion of finite series*, Trans. Amer. Math. Soc. 38 (1935),
  474–484.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 3.9.3.
* P. Hall, *The Eulerian functions of a group*, Quart. J. Math. 7 (1936), 134–151.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 3.9.5.
* C. Defant, AxiomMath, *EnumerativeCombinatorics*,
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>:
  `IncidenceAlgebra.mu_bot_top_eq_zero_of_inf_coatoms_ne_bot` generalizes its theorem of the same
  name. `IncidenceAlgebra.mu_linearOrder` generalizes from `ℤ` the theorem of the same name in
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean` there.
  `TauCeti.mu_subtype_congr` is adapted from `EnumerativeCombinatorics.mu_finset_subtype_congr` in
  `EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean` there.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.8.1 (chains).
-/

public section

open Finset IncidenceAlgebra

namespace IncidenceAlgebra

section Sum

variable {R α : Type*} [LE α]

instance [Zero R] : IsZeroApply (IncidenceAlgebra R α) := {}

instance [AddZeroClass R] : IsAddApply (IncidenceAlgebra R α) := {}

end Sum

section Mu

variable {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [Preorder α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- If `μ(a, b)` is nonzero, then `a = b` or `a < b`. In a partial order this is
`IncidenceAlgebra.le_of_ne_zero`; in a preorder it excludes that `a` and `b` are different elements
with `a ≤ b` and `b ≤ a`. -/
theorem eq_or_lt_of_mu_ne_zero {a b : α} (h : mu 𝕜 a b ≠ 0) : a = b ∨ a < b := by
  by_contra! hab
  exact h (by rw [mu_eq_neg_sum_Ico_of_ne hab.1, Ico_eq_empty hab.2, sum_empty, neg_zero])

end Mu

end IncidenceAlgebra

namespace OrderEmbedding

variable {𝕜 α β : Type*} [AddCommGroup 𝕜] [One 𝕜]
  [Preorder α] [LocallyFiniteOrder α] [DecidableEq α]
  [Preorder β] [LocallyFiniteOrder β] [DecidableEq β]

/-- If the range of an order embedding `f` contains all elements strictly between `f a` and `f b`,
then `μ(f a, f b) = μ(a, b)`. -/
theorem mu_map_of_forall_mem_range (f : α ↪o β) {a b : α}
    (hf : ∀ y, f a < y → y < f b → y ∈ Set.range f) : mu 𝕜 (f a) (f b) = mu 𝕜 a b := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hab : a = b
    · subst b
      simp
    rw [mu_eq_neg_sum_Ico_of_ne (f.injective.ne hab), mu_eq_neg_sum_Ico_of_ne hab, neg_inj]
    have hsub : (Ico a b).map f.toEmbedding ⊆ Ico (f a) (f b) := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      simpa using hx
    rw [← sum_subset hsub fun y hy hy' ↦ ?_, sum_map]
    · refine sum_congr rfl fun x hx => ?_
      obtain ⟨hax, hxb⟩ := mem_Ico.1 hx
      exact ih _ (hn ▸ card_Icc_lt_card_Icc_right (hax.trans hxb.le) le_rfl hxb)
        (fun y hay hyx ↦ hf y hay (hyx.trans (f.lt_iff_lt.2 hxb))) rfl
    -- If the term of `y` is nonzero, then `y` is `f a` or lies strictly between `f a` and `f b`.
    · by_contra hne
      have hyb := (mem_Ico.1 hy).2
      obtain ⟨x, rfl⟩ : y ∈ Set.range f :=
        (eq_or_lt_of_mu_ne_zero hne).elim (fun h ↦ ⟨a, h⟩) fun h ↦ hf y h hyb
      exact hy' (mem_map_of_mem _ (by simpa using hy))

/-- The Möbius function is invariant under order embeddings with order-connected range: such an
embedding identifies each interval `[a, b]` with the interval `[f a, f b]`. -/
theorem mu_map (f : α ↪o β) (hf : (Set.range f).OrdConnected) (a b : α) :
    mu 𝕜 (f a) (f b) = mu 𝕜 a b :=
  f.mu_map_of_forall_mem_range fun _ hay hyb ↦ hf.out ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨hay.le, hyb.le⟩

/-- The Möbius function is invariant under order isomorphisms. -/
@[simp]
theorem _root_.OrderIso.mu_map (e : α ≃o β) (a b : α) : mu 𝕜 (e a) (e b) = mu 𝕜 a b :=
  e.toOrderEmbedding.mu_map (by simpa using Set.ordConnected_univ) a b

/-- The Möbius function is invariant under an order isomorphism onto an order-connected subset. -/
theorem _root_.OrderIso.mu_map_subtype {s : Set β} [s.OrdConnected] (e : α ≃o s) (a b : α) :
    mu 𝕜 (e a : β) (e b) = mu 𝕜 a b := by
  let f : α ↪o β := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hrange : Set.range f = s := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (e y).property, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [f]⟩⟩
  exact f.mu_map (hrange.symm ▸ ‹s.OrdConnected›) a b

end OrderEmbedding

namespace IncidenceAlgebra

variable {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [Preorder α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- The Möbius function of an order-connected subset `s` of `α`, for any locally finite order on
`s`, is the restriction of the Möbius function of `α`. -/
@[simp]
theorem mu_subtype {s : Set α} [s.OrdConnected] [LocallyFiniteOrder s] [DecidableEq s]
    (a b : s) : mu 𝕜 a b = mu 𝕜 (a : α) b :=
  ((OrderEmbedding.subtype (· ∈ s)).mu_map (by simpa) a b).symm

end IncidenceAlgebra

namespace OrderIso

variable {𝕜 α β : Type*} [AddCommGroup 𝕜] [One 𝕜]
  [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]

/-- The Möbius function only depends on the isomorphism type of the interval: if the intervals
`[a, b]` of `α` and `[c, d]` of `β` are order-isomorphic, then `μ(a, b) = μ(c, d)`. -/
theorem mu_eq_mu_of_Icc {a b : α} {c d : β} (e : Set.Icc a b ≃o Set.Icc c d) :
    mu 𝕜 a b = mu 𝕜 c d := by
  classical
  by_cases hab : a ≤ b
  · have hcd : c ≤ d := (e ⟨a, le_rfl, hab⟩).prop.1.trans (e ⟨a, le_rfl, hab⟩).prop.2
    -- `e` sends the least and greatest elements of `[a, b]` to those of `[c, d]`.
    have hc : e ⟨a, le_rfl, hab⟩ = ⟨c, le_rfl, hcd⟩ :=
      e.map_bot' (fun x => x.prop.1) fun y => y.prop.1
    have hd : e ⟨b, hab, le_rfl⟩ = ⟨d, hcd, le_rfl⟩ :=
      e.map_top' (fun x => x.prop.2) fun y => y.prop.2
    calc mu 𝕜 a b = mu 𝕜 (⟨a, le_rfl, hab⟩ : Set.Icc a b) ⟨b, hab, le_rfl⟩ :=
          (mu_subtype (s := Set.Icc a b) ⟨a, le_rfl, hab⟩ ⟨b, hab, le_rfl⟩).symm
      _ = mu 𝕜 (e ⟨a, le_rfl, hab⟩) (e ⟨b, hab, le_rfl⟩) := (e.mu_map _ _).symm
      _ = mu 𝕜 c d := by rw [hc, hd, mu_subtype]
  · have hcd : ¬c ≤ d := fun hcd => hab ((e.symm ⟨c, le_rfl, hcd⟩).prop.1.trans
      (e.symm ⟨c, le_rfl, hcd⟩).prop.2)
    rw [apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le hcd]

end OrderIso

namespace TauCeti

/-- The value `μ(a, b)` in a subset with the induced order only depends on the elements of the
subset strictly between `a` and `b`. -/
theorem mu_subtype_congr {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [Preorder α] {p q : α → Prop}
    {_ : LocallyFiniteOrder (Subtype p)} {_ : DecidableEq (Subtype p)}
    {_ : LocallyFiniteOrder (Subtype q)} {_ : DecidableEq (Subtype q)} {a b : α}
    (hpa : p a) (hpb : p b) (hqa : q a) (hqb : q b) (h : ∀ x, a < x → x < b → (p x ↔ q x)) :
    mu 𝕜 (⟨a, hpa⟩ : Subtype p) ⟨b, hpb⟩ = mu 𝕜 (⟨a, hqa⟩ : Subtype q) ⟨b, hqb⟩ := by
  classical
  -- Both values are that of the Möbius function of the intersection of the two subsets.
  let f : {x : Subtype p // q x} ↪o Subtype q :=
    { toFun x := ⟨x, x.property⟩
      inj' _ _ hxy := Subtype.ext (Subtype.ext (Subtype.mk_eq_mk.1 hxy))
      map_rel_iff' := Iff.rfl }
  exact ((OrderEmbedding.subtype fun x : Subtype p ↦ q x).mu_map_of_forall_mem_range
    (a := ⟨⟨a, hpa⟩, hqa⟩) (b := ⟨⟨b, hpb⟩, hqb⟩)
    fun x hax hxb ↦ ⟨⟨x, (h x hax hxb).1 x.property⟩, rfl⟩).trans
      (f.mu_map_of_forall_mem_range
        fun x hax hxb ↦ ⟨⟨⟨x, (h x hax hxb).2 x.property⟩, x.property⟩, rfl⟩).symm

end TauCeti

namespace IncidenceAlgebra

section MapMu

variable {𝕜 𝕝 α F : Type*} [AddCommGroup 𝕜] [One 𝕜] [AddCommGroup 𝕝] [One 𝕝]
  [Preorder α] [LocallyFiniteOrder α] [DecidableEq α] [FunLike F 𝕜 𝕝] [AddMonoidHomClass F 𝕜 𝕝]

/-- An additive map preserving `1` carries the Möbius function with coefficients in `𝕜` to the
Möbius function with coefficients in `𝕝`. -/
@[simp]
theorem map_mu (f : F) (hf : f 1 = 1) (a b : α) : f (mu 𝕜 a b) = mu 𝕝 a b := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rw [mu_apply, mu_apply (𝕜 := 𝕝)]
    split_ifs
    · exact hf
    rw [map_neg, map_sum]
    refine congrArg _ <| sum_congr rfl fun x hx => ?_
    obtain ⟨hax, hxb⟩ := mem_Ico.1 hx
    exact ih _ (hn ▸ card_Icc_lt_card_Icc_right (hax.trans hxb.le) le_rfl hxb) x rfl

end MapMu

/-- The Möbius function of the order dual reverses the arguments. This is Mathlib's
`IncidenceAlgebra.mu_toDual` for coefficients in an additive commutative group with a distinguished
`1` instead of a ring. -/
@[simp]
theorem mu_toDual_toDual {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] (a b : α) :
    mu 𝕜 (OrderDual.toDual a) (OrderDual.toDual b) = mu 𝕜 b a := by
  rw [← map_mu (zmultiplesHom 𝕜 1) (by simp), mu_toDual, map_mu _ (by simp)]

/-- The Möbius function of a locally finite preorder takes value `-1` on a cover. -/
@[simp]
theorem mu_eq_neg_one_of_covBy {α : Type*} (𝕜 : Type*) [AddCommGroup 𝕜] [One 𝕜]
    [Preorder α] [LocallyFiniteOrder α] [DecidableEq α] {a b : α} (h : a ⋖ b) :
    mu 𝕜 a b = -1 := by
  rw [mu_eq_neg_sum_Ico_of_ne h.lt.ne, sum_eq_single a]
  · simp
  · intro x hx hxa
    obtain ⟨hax, hxb⟩ := mem_Ico.mp hx
    -- Distinct points equivalent to the lower endpoint have Möbius value zero.
    have hxa' : x ≤ a := by
      by_contra hn
      exact h.2 (lt_of_le_not_ge hax hn) hxb
    rw [mu_eq_neg_sum_Ico_of_ne hxa.symm, Ico_eq_empty_of_le hxa', sum_empty, neg_zero]
  · exact fun ha ↦ (ha (mem_Ico.mpr ⟨le_rfl, h.lt⟩)).elim

/-- The sums over the intervals with least element `a` determine the Möbius function: if `a ≤ b`
and `∑_{y ∈ [a, x]} g y` is `1` for `x = a` and `0` for every other `x ∈ [a, b]`, then
`μ(a, b) = g b`. Mathlib's `IncidenceAlgebra.sum_Icc_mu_right` says that `g = μ(a, ·)` has these
sums. -/
theorem mu_eq_of_sum_Icc_eq {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] {a b : α} {g : α → 𝕜} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x ≤ b → ∑ y ∈ Icc a x, g y = if a = x then 1 else 0) :
    mu 𝕜 a b = g b := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    have hb := hg b hab le_rfl
    rcases eq_or_ne a b with rfl | hne
    · simpa using hb.symm
    · rw [Icc_eq_cons_Ico hab, sum_cons, ite_eq_right hne] at hb
      rw [mu_eq_neg_sum_Ico_of_ne hne, eq_neg_of_add_eq_zero_left hb]
      refine congrArg Neg.neg (sum_congr rfl fun y hy => ?_)
      obtain ⟨hay, hyb⟩ := mem_Ico.1 hy
      exact ih _ (hn ▸ card_Icc_lt_card_Icc_right hab le_rfl hyb) hay
        (fun x hax hxy => hg x hax (hxy.trans hyb.le)) rfl

section Converse

variable {𝕜 α : Type*} [NonAssocRing 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
  [LocallyFiniteOrderBot α] [DecidableEq α]

/-- *Converse Möbius inversion*: the lower sums of the Möbius transform
`y ↦ ∑_{z ≤ y} μ(z, y) g z` of `g` recover `g`, `∑_{y ≤ x} ∑_{z ≤ y} μ(z, y) g z = g x`. -/
theorem sum_Iic_sum_Iic_mu_mul (g : α → 𝕜) (x : α) :
    ∑ y ∈ Iic x, ∑ z ∈ Iic y, mu 𝕜 z y * g z = g x := by
  rw [sum_comm' (t' := Iic x) (s' := fun z => Icc z x) fun y z => by
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩]
  simp [← sum_mul, sum_Icc_mu_right]

end Converse

section Weisner

variable {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [SemilatticeSup α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- *Weisner's theorem*: in a locally finite join-semilattice, for an interval `[c, d]` and every
`a` with `¬a ≤ c`, the Möbius function `μ(c, x)` sums to zero over the `x ∈ [c, d]` with
`x ⊔ a = d`. In a finite lattice with `c = ⊥` and `d = ⊤` the hypothesis reads `a ≠ ⊥`. -/
theorem sum_filter_sup_eq_mu_eq_zero {a c d : α} (ha : ¬a ≤ c) :
    ∑ x ∈ Icc c d with x ⊔ a = d, mu 𝕜 c x = 0 := by
  -- It suffices to work over `ℤ`, since `n ↦ n • 1` carries `μ` over `ℤ` to `μ` over `𝕜`.
  suffices h : ∑ x ∈ Icc c d with x ⊔ a = d, mu ℤ c x = 0 by
    simpa using congrArg (zmultiplesHom 𝕜 1) h
  -- Detect `x ⊔ a = d` by `∑_{x ⊔ a ≤ y ≤ d} μ(y, d)`, then exchange the two sums: the inner sum
  -- `∑_{c ≤ x ≤ y} μ(c, x)` vanishes for every `y ≥ c ⊔ a`, since such `y` is not `c`.
  calc ∑ x ∈ Icc c d with x ⊔ a = d, mu ℤ c x
      = ∑ x ∈ Icc c d, ∑ y ∈ Icc (x ⊔ a) d, mu ℤ c x * mu ℤ y d := by
        simp [sum_filter, ← mul_sum, sum_Icc_mu_left]
    _ = ∑ y ∈ Icc (c ⊔ a) d, ∑ x ∈ Icc c y, mu ℤ c x * mu ℤ y d := sum_comm' fun x y => by
        simp only [mem_Icc, sup_le_iff]
        exact ⟨fun ⟨⟨hcx, _⟩, ⟨hxy, hay⟩, hyd⟩ => ⟨⟨hcx, hxy⟩, ⟨hcx.trans hxy, hay⟩, hyd⟩,
          fun ⟨⟨hcx, hxy⟩, ⟨_, hay⟩, hyd⟩ => ⟨⟨hcx, hxy.trans hyd⟩, ⟨hxy, hay⟩, hyd⟩⟩
    _ = 0 := sum_eq_zero fun y hy => by
        have hcy : c ≠ y := fun h => ha ((le_sup_right.trans (mem_Icc.1 hy).1).trans_eq h.symm)
        simp [← sum_mul, sum_Icc_mu_right, hcy]

end Weisner

end IncidenceAlgebra

namespace TauCeti

variable {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [SemilatticeSup α] [OrderBot α]
  [LocallyFiniteOrder α] [DecidableEq α]

/-- *P. Hall's theorem*: in a locally finite join-semilattice with a bottom element, if the Möbius
value `μ(⊥, x)` is nonzero, then `x` is the supremum of a finite set of atoms. In particular
`μ(⊥, x) = 0` when the atoms below `x` have a join strictly below `x`. -/
theorem exists_finset_isAtom_sup_eq_of_mu_ne_zero {x : α} (h : mu 𝕜 ⊥ x ≠ 0) :
    ∃ s : Finset α, (∀ a ∈ s, IsAtom a) ∧ s.sup id = x := by
  classical
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  -- Take for `s` all the atoms below `x`, with supremum `a ≤ x`; suppose `a < x`.
  let s : Finset α := {a ∈ Iic x | IsAtom a}
  have hs_le : s.sup id ≤ x := Finset.sup_le fun a ha => mem_Iic.1 (mem_filter.1 ha).1
  refine ⟨s, fun a ha => (mem_filter.1 ha).2, ?_⟩
  by_contra hne
  have hlt : s.sup id < x := lt_of_le_of_ne hs_le hne
  -- Some atom lies below `x ≠ ⊥`, so `a ≠ ⊥` and Weisner's theorem applies to `a`.
  obtain ⟨b, hb, hbx⟩ := (eq_bot_or_exists_atom_le x).resolve_left (bot_le.trans_lt hlt).ne'
  have hb_mem : b ∈ s := mem_filter.2 ⟨mem_Iic.2 hbx, hb⟩
  have ha : ¬s.sup id ≤ ⊥ := fun h' => hb.1 (le_bot_iff.1 ((le_sup (f := id) hb_mem).trans h'))
  have hW := sum_filter_sup_eq_mu_eq_zero (𝕜 := 𝕜) (d := x) ha
  refine h ?_
  rwa [sum_eq_single_of_mem x (by simp [hs_le]) fun y hy hyx => ?_] at hW
  -- A term `y < x` with `μ(⊥, y) ≠ 0` is a join of atoms below `x`, so `y ≤ a` and `x = a`.
  obtain ⟨⟨-, hyx'⟩, hya⟩ := by simpa only [mem_filter, mem_Icc] using hy
  by_contra hy0
  obtain ⟨t, ht, rfl⟩ := ih _ (lt_of_le_of_ne hyx' hyx) hy0
  have hts : t.sup id ≤ s.sup id := Finset.sup_le fun a ha =>
    le_sup (f := id) (mem_filter.2 ⟨mem_Iic.2 ((le_sup (f := id) ha).trans hyx'), ht a ha⟩)
  exact hlt.ne (by rw [← hya, sup_eq_right.2 hts])

end TauCeti

namespace IncidenceAlgebra

variable {𝕜 L : Type*} [AddCommGroup 𝕜] [One 𝕜]

section SemilatticeSup

variable [SemilatticeSup L] [LocallyFiniteOrder L] [DecidableEq L]

/-- If the Möbius value `μ(s, t)` is nonzero, then each `u ≥ s` that lies above every atom of the
interval `[s, t]` (each `a` with `s ⋖ a ≤ t`) also lies above `t`. -/
theorem le_of_mu_ne_zero_of_forall_covBy_le {s u t : L} (h : mu 𝕜 s t ≠ 0) (hsu : s ≤ u)
    (hu : ∀ a, s ⋖ a → a ≤ t → a ≤ u) : t ≤ u := by
  classical
  have hst : s ≤ t := by
    by_contra hst
    exact h (apply_eq_zero_of_not_le hst _)
  have : Fact (s ≤ t) := ⟨hst⟩
  -- Apply P. Hall's theorem to the top element `t` of the interval `[s, t]`, with bottom `s`.
  have h' : mu 𝕜 (⊥ : Set.Icc s t) ⊤ ≠ 0 := by
    rwa [mu_subtype, Set.Icc.coe_bot, Set.Icc.coe_top]
  obtain ⟨A, hA, hAt⟩ := TauCeti.exists_finset_isAtom_sup_eq_of_mu_ne_zero h'
  -- An atom of `[s, t]` covers `s` in `L`, so it lies below `u`.
  have hle : ∀ a ∈ A, (a : L) ≤ u := fun a ha =>
    hu a (Set.Icc.isAtom_iff.1 (hA a ha)) a.property.2
  have hsup : ((A.sup id : Set.Icc s t) : L) ≤ u :=
    Finset.sup_induction (p := fun x : Set.Icc s t => (x : L) ≤ u)
      (by rwa [Set.Icc.coe_bot]) (fun x hx y hy => by rw [Set.Icc.coe_sup]; exact sup_le hx hy)
      hle
  rwa [hAt, Set.Icc.coe_top] at hsup

/-- *Vanishing of the Möbius function*: if some `u` with `s ≤ u < t` lies above every atom of the
interval `[s, t]` (each `a` with `s ⋖ a ≤ t`), that is, if `t` is not the join of the atoms of
`[s, t]`, then `μ(s, t) = 0`. -/
theorem mu_eq_zero_of_forall_covBy_le {s u t : L} (hsu : s ≤ u) (hut : u < t)
    (hu : ∀ a, s ⋖ a → a ≤ t → a ≤ u) : mu 𝕜 s t = 0 := by
  by_contra h
  exact hut.not_ge (le_of_mu_ne_zero_of_forall_covBy_le h hsu hu)

end SemilatticeSup

section SemilatticeInf

variable [SemilatticeInf L] [LocallyFiniteOrder L] [DecidableEq L]

/-- *Vanishing of the Möbius function*, dual form: if some `u` with `s < u ≤ t` lies below every
coatom of the interval `[s, t]` (each `c` with `s ≤ c ⋖ t`), that is, if `s` is not the meet of `t`
and the coatoms of `[s, t]`, then `μ(s, t) = 0`. -/
theorem mu_eq_zero_of_forall_le_covBy {s u t : L} (hsu : s < u) (hut : u ≤ t)
    (hu : ∀ c, s ≤ c → c ⋖ t → u ≤ c) : mu 𝕜 s t = 0 := by
  rw [← mu_toDual_toDual]
  exact mu_eq_zero_of_forall_covBy_le (OrderDual.toDual_le_toDual.2 hut)
    (OrderDual.toDual_lt_toDual.2 hsu) fun c htc hcs =>
      OrderDual.le_toDual.2 (hu _ (OrderDual.le_toDual.1 hcs) htc.ofDual)

/-- If the meet of the coatoms of a finite bounded meet-semilattice is not `⊥`, then
`μ(⊥, ⊤) = 0`. -/
theorem mu_bot_top_eq_zero_of_inf_coatoms_ne_bot [BoundedOrder L] [Fintype L]
    [DecidablePred (IsCoatom (α := L))] (h : ({c | IsCoatom c} : Finset L).inf id ≠ ⊥) :
    mu 𝕜 (⊥ : L) ⊤ = 0 :=
  mu_eq_zero_of_forall_le_covBy (bot_lt_iff_ne_bot.2 h) le_top fun _ _ hc =>
    inf_le (f := id) (mem_filter.2 ⟨mem_univ _, covBy_top_iff.1 hc⟩)

end SemilatticeInf

/-- In a locally finite linear order, the Möbius value `μ(s, t)` vanishes when some `x` lies
strictly between `s` and `t`. -/
theorem mu_eq_zero_of_lt_of_lt [LinearOrder L] [LocallyFiniteOrder L] {s x t : L} (hsx : s < x)
    (hxt : x < t) : mu 𝕜 s t = 0 :=
  -- The only atom `a` of `[s, t]` lies below `x`, since `x < a` contradicts `s ⋖ a`.
  mu_eq_zero_of_forall_covBy_le hsx.le hxt fun _ hsa _ => not_lt.1 fun hxa => hsa.2 hsx hxa

/-- *The Möbius function of a chain*: in a locally finite linear order, `μ(s, t)` is `1` if `s = t`,
`-1` if `t` covers `s`, and `0` otherwise. -/
theorem mu_linearOrder [LinearOrder L] [LocallyFiniteOrder L] (s t : L) [Decidable (s ⋖ t)] :
    mu 𝕜 s t = if s = t then 1 else if s ⋖ t then -1 else 0 := by
  split_ifs with hst hcov
  · rw [hst, mu_self]
  · exact mu_eq_neg_one_of_covBy 𝕜 hcov
  · by_cases hle : s ≤ t
    · obtain ⟨x, hsx, hxt⟩ := (lt_of_le_of_ne hle hst).exists_lt_lt hcov
      exact mu_eq_zero_of_lt_of_lt hsx hxt
    · exact apply_eq_zero_of_not_le hle _

end IncidenceAlgebra
