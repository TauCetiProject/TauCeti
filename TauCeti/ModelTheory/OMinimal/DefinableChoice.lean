/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import TauCeti.ModelTheory.OMinimal.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.ModelTheory.OMinimal.OrderedGroup
import TauCeti.ModelTheory.OMinimal.Topology

/-!
# Definable choice

Let `R` be a linearly ordered abelian group with an o-minimal structure in which the graph
`{x ∈ R³ | x 2 = x 0 + x 1}` of addition is definable. Then every definable family of nonempty sets
has a definable choice function. Definable sections of definable maps and definable sets of
representatives for definable equivalence relations follow, so that quotients by definable
equivalence relations can be represented by definable sets.

A nonempty definable subset `A` of `R` contains one of finitely many points that are computed from
its frontier by addition and halving, and the choice function takes the least of these. Its value
thus depends only on `A`, which is what makes it constant on the classes of an equivalence relation.
Several variables are chosen one after the other.

## Main results

* `TauCeti.OMinimalStructure.exists_definableMapOn_section`: definable choice.
* `TauCeti.OMinimalStructure.DefinableMapOn.exists_rightInvOn`: a definable map has a definable
  section over its image.
* `TauCeti.OMinimalStructure.exists_definable_transversal`: a definable equivalence relation has a
  definable set of representatives.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 6, §1.
-/

public section

open Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {S : OMinimalStructure R} {m n : ℕ}

section Candidates

variable [TopologicalSpace R]

/-- The candidates for the choice of an element of `A`: the elements `t` of `A` with
`2 • t = p + q`, `t = p + c` or `t = p - c`, where `p` and `q` are `0` or frontier points of `A`. -/
private def candidates (c : R) (A : Set R) : Set R :=
  {t ∈ A | ∃ p ∈ insert 0 (frontier A), ∃ q ∈ insert 0 (frontier A),
    2 • t = p + q ∨ t = p + c ∨ t + c = p}

variable [OrderTopology R] {A : Set R} {c : R}

/-- A definable set has finitely many candidates, since its frontier is finite. -/
private theorem finite_candidates (hA : S.Definable 1 {x | x 0 ∈ A}) :
    (candidates c A).Finite := by
  have hfin : (insert 0 (frontier A)).Finite := hA.finite_frontier.insert 0
  refine (hfin.biUnion fun p _ => hfin.biUnion fun q _ =>
    (((finite_singleton (p + q)).preimage (f := (2 • · : R → R)) ?_).union
      (finite_singleton (p + c))).union (finite_singleton (p - c))).subset ?_
  · exact (nsmul_right_injective two_ne_zero).injOn
  · rintro t ⟨-, p, hp, q, hq, h⟩
    simp only [mem_iUnion]
    exact ⟨p, hp, q, hq, by simpa [eq_sub_iff_add_eq, or_assoc, or_comm, or_left_comm] using h⟩

/-- A nonempty definable set `A` has a candidate. If `A` contains none of its frontier points, take
`a ∈ A` and the frontier points `p < a < q` nearest to `a`: the midpoint of `p` and `q` lies in `A`,
as do `p + c` if there is no `q`, `q - c` if there is no `p`, and `0` if there is neither. -/
private theorem nonempty_candidates (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hc : 0 < c)
    (hA : S.Definable 1 {x | x 0 ∈ A}) (hne : A.Nonempty) : (candidates c A).Nonempty := by
  have := denselyOrdered_of_definable_add hadd
  obtain ⟨a, ha⟩ := hne
  by_cases hfr : (A ∩ frontier A).Nonempty
  · obtain ⟨p, hpA, hp⟩ := hfr
    exact ⟨p, hpA, p, .inr hp, p, .inr hp, .inl (two_nsmul _)⟩
  -- A point `t` lies in `A` if no frontier point lies between `a` and `t`.
  have hmem {t : R} (h : ∀ u ∈ frontier A, u < a → u < t) (h' : ∀ u ∈ frontier A, a < u → t < u) :
      t ∈ A := by
    refine (hA.subset_or_disjoint_of_disjoint_frontier (I := uIcc a t) ordConnected_uIcc
      (disjoint_left.2 fun u hu hut => ?_)).resolve_right
        (not_disjoint_iff.2 ⟨a, left_mem_uIcc, ha⟩) right_mem_uIcc
    obtain hua | rfl | hau := lt_trichotomy u a
    · exact (lt_min hua (h u hu hua)).not_ge hut.1
    · exact hfr ⟨u, ha, hu⟩
    · exact (max_lt hau (h' u hu hau)).not_ge hut.2
  have hfin := hA.finite_frontier
  obtain hl | hl := {p ∈ frontier A | p < a}.eq_empty_or_nonempty <;>
    obtain hu | hu := {q ∈ frontier A | a < q}.eq_empty_or_nonempty
  · exact ⟨0, hmem (fun u hu h => (eq_empty_iff_forall_notMem.1 hl u ⟨hu, h⟩).elim)
      fun u hu' h => (eq_empty_iff_forall_notMem.1 hu u ⟨hu', h⟩).elim,
      0, mem_insert _ _, 0, mem_insert _ _, .inl (by simp)⟩
  · obtain ⟨q, ⟨hq, -⟩, hqmin⟩ := exists_min_image _ id (hfin.subset (sep_subset _ _)) hu
    exact ⟨q - c, hmem (fun u hu h => (eq_empty_iff_forall_notMem.1 hl u ⟨hu, h⟩).elim)
      fun u hu h => (sub_lt_self q hc).trans_le (hqmin u ⟨hu, h⟩),
      q, .inr hq, q, .inr hq, .inr (.inr (sub_add_cancel q c))⟩
  · obtain ⟨p, ⟨hp, -⟩, hpmax⟩ := exists_max_image _ id (hfin.subset (sep_subset _ _)) hl
    exact ⟨p + c, hmem (fun u hu h => (hpmax u ⟨hu, h⟩).trans_lt (lt_add_of_pos_right p hc))
      fun u hu' h => (eq_empty_iff_forall_notMem.1 hu u ⟨hu', h⟩).elim,
      p, .inr hp, p, .inr hp, .inr (.inl rfl)⟩
  · obtain ⟨p, ⟨hp, hpa⟩, hpmax⟩ := exists_max_image _ id (hfin.subset (sep_subset _ _)) hl
    obtain ⟨q, ⟨hq, haq⟩, hqmin⟩ := exists_min_image _ id (hfin.subset (sep_subset _ _)) hu
    obtain ⟨t, ht⟩ := exists_nsmul_eq_of_definable_add hadd two_ne_zero (p + q)
    obtain ⟨hpt, htq⟩ := mem_Ioo_of_two_nsmul_eq_add (hpa.trans haq) ht
    exact ⟨t, hmem (fun u hu h => (hpmax u ⟨hu, h⟩).trans_lt hpt)
      fun u hu h => htq.trans_le (hqmin u ⟨hu, h⟩),
      p, .inr hp, q, .inr hq, .inl ht⟩

omit [IsOrderedAddMonoid R] in
/-- The candidates in the vertical fibres of a definable set form a definable set. -/
private theorem Definable.setOf_mem_candidates {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (c : R) :
    S.Definable (n + 1)
      {z | z 0 ∈ candidates c {t : R | (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∈ s}} := by
  have hG : S.Definable (n + 1) {z | z 0 ∈ insert 0
      (frontier {t : R | (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∈ s})} :=
    (S.definable_setOf_eq_const 0 0).union hs.setOf_mem_frontier_fiber
  -- The points `t`, `p`, `q` are placed in coordinates `2`, `1`, `0`, written with `Fin.succ` so
  -- that `Fin.cons_succ` evaluates them.
  have ht := definableFunOn_apply (S.definable_univ (n + 1 + 1 + 1)) (Fin.succ (Fin.succ 0))
  have hp := definableFunOn_apply (S.definable_univ (n + 1 + 1 + 1)) (Fin.succ 0)
  have hq := definableFunOn_apply (S.definable_univ (n + 1 + 1 + 1)) 0
  have hconst := definableFunOn_const (S.definable_univ (n + 1 + 1 + 1)) c
  have h := hs.inter ((((hG.setOf_cons_comp_mem (Fin.succ 0) fun j => j.succ.succ.succ).inter
    ((hG.setOf_cons_comp_mem 0 fun j => j.succ.succ.succ).inter
      (((ht.nsmul hadd 2).definable_inter_setOf_eq (hp.add hadd hq)).union
        ((ht.definable_inter_setOf_eq (hp.add hadd hconst)).union
          ((ht.add hadd hconst).definable_inter_setOf_eq hp))))).exists_cons).exists_cons)
  convert h using 1
  ext z
  obtain ⟨t, x, rfl⟩ : ∃ t x, z = Fin.cons t x := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
  simp only [candidates, mem_ofPred_eq, mem_inter_iff, mem_union, mem_univ, true_and,
    Function.comp_def, Fin.tail_def, Fin.cons_zero, Fin.cons_succ, exists_and_left]

end Candidates

/-- Definable choice in one variable: the vertical fibres of a definable set, where they are
nonempty, have a definable section whose value depends only on the fibre. -/
private theorem Definable.exists_definableFunOn_cons_mem {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) :
    ∃ f : (Fin n → R) → R, S.DefinableFunOn f univ ∧
      (∀ x, (∃ t, (Fin.cons t x : Fin (n + 1) → R) ∈ s) →
        (Fin.cons (f x) x : Fin (n + 1) → R) ∈ s) ∧
      ∀ x x', (∃ t, (Fin.cons t x : Fin (n + 1) → R) ∈ s) →
        {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} =
          {t : R | (Fin.cons t x' : Fin (n + 1) → R) ∈ s} → f x = f x' := by
  let _ : TopologicalSpace R := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ => 0, definableFunOn_const (S.definable_univ n) 0,
      fun x ⟨t, ht⟩ => Subsingleton.elim t 0 ▸ ht, fun _ _ _ _ => rfl⟩
  obtain ⟨c, hc⟩ := exists_gt (0 : R)
  obtain ⟨f, hf, hmin⟩ := (hs.setOf_mem_candidates hadd c).exists_isLeast_fiber
  have key (x : Fin n → R) (hx : ∃ t, (Fin.cons t x : Fin (n + 1) → R) ∈ s) :
      IsLeast (candidates c {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}) (f x) := by
    have hsx : S.Definable 1 {y | y 0 ∈ {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}} :=
      hs.setOf_cons_mem x
    obtain ⟨t, ht, htmin⟩ := exists_min_image _ id (finite_candidates (c := c) hsx)
      (nonempty_candidates hadd hc hsx hx)
    simpa using hmin x ⟨t, by simpa using ⟨ht, htmin⟩⟩
  refine ⟨f, hf, fun x hx => (key x hx).1.1, fun x x' hx h => (key x hx).unique ?_⟩
  have hx' : {t : R | (Fin.cons t x' : Fin (n + 1) → R) ∈ s}.Nonempty := h ▸ hx
  exact h ▸ key x' hx'

/-- **Definable choice** (van den Dries, Chapter 6, (1.2)). In an ordered abelian group with an
o-minimal structure in which addition is definable, the fibres `{y | Fin.append x y ∈ A}` of a
definable set `A` have a definable section `f`. The map `f` is definable on the whole space, hence
(`DefinableMapOn.mono`) on the projection `{x | ∃ y, Fin.append x y ∈ A}`, and over the projection
its value depends only on the fibre. -/
theorem exists_definableMapOn_section (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {A : Set (Fin (m + n) → R)} (hA : S.Definable (m + n) A) :
    ∃ f : (Fin m → R) → Fin n → R, S.DefinableMapOn f univ ∧
      (∀ x, (∃ y, Fin.append x y ∈ A) → Fin.append x (f x) ∈ A) ∧
      ∀ x x', (∃ y, Fin.append x y ∈ A) →
        {y : Fin n → R | Fin.append x y ∈ A} = {y | Fin.append x' y ∈ A} → f x = f x' := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, definableMapOn_const (S.definable_univ m) 0,
      fun x ⟨y, hy⟩ => Subsingleton.elim y 0 ▸ hy, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    -- Choose the first `n` coordinates in the projection of `A`, then the last one.
    let s : Set (Fin (m + n + 1) → R) := (· ∘ finRotate (m + n + 1)) ⁻¹' A
    have hs : S.Definable (m + n + 1) s := hA.preimage_comp _
    have hsA {x : Fin m → R} {y : Fin n → R} {t : R} :
        (Fin.cons t (Fin.append x y) : Fin (m + n + 1) → R) ∈ s ↔
          Fin.append x (Fin.snoc y t : Fin (n + 1) → R) ∈ A := by
      rw [Fin.append_snoc, Fin.snoc_eq_cons_rotate]
      exact mem_preimage
    have hex {x : Fin m → R} : (∃ y, Fin.append x y ∈ A) ↔
        ∃ y : Fin n → R, ∃ t : R, (Fin.cons t (Fin.append x y) : Fin (m + n + 1) → R) ∈ s := by
      simp only [hsA]
      exact ⟨fun ⟨y, hy⟩ => ⟨Fin.init y, y (Fin.last n), by rwa [Fin.snoc_init_self]⟩,
        fun ⟨y, t, h⟩ => ⟨_, h⟩⟩
    obtain ⟨g, hg, hgs, hgext⟩ := ih (Definable.exists_cons (p := (· ∈ s)) hs)
    obtain ⟨h, hh, hhs, hhext⟩ := hs.exists_definableFunOn_cons_mem hadd
    refine ⟨fun x => Fin.snoc (g x) (h (Fin.append x (g x))), ?_, fun x hx =>
      hsA.1 (hhs _ (hgs x (hex.1 hx))), fun x x' hx hxx' => ?_⟩
    · have hlast : S.DefinableFunOn (fun x => h (Fin.append x (g x))) univ :=
        hh.comp ((definableMapOn_precomp (S.definable_univ m) id).append hg) (mapsTo_univ _ _)
      simpa only [Fin.append_right_eq_snoc] using hg.append (definableFunOn_def.1 hlast)
    · have hfib (y : Fin n → R) (t : R) :
          (Fin.cons t (Fin.append x y) : Fin (m + n + 1) → R) ∈ s ↔
            (Fin.cons t (Fin.append x' y) : Fin (m + n + 1) → R) ∈ s :=
        hsA.trans <| (Set.ext_iff.1 hxx' _).trans hsA.symm
      have hgg : g x = g x' := hgext x x' (hex.1 hx) (by simp only [mem_ofPred_eq, hfib])
      beta_reduce
      rw [← hgg, hhext _ (Fin.append x' (g x)) (hgs x (hex.1 hx)) (by simp only [hfib])]

/-- A map `f` definable on `A` has a definable section over its image: a definable map `g` with
`g y ∈ A` and `f (g y) = y` for all `y ∈ f '' A`. -/
theorem DefinableMapOn.exists_rightInvOn (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {f : (Fin m → R) → Fin n → R} {A : Set (Fin m → R)} (hf : S.DefinableMapOn f A) :
    ∃ g : (Fin n → R) → Fin m → R, S.DefinableMapOn g univ ∧ MapsTo g (f '' A) A ∧
      RightInvOn g f (f '' A) := by
  obtain ⟨g, hg, hgA, -⟩ := exists_definableMapOn_section hadd
    (hf.definable_graph.preimage_comp (Fin.append (Fin.natAdd n) (Fin.castAdd m)))
  have key (y) (hy : y ∈ f '' A) : g y ∈ A ∧ f (g y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    have happ (y : Fin n → R) (z : Fin m → R) :
        Fin.append y z ∘ Fin.append (Fin.natAdd n) (Fin.castAdd m) = Fin.append z y := by
      rw [Fin.comp_append]
      congr 1 <;> ext i <;> simp
    obtain ⟨x', hx', h⟩ := hgA (f x) ⟨x, x, hx, (happ _ _).symm⟩
    obtain ⟨rfl, h₂⟩ : x' = g (f x) ∧ f x' = f x := Prod.ext_iff.1 <|
      (Fin.appendEquiv m n).injective (a₁ := (x', f x')) (a₂ := (g (f x), f x)) (h.trans (happ _ _))
    exact ⟨hx', h₂⟩
  exact ⟨g, hg, fun y hy => (key y hy).1, fun y hy => (key y hy).2⟩

/-- A definable equivalence relation `r` on a set `X ⊆ Rⁿ` has a definable set of representatives,
which meets each class in exactly one point. Definability of `r` means that its graph
`{Fin.append x y | r x y}` is definable; then `X` is definable too. -/
theorem exists_definable_transversal (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {X : Set (Fin n → R)} (r : Setoid X)
    (hr : S.Definable (n + n)
      ((fun p : X × X => Fin.append (p.1 : Fin n → R) p.2) '' {p | r p.1 p.2})) :
    ∃ D ⊆ X, S.Definable n D ∧ ∀ x : X, ∃! y : X, (y : Fin n → R) ∈ D ∧ r x y := by
  have hmem {x y : Fin n → R} : Fin.append x y ∈
      (fun p : X × X => Fin.append (p.1 : Fin n → R) p.2) '' {p | r p.1 p.2} ↔
      ∃ (hx : x ∈ X) (hy : y ∈ X), r ⟨x, hx⟩ ⟨y, hy⟩ := by
    constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 <|
        (Fin.appendEquiv n n).injective (a₁ := (a, b)) (a₂ := (x, y)) h
      exact ⟨ha, hb, hab⟩
    · rintro ⟨hx, hy, h⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩
  obtain ⟨f, hf, hfr, hext⟩ := exists_definableMapOn_section hadd hr
  have hf' (x : X) : ∃ hx : f x ∈ X, r x ⟨f x, hx⟩ := by
    obtain ⟨_, h⟩ := hmem.1 (hfr x ⟨x, hmem.2 ⟨x.property, x.property, r.refl x⟩⟩)
    exact h
  have hclass {x y : X} (h : r x y) : f x = f y :=
    hext x y ⟨x, hmem.2 ⟨x.property, x.property, r.refl x⟩⟩ <| Set.ext fun z =>
      ⟨fun hz => let ⟨_, hz, hxz⟩ := hmem.1 hz
        hmem.2 ⟨y.property, hz, r.trans (r.symm h) hxz⟩,
      fun hz => let ⟨_, hz, hyz⟩ := hmem.1 hz
        hmem.2 ⟨x.property, hz, r.trans h hyz⟩⟩
  refine ⟨X ∩ {x | f x = x}, inter_subset_left, ?_, fun x => ?_⟩
  · convert (hr.preimage_comp (Fin.append id id)).inter (Definable.iInter fun i =>
      (hf.definableFunOn_apply i).definable_inter_setOf_eq
        (definableFunOn_apply (S.definable_univ n) i)) using 1
    ext x
    have hx : x ∈ X ↔ Fin.append x x ∈ (fun p : X × X => Fin.append (p.1 : Fin n → R) p.2) ''
        {p | r p.1 p.2} := Iff.trans ⟨fun hx => ⟨hx, hx, r.refl _⟩, fun ⟨hx, _⟩ => hx⟩ hmem.symm
    simp only [mem_inter_iff, hx, mem_preimage, Fin.comp_append, Function.comp_id, mem_iInter,
      mem_univ, true_and, mem_ofPred_eq, funext_iff]
  · obtain ⟨hx, hrx⟩ := hf' x
    exact ⟨⟨f x, hx⟩, ⟨⟨hx, (hclass hrx).symm⟩, hrx⟩, fun y ⟨⟨_, hy⟩, hxy⟩ =>
      Subtype.ext (hy.symm.trans (hclass hxy).symm)⟩

end TauCeti.OMinimalStructure
