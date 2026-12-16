/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.WeightedDistance.Basic

import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# The invariant behind Dijkstra's method

Let the arrows of an arrow family `Q` carry nonnegative weights `w`, and let `S` be a set of
vertices containing the source `s` whose distances `d x` from `s` are known. Among the arrows
leaving `S`, take an arrow `e` from `u ∈ S` to `v ∉ S` for which `d u + w e` is least. Then
`d u + w e` is the distance from `s` to `v`, and no vertex outside `S` is closer to `s`.

This is the step that lets Dijkstra's method add `v` to the set of vertices whose distance is
known. The reason is that a walk from `s` to a vertex outside `S` leaves `S` for the first time
along some arrow `e'` from `x ∈ S`; the part before `e'` weighs at least `d x`, and the part after
`e'` weighs at least `0`. Nothing about the rest of the arrow family is assumed: neither
finiteness, nor that the vertices of `S` are reachable from `s`. If the least value is attained at
a vertex not reachable from `s`, it is `⊤`, and so is the distance to `v`.

Both hypotheses beyond the minimality of `e` are needed: an arrow of negative weight entering a
vertex of `S` can shorten the route to `v`, and if `s ∉ S` a walk from `s` to `v` need not pass
through `S` at all. The examples in `TauCeti.Examples.Combinatorics.Network.Dijkstra` show both.

## Main statements

* `TauCeti.le_walkWeight_of_forall_le_add` and `TauCeti.IsDist.le_of_forall_le_add`: a lower
  bound for `d x + w e'` over the arrows `e'` leaving `S` is a lower bound for the weights of the
  walks from `s` to vertices outside `S`, and for their distances.
* `TauCeti.isDist_add_of_min_leaving`: `d u + w e` is the distance from `s` to `v`.
* `TauCeti.isDist_eq_add_of_min_leaving`: if `d v` is the distance from `s` to `v`, then
  `d v = d u + w e`.

## References

* [Dijkstra1959] E. W. Dijkstra, *A note on two problems in connexion with graphs*, Numerische
  Mathematik 1 (1959), 269–271.
* [Schrijver2017] A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes,
  CWI/UvA, version of March 23, 2017, proof of Theorem 1.3, p. 6.
* [Erickson2019] J. Erickson, *Algorithms*, first edition, 2019, Theorem 8.5, p. 287.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {R : Type*} [AddMonoid R] {s : V} {S : Set V}

section Preorder

variable [Preorder R] [AddLeftMono R] [AddRightMono R] {w : Assignment Q R} {d : V → WithTop R}
  {m : WithTop R}

/-- Let the arrow weights be nonnegative, let `S` contain `s`, let `d x` be the distance from `s`
to every `x ∈ S`, and let `m ≤ d x + w e'` for every arrow `e'` from some `x ∈ S` to some `y ∉ S`.
Then every walk from `s` to a vertex outside `S` weighs at least `m`. -/
theorem le_walkWeight_of_forall_le_add (hw : ∀ ⦃x y : V⦄ (e : Q x y), 0 ≤ w e) (hs : s ∈ S)
    (hd : ∀ x ∈ S, IsDist w s x (d x))
    (hm : ∀ x ∈ S, ∀ y ∉ S, ∀ e' : Q x y, m ≤ d x + (w e' : WithTop R)) {t : V} (ht : t ∉ S)
    (p : ArrowWalk Q s t) : m ≤ ((walkWeight w p : R) : WithTop R) := by
  -- Split `p` at the first arrow `e'` along which it leaves `S`.
  obtain ⟨x, hx, y, hy, e', p₁, p₂, rfl⟩ :=
    @Quiver.Path.exists_mem_notMem_hom_path_path_of_notMem_mem V ⟨Q⟩ s t p S hs ht
  have hp₂ : 0 ≤ walkWeight w p₂ :=
    @Quiver.Path.addWeight_nonneg V ⟨Q⟩ R _ _ _ (fun {_ _} e ↦ w e) (fun e ↦ hw e) y t p₂
  have he' : walkWeight w (@Quiver.Hom.toPath V ⟨Q⟩ x y e') = w e' :=
    @Quiver.Path.addWeight_toPath V ⟨Q⟩ R _ (fun {_ _} e ↦ w e) x y e'
  calc m ≤ d x + (w e' : WithTop R) := hm x hx y hy e'
    _ ≤ ((walkWeight w p₁ + w e' : R) : WithTop R) := by
      rw [WithTop.coe_add]
      exact add_le_add_left ((hd x hx).le_walkWeight p₁) _
    _ ≤ ((walkWeight w p₁ + w e' + walkWeight w p₂ : R) : WithTop R) :=
      WithTop.coe_le_coe.2 (le_add_of_nonneg_right hp₂)
    _ = _ := by
      rw [walkWeight_comp, walkWeight_comp, he', add_assoc]

/-- Under the hypotheses of `TauCeti.le_walkWeight_of_forall_le_add`, the distance from `s` to a
vertex outside `S` is at least `m`. -/
theorem IsDist.le_of_forall_le_add {t : V} {z : WithTop R} (hz : IsDist w s t z)
    (hw : ∀ ⦃x y : V⦄ (e : Q x y), 0 ≤ w e) (hs : s ∈ S) (hd : ∀ x ∈ S, IsDist w s x (d x))
    (hm : ∀ x ∈ S, ∀ y ∉ S, ∀ e' : Q x y, m ≤ d x + (w e' : WithTop R)) (ht : t ∉ S) : m ≤ z := by
  obtain rfl | ⟨p, rfl⟩ := (isDist_def.1 hz).1
  · exact le_top
  · exact le_walkWeight_of_forall_le_add hw hs hd hm ht p

/-- **The invariant behind Dijkstra's method.** Let the arrow weights be nonnegative, let `S`
contain `s`, and let `d x` be the distance from `s` to every `x ∈ S`. If `e` is an arrow from
`u ∈ S` to `v ∉ S` such that `d u + w e ≤ d x + w e'` for every arrow `e'` from some `x ∈ S` to
some `y ∉ S`, then `d u + w e` is the distance from `s` to `v`. No finiteness is assumed.

The classical statement is the step of the proof of [Schrijver2017, Theorem 1.3], for nonnegative
rational lengths, and [Erickson2019, Theorem 8.5]. -/
theorem isDist_add_of_min_leaving (hw : ∀ ⦃x y : V⦄ (e : Q x y), 0 ≤ w e) (hs : s ∈ S)
    (hd : ∀ x ∈ S, IsDist w s x (d x)) {u v : V} (hu : u ∈ S) (hv : v ∉ S) (e : Q u v)
    (hmin : ∀ x ∈ S, ∀ y ∉ S, ∀ e' : Q x y, d u + (w e : WithTop R) ≤ d x + (w e' : WithTop R)) :
    IsDist w s v (d u + (w e : WithTop R)) := by
  refine isDist_def.2 ⟨?_, ?_⟩
  · -- The value is `⊤`, or it is the weight of a shortest walk to `u` followed by `e`.
    induction hdu : d u using WithTop.recTopCoe with
    | top => exact Set.mem_insert_iff.2 (Or.inl (WithTop.top_add _))
    | coe a =>
      obtain ⟨p, -, rfl⟩ := isDist_coe_iff.1 (hdu ▸ hd u hu)
      refine Set.mem_insert_of_mem _ ⟨p.cons e, ?_⟩
      -- The membership goal is a beta-redex `(fun p ↦ ↑(walkWeight w p)) (p.cons e) = _`.
      beta_reduce
      rw [walkWeight_cons, WithTop.coe_add]
  · rintro _ (rfl | ⟨p, rfl⟩)
    · exact le_top
    · exact le_walkWeight_of_forall_le_add hw hs hd hmin hv p

end Preorder

/-- **The invariant behind Dijkstra's method**, as an equation: under the hypotheses of
`TauCeti.isDist_add_of_min_leaving`, if `d v` is the distance from `s` to `v`, then
`d v = d u + w e`. -/
theorem isDist_eq_add_of_min_leaving [PartialOrder R] [AddLeftMono R] [AddRightMono R]
    {w : Assignment Q R} {d : V → WithTop R} (hw : ∀ ⦃x y : V⦄ (e : Q x y), 0 ≤ w e) (hs : s ∈ S)
    (hd : ∀ x ∈ S, IsDist w s x (d x)) {u v : V} (hu : u ∈ S) (hv : v ∉ S) (e : Q u v)
    (hmin : ∀ x ∈ S, ∀ y ∉ S, ∀ e' : Q x y, d u + (w e : WithTop R) ≤ d x + (w e' : WithTop R))
    (hdv : IsDist w s v (d v)) : d v = d u + (w e : WithTop R) :=
  hdv.unique (isDist_add_of_min_leaving hw hs hd hu hv e hmin)

end TauCeti
