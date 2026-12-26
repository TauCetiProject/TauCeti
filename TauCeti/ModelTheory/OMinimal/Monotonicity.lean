/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.OneVariable
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Topology.Order.Monotone.Basic

/-!
# The monotonicity theorem

Let `S` be an o-minimal structure on a dense linear order `R`. A function `f : R → R` that is
definable on `A ⊆ R` is tame: after removing finitely many points, it is continuous and strictly
increasing, strictly decreasing or constant on each order-connected subset of `A`. This is the
one-variable case of the statement that definable functions are piecewise continuous, and the
starting point of cell decomposition.

The part of the theorem that concerns the order is proved for a function `f` from `R` to an
arbitrary linear order such that `f x < f y` is a definable condition on `(x, y)`. In this form it
applies to `toDual ∘ f`, so that the decreasing case follows from the increasing one.

## Main results

* `TauCeti.OMinimalStructure.monotonicity`: the monotonicity theorem.
* `TauCeti.OMinimalStructure.DefinableFunOn.finite_setOf_not_continuousAt`: a function definable on
  `A ⊆ R` is continuous at all but finitely many points of `A`.
* `TauCeti.OMinimalStructure.DefinableFunOn.exists_Ioo_subset_continuousOn`: every nonempty
  open subset of `A` contains an open interval on which a function definable on `A` is continuous
  and monotone or antitone.
* `TauCeti.OMinimalStructure.Definable.exists_finset_strictMonoOn_or_strictAntiOn_or_forall_eq`:
  piecewise monotonicity for functions into a linear order.

## Proof outline

On a small interval a nowhere locally constant `f` is injective, so near each point, on either
side, its values are all larger or all smaller than the value at the point. If the two sides differ
at each point, `f` is locally, hence globally, monotone. The remaining case, in which every point is
a strict local extremum, is impossible: near one end of the interval the values of `f` would jump
down at every point, and near the other end they would jump up. For continuity, the image of an
interval on which `f` is strictly monotone is definable, so all but finitely many of its points are
interior points, and `f` is continuous at each interior point of the interval that it maps to one of
these.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §1.
-/

public section

open Filter OrderDual Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R Y : Type*} [LinearOrder R] [LinearOrder Y] {S : OMinimalStructure R} {f : R → Y}

section Kernel

/-- If `f x < f y` is a definable condition on `(x, y)`, then so is `f (x i) < f (x j)`. -/
private theorem definable_setOf_map_lt_map (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) {n : ℕ}
    (i j : Fin n) : S.Definable n {x | f (x i) < f (x j)} := by
  simpa [preimage] using hf.preimage_comp ![i, j]

/-- If `f x < f y` is a definable condition on `(x, y)`, then so is `f (x i) = f (x j)`. -/
private theorem definable_setOf_map_eq_map (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) {n : ℕ}
    (i j : Fin n) : S.Definable n {x | f (x i) = f (x j)} := by
  convert (definable_setOf_map_lt_map hf i j).compl.inter
    (definable_setOf_map_lt_map hf j i).compl using 1
  ext x
  simp [le_antisymm_iff, and_comm]

/-- The points whose value is larger than the value at `c` form a definable set. -/
private theorem definable_setOf_const_lt_map (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (c : R) :
    S.Definable 1 {x | x 0 ∈ {y | f c < f y}} := by
  simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ] using
    (definable_setOf_map_lt_map hf 0 (Fin.succ 0)).setOf_cons_const c

/-- The points whose value is smaller than the value at `c` form a definable set. -/
private theorem definable_setOf_map_lt_const (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (c : R) :
    S.Definable 1 {x | x 0 ∈ {y | f y < f c}} := by
  simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ] using
    (definable_setOf_map_lt_map hf (Fin.succ 0) 0).setOf_cons_const c

/-- The points with the same value as `c` form a definable set. -/
private theorem definable_setOf_map_eq_const (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (c : R) :
    S.Definable 1 {x | x 0 ∈ {y | f y = f c}} := by
  simpa only [mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ] using
    (definable_setOf_map_eq_map hf (Fin.succ 0) 0).setOf_cons_const c

/-- If `f x < f y` is a definable condition on `(x, y)`, then so is the reversed inequality, which
is the strict inequality between values of `toDual ∘ f`. -/
private theorem definable_setOf_toDual_map_lt (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) :
    S.Definable 2 {x | (toDual ∘ f) (x 0) < (toDual ∘ f) (x 1)} := by
  simpa using definable_setOf_map_lt_map hf 1 0

variable [TopologicalSpace R] [OrderTopology R]

omit [LinearOrder Y] in
/-- If `r (f x) (f y)` is a definable condition on `(x, y)`, then so is the condition that
`r (f (x j)) (f y)` holds for all `y` below and near `x i`. -/
private theorem definable_setOf_eventually_nhdsLT_map {r : Y → Y → Prop}
    (hr : S.Definable 2 {x | r (f (x 0)) (f (x 1))}) {n : ℕ} (i j : Fin n) :
    S.Definable n {x | ∀ᶠ y in 𝓝[<] (x i), r (f (x j)) (f y)} := by
  refine Definable.setOf_eventually_nhdsLT (P := fun x y => r (f (x j)) (f y)) ?_ i
  simpa [preimage, Fin.tail] using hr.preimage_comp ![j.succ, 0]

omit [LinearOrder Y] in
/-- If `r (f x) (f y)` is a definable condition on `(x, y)`, then so is the condition that
`r (f (x j)) (f y)` holds for all `y` above and near `x i`. -/
private theorem definable_setOf_eventually_nhdsGT_map {r : Y → Y → Prop}
    (hr : S.Definable 2 {x | r (f (x 0)) (f (x 1))}) {n : ℕ} (i j : Fin n) :
    S.Definable n {x | ∀ᶠ y in 𝓝[>] (x i), r (f (x j)) (f y)} := by
  refine Definable.setOf_eventually_nhdsGT (P := fun x y => r (f (x j)) (f y)) ?_ i
  simpa [preimage, Fin.tail] using hr.preimage_comp ![j.succ, 0]

section LocalToGlobal

variable [DenselyOrdered R] {I : Set R}

/-- If at every point of an order-connected set `f` takes smaller values nearby on the left and
larger values nearby on the right, then `f` is strictly increasing on that set. -/
private theorem strictMonoOn_of_eventually (hf : S.Definable 2 {x | f (x 0) < f (x 1)})
    (hI : I.OrdConnected)
    (h : ∀ x ∈ I, (∀ᶠ y in 𝓝[<] x, f y < f x) ∧ ∀ᶠ y in 𝓝[>] x, f x < f y) :
    StrictMonoOn f I := by
  intro x hx y hy hxy
  refine (definable_setOf_const_lt_map hf x).inter_Ioi_subset hI hx (h x hx).2
    (fun z hz hxz hB => ?_) (fun z hz _ hzB => ?_) ⟨hy, hxy⟩
  · obtain ⟨t, ht, htz⟩ := (h z hz).1.exists_mem_Ioo_left hxz
    exact (hB ht).trans htz
  · exact (h z hz).2.mono fun t ht => lt_trans hzB ht

/-- A function that is constant near every point of an order-connected set is constant on it. -/
private theorem eq_of_eventually (hf : S.Definable 2 {x | f (x 0) < f (x 1)})
    (hI : I.OrdConnected) (h : ∀ x ∈ I, ∀ᶠ y in 𝓝 x, f y = f x) {x y : R} (hx : x ∈ I)
    (hy : y ∈ I) : f x = f y := by
  wlog hxy : x < y generalizing x y
  · obtain rfl | hyx := (not_lt.1 hxy).eq_or_lt
    · rfl
    · exact (this hy hx hyx).symm
  refine Eq.symm <| (definable_setOf_map_eq_const hf x).inter_Ioi_subset hI hx
    (nhdsWithin_le_nhds (h x hx)) (fun z hz hxz hB => ?_) (fun z hz _ hzB => ?_) ⟨hy, hxy⟩
  · obtain ⟨t, ht, htz⟩ :=
      ((h z hz).filter_mono nhdsWithin_le_nhds).exists_mem_Ioo_left hxz
    exact htz.symm.trans (hB ht)
  · exact nhdsWithin_le_nhds ((h z hz).mono fun t ht => ht.trans hzB)

end LocalToGlobal

variable {a b : R}

/-- If a definable set `N` meets `(c, b)` but contains no point near `b`, then `(c, b)` has a last
point `d` that lies in `N` or is a limit of `N` from the left. -/
private theorem exists_last {N : Set R} (hN : S.Definable 1 {x | x 0 ∈ N}) {c : R}
    (hne : (N ∩ Ioo c b).Nonempty) (hb : ∀ᶠ y in 𝓝[<] b, y ∉ N) :
    ∃ d ∈ Ioo c b, (∀ y ∈ Ioo d b, y ∉ N) ∧ (d ∈ N ∨ ∀ᶠ y in 𝓝[<] d, y ∈ N) := by
  obtain ⟨y, hyN, hy⟩ := hne
  have hdef : S.Definable 1 {x | x 0 ∈ N ∩ Ioo c b} :=
    hN.inter ((S.definable_setOf_const_lt 0 c).inter (S.definable_setOf_lt_const 0 b))
  obtain ⟨d, hd⟩ := hdef.exists_isLUB ⟨y, hyN, hy⟩ ⟨b, fun z hz => hz.2.2.le⟩
  have hcd : c < d := hy.1.trans_le (hd.1 ⟨hyN, hy⟩)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset (hy.1.trans hy.2)).1 hb
  have hdb : d < b := (hd.2 fun z hz => not_lt.1 fun huz => hsub ⟨huz, hz.2.2⟩ hz.1).trans_lt hu.2
  refine ⟨d, ⟨hcd, hdb⟩, fun z hz hzN =>
    (hd.1 ⟨hzN, hcd.trans hz.1, hz.2⟩).not_gt hz.1, or_iff_not_imp_left.2 fun hdN => ?_⟩
  refine (hN.eventually_nhdsLT_or d).resolve_right fun h => ?_
  obtain ⟨w, hw, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hcd).1 h
  obtain ⟨z, hz, hwz, hzd⟩ := hd.exists_between' (fun h => hdN h.1) hw.2
  exact hsub ⟨hwz, hzd⟩ hz.1

/-- On either side of a point, an injective function with definable order kernel takes only larger
or only smaller values. -/
private theorem eventually_lt_or_gt (hf : S.Definable 2 {x | f (x 0) < f (x 1)})
    (hinj : InjOn f (Ioo a b)) {x : R} (hx : x ∈ Ioo a b) :
    ((∀ᶠ y in 𝓝[<] x, f y < f x) ∨ ∀ᶠ y in 𝓝[<] x, f x < f y) ∧
      ((∀ᶠ y in 𝓝[>] x, f y < f x) ∨ ∀ᶠ y in 𝓝[>] x, f x < f y) := by
  have hdef := definable_setOf_const_lt_map hf x
  refine ⟨(hdef.eventually_nhdsLT_or x).symm.imp_left fun h => ?_,
    (hdef.eventually_nhdsGT_or x).symm.imp_left fun h => ?_⟩
  · filter_upwards [h, Ioo_mem_nhdsLT hx.1] with y hy hyx
    exact (not_lt.1 hy).lt_of_ne fun h => hyx.2.ne (hinj ⟨hyx.1, hyx.2.trans hx.2⟩ hx h)
  · filter_upwards [h, Ioo_mem_nhdsGT hx.2] with y hy hyx
    exact (not_lt.1 hy).lt_of_ne fun h => hyx.1.ne' (hinj ⟨hx.1.trans hyx.1, hyx.2⟩ hx h)

variable [DenselyOrdered R]

/-- If `f` is nowhere locally constant on `(a, b)`, then it is injective near `a`. -/
private theorem exists_injOn_Ioo (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (hab : a < b)
    (hconst : ∀ x ∈ Ioo a b, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ b' ∈ Ioc a b, InjOn f (Ioo a b') := by
  -- `M` is the set of leftmost points in the fibres of `f` over `(a, b)`.
  let M : Set R := {x | ∀ t, a < t → t < x → f t ≠ f x}
  have hM : S.Definable 1 {x | x 0 ∈ M} := by
    have h := ((S.definable_setOf_const_lt (n := 2) 0 a).setOf_imp
      ((S.definable_setOf_lt 0 1).setOf_imp (definable_setOf_map_eq_map hf 0 1).compl)).forall_cons
    simpa [M] using h
  have hfib (x : R) : ({y | f y = f x} ∩ Ioo a b).Finite := by
    have hdef := (definable_setOf_map_eq_const hf x).inter
      ((S.definable_setOf_const_lt 0 a).inter (S.definable_setOf_lt_const 0 b))
    refine Definable.finite_of_interior_eq_empty (A := {y | f y = f x} ∩ Ioo a b) hdef
      (eq_empty_of_forall_notMem fun y hyi => ?_)
    have hy := interior_subset hyi
    refine hconst y hy.2 ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hyi] with z hz using hz.1.trans hy.1.symm
  rcases hM.eventually_nhdsGT_or a with h | h <;>
    obtain ⟨b', hb', hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hab).1 h
  · refine ⟨b', hb', fun x hx y hy hxy => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hsub hy x hx.1 hlt hxy
    · exact hsub hx y hy.1 hlt hxy.symm
  · -- The leftmost point of the fibre through a point near `a` is near `a`.
    obtain ⟨x, hx⟩ := exists_between hb'.1
    obtain ⟨m, hm, hmin⟩ := exists_min_image _ id (hfib x) ⟨x, rfl, hx.1, hx.2.trans_le hb'.2⟩
    have hmx : m ≤ x := hmin x ⟨rfl, hx.1, hx.2.trans_le hb'.2⟩
    exact absurd (fun t hat htm hft => (hmin t ⟨hft.trans hm.1, hat, htm.trans hm.2.2⟩).not_gt htm)
      (hsub ⟨hm.2.1, hmx.trans_lt hx.2⟩)

/-- If every point of `(a, b)` is a strict local minimum from the left of the injective function
`f`, then every point near `b` has a point to its right in `(a, b)` with a smaller value. -/
private theorem exists_forall_exists_lt (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (hab : a < b)
    (hinj : InjOn f (Ioo a b)) (hL : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[<] x, f x < f y) :
    ∃ u ∈ Ico a b, ∀ x ∈ Ioo u b, ∃ y ∈ Ioo x b, f y < f x := by
  let B : Set R := {x | ∀ y, x < y → y < b → f x < f y}
  have hB : S.Definable 1 {x | x 0 ∈ B} := by
    have h := ((S.definable_setOf_lt (n := 2) 1 0).setOf_imp
      ((S.definable_setOf_lt_const 0 b).setOf_imp (definable_setOf_map_lt_map hf 1 0))).forall_cons
    simpa [B] using h
  rcases hB.eventually_nhdsLT_or b with h | h <;>
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).1 h
  · -- Here `f` is strictly increasing near `b`, against the assumption on the left.
    obtain ⟨x, hx⟩ := exists_between hu.2
    obtain ⟨y, hy, hxy⟩ :=
      (hL x ⟨hu.1.trans_lt hx.1, hx.2⟩).exists_mem_Ioo_left hx.1
    exact absurd (hsub ⟨hy.1, hy.2.trans hx.2⟩ x hy.2 hx.2) hxy.not_gt
  · refine ⟨u, hu, fun x hx => ?_⟩
    have hxB := hsub hx
    simp only [B, mem_ofPred_eq, not_forall, not_lt] at hxB
    obtain ⟨y, hxy, hyb, hyx⟩ := hxB
    have hx' : x ∈ Ioo a b := ⟨hu.1.trans_lt hx.1, hx.2⟩
    exact ⟨y, ⟨hxy, hyb⟩, hyx.lt_of_ne fun h => hxy.ne' (hinj ⟨hx'.1.trans hxy, hyb⟩ hx' h)⟩

/-- If every point of `(a, b)` is a strict local minimum of the injective function `f`, then at
every point `x` near `b` the values of `f` jump down across some value `f c`. -/
private theorem eventually_exists_jump (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (hab : a < b)
    (hinj : InjOn f (Ioo a b)) (hL : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[<] x, f x < f y)
    (hR : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[>] x, f x < f y) :
    ∀ᶠ x in 𝓝[<] b, ∃ c, (∀ᶠ y in 𝓝[<] x, f c < f y) ∧ ∀ᶠ y in 𝓝[>] x, f y < f c := by
  obtain ⟨u, hu, hsmall⟩ := exists_forall_exists_lt hf hab hinj hL
  let E : Set R := {x | ∃ c, (∀ᶠ y in 𝓝[<] x, f c < f y) ∧ ∀ᶠ y in 𝓝[>] x, f y < f c}
  have hE : S.Definable 1 {x | x 0 ∈ E} := by
    have h := ((definable_setOf_eventually_nhdsLT_map (r := (· < ·)) hf (n := 2) 1 0).inter
      (definable_setOf_eventually_nhdsGT_map (r := (· > ·))
        (definable_setOf_map_lt_map hf 1 0) 1 0)).exists_cons
    simpa [E] using h
  refine (hE.eventually_nhdsLT_or b).resolve_right fun h => ?_
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).1 h
  obtain ⟨c, hc, hcb⟩ := exists_between (max_lt hu.2 hv.2)
  have hac : a < c := hu.1.trans_lt ((le_max_left _ _).trans_lt hc)
  have huc : u < c := (le_max_left _ _).trans_lt hc
  -- Near `b`, the values of `f` are smaller than `f c`.
  have hend : ∀ᶠ y in 𝓝[<] b, y ∉ {y | f c < f y} := by
    refine ((definable_setOf_const_lt_map hf c).eventually_nhdsLT_or b).resolve_left fun h => ?_
    obtain ⟨y, hy, hyc⟩ := hsmall c ⟨huc, hcb⟩
    obtain ⟨d, hd, hlast, hdc⟩ := exists_last (definable_setOf_map_lt_const hf c) ⟨y, hyc, hy⟩
      (h.mono fun z hz => hz.not_gt)
    have hdc : f d < f c := hdc.elim id fun h' => by
      obtain ⟨z, -, hz, hz'⟩ :=
        ((hL d ⟨hac.trans hd.1, hd.2⟩).and h').exists_mem_Ioo_left hd.1
      exact hz.trans hz'
    obtain ⟨z, hz, hzd⟩ := hsmall d ⟨huc.trans hd.1, hd.2⟩
    exact hlast z hz (hzd.trans hdc)
  -- The values just above `c` are larger than `f c`; `f` jumps across `f c` at the last such point.
  obtain ⟨y, hy, hyc⟩ := (hR c ⟨hac, hcb⟩).exists_mem_Ioo_right hcb
  obtain ⟨d, hd, hlast, hdc⟩ := exists_last (definable_setOf_const_lt_map hf c) ⟨y, hyc, hy⟩ hend
  refine hsub ⟨((le_max_right _ _).trans_lt hc).trans hd.1, hd.2⟩
    ⟨c, hdc.resolve_left fun h => ?_, ?_⟩
  · obtain ⟨z, hz', hz⟩ := (hR d ⟨hac.trans hd.1, hd.2⟩).exists_mem_Ioo_right hd.2
    exact hlast z hz' (lt_trans h hz)
  · filter_upwards [Ioo_mem_nhdsGT hd.2] with z hz
    exact (not_lt.1 (hlast z hz)).lt_of_ne fun h =>
      (hd.1.trans hz.1).ne' (hinj ⟨hac.trans (hd.1.trans hz.1), hz.2⟩ ⟨hac, hcb⟩ h)

/-- An injective function with definable order kernel does not have a strict local minimum at every
point of an interval. -/
private theorem not_forall_isLocalMin (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) (hab : a < b)
    (hinj : InjOn f (Ioo a b)) (hL : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[<] x, f x < f y)
    (hR : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[>] x, f x < f y) : False := by
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).1
    (eventually_exists_jump hf hab hinj hL hR)
  have hub {x : R} (hx : x ∈ Ioo u b) : x ∈ Ioo a b := ⟨hu.1.trans_lt hx.1, hx.2⟩
  have hub' {x : Rᵒᵈ} (hx : x ∈ Ioo (toDual b) (toDual u)) : ofDual x ∈ Ioo a b := by
    rw [Ioo_toDual] at hx
    exact hub hx
  -- Reversing the order of the line, `f` jumps up at every point near `u`.
  have hup : ∀ᶠ x in 𝓝[>] u, ∃ c, (∀ᶠ y in 𝓝[>] x, f c < f y) ∧ ∀ᶠ y in 𝓝[<] x, f y < f c := by
    have h := eventually_exists_jump (S := S.orderDual) (f := f ∘ ofDual) (a := toDual b)
      (b := toDual u) (S.definable_orderDual_iff.2 hf) (toDual_lt_toDual.2 hu.2)
      (fun x hx y hy h => ofDual.injective (hinj (hub' hx) (hub' hy) h))
      (OrderDual.forall.2 fun x hx => by
        simpa [eventually_nhdsWithin_iff, nhds_toDual] using hR x (hub' hx))
      (OrderDual.forall.2 fun x hx => by
        simpa [eventually_nhdsWithin_iff, nhds_toDual] using hL x (hub' hx))
    simpa [eventually_nhdsWithin_iff, nhds_toDual] using h
  obtain ⟨x, hx, c', hc'R, hc'L⟩ := hup.exists_mem_Ioo_right hu.2
  obtain ⟨c, hcL, hcR⟩ := hsub hx
  obtain ⟨y, -, hy, hy'⟩ := (hcL.and hc'L).exists_mem_Ioo_left hx.1
  obtain ⟨z, -, hz, hz'⟩ := (hcR.and hc'R).exists_mem_Ioo_right hx.2
  exact (hy.trans hy').not_gt (hz'.trans hz)

/-- Every interval contains a point near which `f` is constant, or at which `f` is locally
increasing, or at which `f` is locally decreasing. -/
private theorem exists_mem_Ioo_eventually (hf : S.Definable 2 {x | f (x 0) < f (x 1)})
    (hab : a < b) : ∃ x ∈ Ioo a b, (∀ᶠ y in 𝓝 x, f y = f x) ∨
      ((∀ᶠ y in 𝓝[<] x, f y < f x) ∧ ∀ᶠ y in 𝓝[>] x, f x < f y) ∨
      ((∀ᶠ y in 𝓝[<] x, f x < f y) ∧ ∀ᶠ y in 𝓝[>] x, f y < f x) := by
  by_contra h
  simp only [not_exists, not_or, not_and] at h
  obtain ⟨b', hb', hinj⟩ := exists_injOn_Ioo hf hab fun x hx => (h x hx).1
  have hP : S.Definable 1 {x | x 0 ∈ {x | ∀ᶠ y in 𝓝[>] x, f x < f y}} := by
    simpa using definable_setOf_eventually_nhdsGT_map (r := (· < ·)) hf (n := 1) 0 0
  rcases hP.eventually_nhdsGT_or a with hR | hR <;>
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hb'.1).1 hR
  · have hmem {x : R} (hx : x ∈ Ioo a u) : x ∈ Ioo a b' := ⟨hx.1, hx.2.trans_le hu.2⟩
    exact not_forall_isLocalMin hf hu.1 (hinj.mono fun x => hmem)
      (fun x hx => (eventually_lt_or_gt hf hinj (hmem hx)).1.resolve_left fun hL =>
        (h x ⟨hx.1, (hmem hx).2.trans_le hb'.2⟩).2.1 hL (hsub hx))
      fun x hx => hsub hx
  · have hmem {x : R} (hx : x ∈ Ioo a u) : x ∈ Ioo a b' := ⟨hx.1, hx.2.trans_le hu.2⟩
    have hR' (x : R) (hx : x ∈ Ioo a u) : ∀ᶠ y in 𝓝[>] x, f y < f x :=
      (eventually_lt_or_gt hf hinj (hmem hx)).2.resolve_right (hsub hx)
    exact not_forall_isLocalMin (definable_setOf_toDual_map_lt hf) hu.1
      (toDual.injective.comp_injOn (hinj.mono fun x => hmem))
      (fun x hx => (eventually_lt_or_gt hf hinj (hmem hx)).1.resolve_right fun hL =>
        (h x ⟨hx.1, (hmem hx).2.trans_le hb'.2⟩).2.2 hL (hR' x hx))
      hR'

end Kernel

/-- **Monotonicity for a definable order kernel.** Let `f` map a dense linear order `R` to any
linear order, and suppose that `f x < f y` is a definable condition on `(x, y)`. Then there is a
finite set `F` such that `f` is strictly increasing, strictly decreasing or constant on every
order-connected set that avoids `F`. -/
theorem Definable.exists_finset_strictMonoOn_or_strictAntiOn_or_forall_eq [DenselyOrdered R]
    (hf : S.Definable 2 {x | f (x 0) < f (x 1)}) :
    ∃ F : Finset R, ∀ I : Set R, I.OrdConnected → Disjoint I F →
      StrictMonoOn f I ∨ StrictAntiOn f I ∨ ∃ c, ∀ x ∈ I, f x = c := by
  classical
  let _ : TopologicalSpace R := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  cases subsingleton_or_nontrivial R
  · exact ⟨∅, fun I _ _ => Or.inl (I.subsingleton_of_subsingleton.strictMonoOn f)⟩
  -- The points near which `f` is constant, increasing and decreasing.
  let C : Set R := {x | (∀ᶠ y in 𝓝[<] x, f y = f x) ∧ ∀ᶠ y in 𝓝[>] x, f y = f x}
  let U : Set R := {x | (∀ᶠ y in 𝓝[<] x, f y < f x) ∧ ∀ᶠ y in 𝓝[>] x, f x < f y}
  let D : Set R := {x | (∀ᶠ y in 𝓝[<] x, f x < f y) ∧ ∀ᶠ y in 𝓝[>] x, f y < f x}
  have hgt := definable_setOf_map_lt_map hf (n := 2) 1 0
  have heq := definable_setOf_map_eq_map hf (n := 2) 1 0
  have hC : S.Definable 1 {x | x 0 ∈ C} := by
    simpa [C, ofPred_and] using
      (definable_setOf_eventually_nhdsLT_map (r := fun s t => t = s) heq 0 0).inter
        (definable_setOf_eventually_nhdsGT_map (r := fun s t => t = s) heq 0 0)
  have hU : S.Definable 1 {x | x 0 ∈ U} := by
    simpa [U, ofPred_and] using
      (definable_setOf_eventually_nhdsLT_map (r := (· > ·)) hgt 0 0).inter
        (definable_setOf_eventually_nhdsGT_map (r := (· < ·)) hf 0 0)
  have hD : S.Definable 1 {x | x 0 ∈ D} := by
    simpa [D, ofPred_and] using
      (definable_setOf_eventually_nhdsLT_map (r := (· < ·)) hf 0 0).inter
        (definable_setOf_eventually_nhdsGT_map (r := (· > ·)) hgt 0 0)
  have hCmem {x : R} : x ∈ C ↔ ∀ᶠ y in 𝓝 x, f y = f x := by
    rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
    simp [C]
  have hfin : ((C ∪ (U ∪ D))ᶜ).Finite := by
    have hdef : S.Definable 1 {x | x 0 ∈ (C ∪ (U ∪ D))ᶜ} := (hC.union (hU.union hD)).compl
    refine hdef.finite_of_interior_eq_empty (eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨a, b, hab, hsub⟩ := isOpen_interior.exists_Ioo_subset ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := exists_mem_Ioo_eventually hf hab
    exact interior_subset (hsub hy) (h.imp_left hCmem.2)
  obtain ⟨F₁, hF₁⟩ := hC.exists_finset_forall_subset_or_disjoint
  obtain ⟨F₂, hF₂⟩ := hU.exists_finset_forall_subset_or_disjoint
  obtain ⟨F₃, hF₃⟩ := hD.exists_finset_forall_subset_or_disjoint
  refine ⟨hfin.toFinset ∪ (F₁ ∪ (F₂ ∪ F₃)), fun I hI hIF => ?_⟩
  simp only [Finset.coe_union, Finite.coe_toFinset, disjoint_union_right] at hIF
  obtain rfl | ⟨x, hx⟩ := I.eq_empty_or_nonempty
  · exact Or.inl fun x hx => hx.elim
  obtain hxC | hxU | hxD := not_notMem.1 (disjoint_left.1 hIF.1 hx)
  · have hIC := (hF₁ I hI hIF.2.1).resolve_right (not_disjoint_iff.2 ⟨x, hx, hxC⟩)
    exact Or.inr <| Or.inr
      ⟨f x, fun y hy => eq_of_eventually hf hI (fun z hz => hCmem.1 (hIC hz)) hy hx⟩
  · have hIU := (hF₂ I hI hIF.2.2.1).resolve_right (not_disjoint_iff.2 ⟨x, hx, hxU⟩)
    exact Or.inl (strictMonoOn_of_eventually hf hI fun y hy => hIU hy)
  · have hID := (hF₃ I hI hIF.2.2.2).resolve_right (not_disjoint_iff.2 ⟨x, hx, hxD⟩)
    exact Or.inr <| Or.inl <| strictMonoOn_toDual_comp_iff.1 <|
      strictMonoOn_of_eventually (definable_setOf_toDual_map_lt hf) hI fun y hy => hID hy

/-! ### Continuity -/

section Continuity

/-- If a set `D` meets every order-connected definable set that avoids the finite set `F` in a
finite set, then it meets every order-connected definable set in a finite set. -/
private theorem finite_inter_of_forall_disjoint {D : Set R} (F : Finset R) :
    ∀ {J : Set R}, S.Definable 1 {x | x 0 ∈ J} → J.OrdConnected →
      (∀ I ⊆ J, S.Definable 1 {x | x 0 ∈ I} → I.OrdConnected → Disjoint I F → (I ∩ D).Finite) →
      (J ∩ D).Finite := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun hJ hJo h => h _ Subset.rfl hJ hJo (by simp)
  | insert p F _ ih =>
    intro J hJ hJo h
    have hside {T : Set R} (hT : S.Definable 1 {x | x 0 ∈ T}) (hTo : T.OrdConnected)
        (hpT : p ∉ T) : (J ∩ T ∩ D).Finite :=
      ih (hJ.inter hT) (hJo.inter hTo) fun I hI hId hIo hIF =>
        h I (hI.trans inter_subset_left) hId hIo (by
          rw [Finset.coe_insert, disjoint_insert_right]
          exact ⟨fun hp => hpT (hI hp).2, hIF⟩)
    have hl := hside (S.definable_setOf_lt_const 0 p) ordConnected_Iio self_notMem_Iio
    have hr := hside (S.definable_setOf_const_lt 0 p) ordConnected_Ioi self_notMem_Ioi
    refine ((finite_singleton p).union (hl.union hr)).subset fun x ⟨hxJ, hxD⟩ => ?_
    obtain hxp | rfl | hxp := lt_trichotomy x p
    · exact Or.inr (Or.inl ⟨⟨hxJ, hxp⟩, hxD⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨⟨hxJ, hxp⟩, hxD⟩)

variable [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R]

/-- A function definable on the whole line is continuous at all but finitely many points. -/
private theorem DefinableFunOn.finite_setOf_not_continuousAt_of_univ {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) univ) :
    {x | ¬ ContinuousAt f x}.Finite := by
  obtain ⟨F, hF⟩ :=
    hf.definable_setOf_map_lt_map.exists_finset_strictMonoOn_or_strictAntiOn_or_forall_eq
  rw [← univ_inter {x | ¬ ContinuousAt f x}]
  refine finite_inter_of_forall_disjoint (S := S) F (by simp) ordConnected_univ
    fun J _ hJ hJo hJF => ?_
  have himage : S.Definable 1 {y | y 0 ∈ f '' J} := by
    convert (hf.mono hJ (subset_univ _)).definable_image using 1
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨fun _ => x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x 0, hx, hxy⟩⟩
  obtain h | h | ⟨c, hc⟩ := hF J hJo hJF
  · exact h.finite_setOf_not_continuousAt hJ.finite_diff_interior himage.finite_diff_interior
  · have himage' : S.orderDual.Definable 1 {y | y 0 ∈ (toDual ∘ f) '' J} := by
      rw [definable_orderDual_iff]
      simpa using himage
    refine ((strictMonoOn_toDual_comp_iff.2 h).finite_setOf_not_continuousAt (f := toDual ∘ f)
      hJ.finite_diff_interior himage'.finite_diff_interior).subset fun x hx => ⟨hx.1, fun h => ?_⟩
    exact hx.2 (continuous_ofDual.continuousAt.comp h)
  · refine hJ.finite_diff_interior.subset fun x hx => ⟨hx.1, fun hxi => hx.2 ?_⟩
    refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hxi] with y hy using (hc y hy).symm

/-- A function definable on a subset `A` of the line is continuous at all but finitely many points
of `A`. -/
theorem DefinableFunOn.finite_setOf_not_continuousAt {A : Set R} {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) {x | x 0 ∈ A}) :
    {x ∈ A | ¬ ContinuousAt f x}.Finite := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_eqOn_univ_one
  refine (hf.definable.finite_diff_interior.union
    hg.finite_setOf_not_continuousAt_of_univ).subset fun x ⟨hxA, hx⟩ => ?_
  refine or_iff_not_imp_left.2 fun hxi h => hx (h.congr ?_)
  filter_upwards [mem_interior_iff_mem_nhds.1 (not_not.1 fun h => hxi ⟨hxA, h⟩)] with y hy
    using hgf hy

/-- **The monotonicity theorem.** Let `S` be an o-minimal structure on a dense linear order `R`,
and let `f` be a function definable on a set `A ⊆ R`. Then there is a finite set `F` such that on
every order-connected subset of `A` that avoids `F` the function `f` is continuous and is strictly
increasing, strictly decreasing or constant (van den Dries, Chapter 3, (1.2), where `R` has no
endpoints). -/
theorem monotonicity (S : OMinimalStructure R) {A : Set R} {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) {x | x 0 ∈ A}) :
    ∃ F : Finset R, ∀ I ⊆ A \ F, I.OrdConnected →
      ContinuousOn f I ∧ (StrictMonoOn f I ∨ StrictAntiOn f I ∨ ∃ c, ∀ x ∈ I, f x = c) := by
  classical
  obtain ⟨g, hg, hgf⟩ := hf.exists_eqOn_univ_one
  obtain ⟨F, hF⟩ :=
    hg.definable_setOf_map_lt_map.exists_finset_strictMonoOn_or_strictAntiOn_or_forall_eq
  refine ⟨F ∪ hf.finite_setOf_not_continuousAt.toFinset, fun I hIA hI => ⟨fun x hx => ?_, ?_⟩⟩
  · refine ContinuousAt.continuousWithinAt (not_not.1 fun h => (hIA hx).2 ?_)
    simp [(hIA hx).1, h]
  · have hgf : EqOn g f I := hgf.mono fun x hx => (hIA hx).1
    have hIF : Disjoint I F := disjoint_left.2 fun x hx hxF => (hIA hx).2 (by simp_all)
    exact (hF I hI hIF).imp (·.congr hgf) <| Or.imp (·.congr hgf) fun ⟨c, hc⟩ =>
      ⟨c, fun x hx => (hgf hx).symm.trans (hc x hx)⟩

/-- Every nonempty open subset of `A` contains an open interval on which a given function definable
on `A` is continuous and is monotone or antitone. -/
theorem DefinableFunOn.exists_Ioo_subset_continuousOn [Nontrivial R] {A : Set R} {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) {x | x 0 ∈ A}) {U : Set R}
    (hU : IsOpen U) (hUA : U ⊆ A) (hne : U.Nonempty) :
    ∃ p q, p < q ∧ Ioo p q ⊆ U ∧ ContinuousOn f (Ioo p q) ∧
      (MonotoneOn f (Ioo p q) ∨ AntitoneOn f (Ioo p q)) := by
  obtain ⟨F, hF⟩ := S.monotonicity hf
  -- Choose an interval in `U` that avoids the exceptional set.
  obtain ⟨a, b, hab, habU⟩ := hU.exists_Ioo_subset hne
  obtain ⟨p, q, hpq, hsub⟩ := (hU.sdiff F.finite_toSet.isClosed).exists_Ioo_subset <|
    let ⟨t, ht, htF⟩ := (Ioo_infinite hab).exists_notMem_finite F.finite_toSet
    ⟨t, habU ht, htF⟩
  obtain ⟨hc, h⟩ := hF (Ioo p q) (fun v hv => ⟨hUA (hsub hv).1, (hsub hv).2⟩) ordConnected_Ioo
  refine ⟨p, q, hpq, fun v hv => (hsub hv).1, hc, ?_⟩
  obtain h | h | ⟨c, h⟩ := h
  · exact .inl h.monotoneOn
  · exact .inr h.antitoneOn
  · exact .inl fun u hu v hv _ => ((h u hu).trans (h v hv).symm).le

end Continuity

end TauCeti.OMinimalStructure
