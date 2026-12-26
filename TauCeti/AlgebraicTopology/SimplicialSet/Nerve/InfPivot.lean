/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Order.Fin.Tuple

/-!
# An inner anodyne criterion for subcomplexes of finite posets

Suppose that membership of a chain in a subcomplex is tested on its endpoints.
On each missing interval `[x,y]`, assume there is a point `p < y` such that
meeting any `z ∈ (x,y]` with `p` stays above `x` strictly. We pair chains by
inserting or deleting `z ⊓ p` just before the first vertex `z` not below `p`.
The lexicographic rank first compares the endpoints by inclusion of intervals
and then compares the inserted points in reverse order.

This gives a direct pairing proof for the interval covers used in gluing
restricted nerves, following the pattern for the compactification bisimplex
in `RestrictedDiagonal.InnerAnodyne`.
-/

open Simplicial SSet

universe u

namespace CategoryTheory.nerve

variable {P : Type u} [SemilatticeInf P] {A : (nerve P).Subcomplex}

/-- An endpoint test and an interval hypothesis for the inner anodyne criterion. -/
private structure InfPivot (A : (nerve P).Subcomplex) where
  R : P → P → Prop
  mem : ∀ {n : ℕ} (s : (nerve P) _⦋n⦌), s ∈ A.obj _ ↔ R (s.obj 0) (s.obj (Fin.last n))
  refl : ∀ x, R x x
  exists_pivot : ∀ x y, x ≤ y → ¬ R x y →
    ∃ p : P, p < y ∧ ∀ z : P, x < z → z ≤ y → x < z ⊓ p

namespace InfPivot

variable (s : A.N)

private def vertices : A.N ↪o Set P :=
  OrderEmbedding.ofMapLEIff (fun t => Set.range t.simplex.obj) fun x y =>
    (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).symm

private abbrev start := s.simplex.obj 0
private abbrev finish := s.simplex.obj (Fin.last s.dim)
private abbrev ends : Pᵒᵈ × P := (OrderDual.toDual (start s), finish s)

private lemma start_mem : start s ∈ vertices s := ⟨0, rfl⟩
private lemma finish_mem : finish s ∈ vertices s := ⟨Fin.last _, rfl⟩

private lemma start_le {a : P} (h : a ∈ vertices s) : start s ≤ a := by
  obtain ⟨i, rfl⟩ := h
  exact s.simplex.monotone (Fin.zero_le i)

private lemma le_finish {a : P} (h : a ∈ vertices s) : a ≤ finish s := by
  obtain ⟨i, rfl⟩ := h
  exact s.simplex.monotone (Fin.le_last i)

private lemma ends_le {t : A.N} (h : vertices t ⊆ vertices s) : ends t ≤ ends s :=
  ⟨start_le s (h (start_mem t)), le_finish s (h (finish_mem t))⟩

variable (d : InfPivot A)

private lemma missing (d : InfPivot A) (s : A.N) : ¬ d.R (start s) (finish s) :=
  mt (d.mem s.simplex).mpr s.notMem

open Classical in
private noncomputable def cap (e : Pᵒᵈ × P) : P :=
  if h : OrderDual.ofDual e.1 ≤ e.2 ∧ ¬ d.R (OrderDual.ofDual e.1) e.2 then
    (d.exists_pivot _ _ h.1 h.2).choose
  else e.2

private lemma cap_spec : d.cap (ends s) < finish s ∧
    ∀ z : P, start s < z → z ≤ finish s → start s < z ⊓ d.cap (ends s) := by
  have h : start s ≤ finish s ∧ ¬ d.R (start s) (finish s) :=
    ⟨start_le s (finish_mem s), d.missing s⟩
  erw [cap, dite_eq_left h]
  exact (d.exists_pivot _ _ h.1 h.2).choose_spec

private lemma start_le_cap : start s ≤ d.cap (ends s) := by
  have h : start s < finish s := lt_of_le_of_ne (start_le s (finish_mem s))
    fun e => d.missing s (e ▸ d.refl _)
  exact ((d.cap_spec s).2 _ h le_rfl).le.trans inf_le_right

private lemma exists_crossing : ∃ i, ¬ s.simplex.obj i ≤ d.cap (ends s) :=
  ⟨Fin.last _, (d.cap_spec s).1.not_ge⟩

open Classical in
private noncomputable def cut : Fin (s.dim + 1) :=
  Fin.find _ (d.exists_crossing s)

private noncomputable abbrev crossing := s.simplex.obj (d.cut s)

private lemma gap : ¬ d.crossing s ≤ d.cap (ends s) :=
  by classical exact Fin.find_spec (d.exists_crossing s)

private lemma cut_ne_zero : d.cut s ≠ 0 := by
  intro e
  apply d.gap s
  unfold crossing
  rw [e]
  exact d.start_le_cap s

private noncomputable def pivot : P := d.crossing s ⊓ d.cap (ends s)

private lemma lt_pivot : start s < d.pivot s := by
  have h : d.crossing s ∈ vertices s := ⟨d.cut s, rfl⟩
  exact (d.cap_spec s).2 _ (lt_of_le_of_ne (start_le s h)
    fun e => d.gap s (e ▸ d.start_le_cap s)) (le_finish s h)

private lemma pivot_lt : d.pivot s < d.crossing s :=
  lt_of_le_of_ne inf_le_left fun e => d.gap s (e ▸ (show d.pivot s ≤ d.cap (ends s)
    from inf_le_right))

private lemma pivot_lt_finish : d.pivot s < finish s :=
  (d.pivot_lt s).trans_le (le_finish s ⟨d.cut s, rfl⟩)

private lemma crossing_le {a : P} (h : a ∈ vertices s) (ha : ¬ a ≤ d.cap (ends s)) :
    d.crossing s ≤ a := by
  obtain ⟨i, rfl⟩ := h
  classical
  exact s.simplex.monotone (Fin.find_le_of_pos (d.exists_crossing s) ha)

variable {s} {t : A.N}

private lemma pivot_le (he : ends t = ends s) (h : d.crossing t ∈ vertices s) :
    d.pivot s ≤ d.pivot t := by
  unfold pivot
  rw [he]
  refine inf_le_inf_right _ (d.crossing_le s h ?_)
  rw [← he]
  exact d.gap t

private lemma ends_insert (h : vertices t = insert (d.pivot s) (vertices s)) :
    ends t = ends s := by
  have hb : ∀ a ∈ vertices t, start s ≤ a ∧ a ≤ finish s := by
    rw [h]
    rintro a (rfl | ha)
    · exact ⟨(d.lt_pivot s).le, (d.pivot_lt_finish s).le⟩
    · exact ⟨start_le s ha, le_finish s ha⟩
  refine le_antisymm ?_ (ends_le t (h.symm ▸ Set.subset_insert _ _))
  exact ⟨(hb _ (start_mem t)).1, (hb _ (finish_mem t)).2⟩

private lemma pivot_insert (h : vertices t = insert (d.pivot s) (vertices s)) :
    d.pivot t = d.pivot s := by
  have he := d.ends_insert h
  apply le_antisymm (d.pivot_le he.symm (by rw [h]; exact Or.inr ⟨d.cut s, rfl⟩))
  apply d.pivot_le he
  have ht : d.crossing t ∈ vertices t := ⟨d.cut t, rfl⟩
  rw [h] at ht
  refine ht.resolve_left fun e => d.gap t ?_
  rw [he, e]
  exact inf_le_right

private lemma pivot_delete (h : vertices t = vertices s \ {d.pivot s}) :
    d.pivot t = d.pivot s := by
  have ht : vertices t ⊆ vertices s := h.symm ▸ Set.sdiff_subset
  have h₀ : start s ∈ vertices t := by rw [h]; exact ⟨start_mem s, (d.lt_pivot s).ne⟩
  have h₁ : finish s ∈ vertices t := by rw [h]; exact ⟨finish_mem s, (d.pivot_lt_finish s).ne'⟩
  have he : ends t = ends s :=
    (ends_le s ht).antisymm ⟨start_le t h₀, le_finish t h₁⟩
  apply le_antisymm _ (d.pivot_le he (ht ⟨d.cut t, rfl⟩))
  apply d.pivot_le he.symm
  rw [h]
  exact ⟨⟨d.cut s, rfl⟩, (d.pivot_lt s).ne'⟩

private lemma missing_delete {n : ℕ} (y : (nerve P) _⦋n⦌)
    (hy : Set.range y.obj = vertices s \ {d.pivot s}) : y ∉ A.obj _ := by
  have h₀ : start s ∈ Set.range y.obj := by rw [hy]; exact ⟨start_mem s, (d.lt_pivot s).ne⟩
  have h₁ : finish s ∈ Set.range y.obj := by
    rw [hy]
    exact ⟨finish_mem s, (d.pivot_lt_finish s).ne'⟩
  obtain ⟨i, hi⟩ := h₀
  obtain ⟨j, hj⟩ := h₁
  have hs : Set.range y.obj ⊆ vertices s := hy.symm ▸ Set.sdiff_subset
  have e₀ := (y.monotone (Fin.zero_le i)).trans_eq hi
  have e₁ := hj.symm.trans_le (y.monotone (Fin.le_last j))
  rw [d.mem, e₀.antisymm (start_le s (hs ⟨0, rfl⟩)),
    (le_finish s (hs ⟨Fin.last n, rfl⟩)).antisymm e₁]
  exact d.missing s

private lemma exists_delete (hs : d.pivot s ∈ vertices s) :
    ∃ t : A.N, vertices t = vertices s \ {d.pivot s} := by
  obtain ⟨m, x, hx, hx', rfl⟩ := s.mk_surjective
  cases m with
  | zero =>
    exact (d.cut_ne_zero (Subcomplex.N.mk (A := A) x hx hx') (Fin.fin_one_eq_zero _)).elim
  | succ m =>
    let s := Subcomplex.N.mk (A := A) x hx hx'
    obtain ⟨i, hi⟩ := hs
    let y := (nerve P).δ i x
    have hy : Set.range y.obj = vertices s \ {d.pivot s} := by
      have he : y.obj = x.obj ∘ i.succAbove := funext (nerve.δ_obj i x)
      have hinj := (PartialOrder.mem_nerve_nonDegenerate_iff_injective x).mp hx
      have hr : Set.range (x.obj ∘ i.succAbove) = Set.range x.obj \ {x.obj i} := by
        rw [Set.range_comp, Fin.range_succAbove, Set.image_compl_eq_range_sdiff_image hinj,
          Set.image_singleton]
      simp only [Subcomplex.N.mk_simplex] at hi
      rw [hi] at hr
      exact (congrArg Set.range he).trans hr
    exact ⟨Subcomplex.N.mk y (nonDegenerate_δ hx i) (d.missing_delete y hy), hy⟩

noncomputable section

private abbrev Lower (d : InfPivot A) := {s : A.N // d.pivot s ∉ vertices s}

variable {d} (x : d.Lower)

private def insertPivot : Fin (x.val.dim + 2) → P :=
  (d.cut x.val).castSucc.insertNth (d.pivot x.val) x.val.simplex.obj

private lemma strictMono_insertPivot : StrictMono (insertPivot x) := by
  classical
  refine (Fin.strictMono_insertNth_iff ..).mpr
    ⟨(PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp x.val.nonDegenerate,
      fun i h => ?_, fun i h => ?_⟩
  · have hi : i < d.cut x.val := Fin.castSucc_lt_castSucc_iff.mp h
    refine lt_of_le_of_ne (le_inf (x.val.simplex.monotone hi.le) ?_)
      fun e => x.property ⟨i, e⟩
    exact not_not.mp (Fin.find_min (d.exists_crossing x.val) hi)
  · have hi : d.cut x.val ≤ i := Fin.castSucc_le_castSucc_iff.mp h
    exact (d.pivot_lt x.val).trans_le (x.val.simplex.monotone hi)

private def upperSimplex : (nerve P) _⦋x.val.dim + 1⦌ :=
  (strictMono_insertPivot x).monotone.functor

private lemma upperSimplex_obj : (upperSimplex x).obj = insertPivot x := rfl

private lemma δ_upperSimplex :
    (nerve P).δ (d.cut x.val).castSucc (upperSimplex x) = x.val.simplex := by
  apply nerve.ext_of_isThin
  funext i
  refine (nerve.δ_obj _ (upperSimplex x) i).trans ?_
  rw [upperSimplex_obj]
  exact Fin.insertNth_apply_succAbove _ _ _ _

private lemma upperSimplex_nonDegenerate :
    upperSimplex x ∈ (nerve P).nonDegenerate _ := by
  rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono, upperSimplex_obj]
  exact strictMono_insertPivot x

private lemma upperSimplex_notMem : upperSimplex x ∉ A.obj _ := by
  intro h
  apply x.val.notMem
  rw [← δ_upperSimplex x]
  exact A.map _ h

private def upper : A.N :=
  .mk (upperSimplex x) (upperSimplex_nonDegenerate x) (upperSimplex_notMem x)

private lemma vertices_upper : vertices (upper x) = insert (d.pivot x.val) (vertices x.val) :=
  Fin.range_insertNth (d.cut x.val).castSucc (d.pivot x.val) x.val.simplex.obj

private lemma pivot_upper : d.pivot (upper x) = d.pivot x.val :=
  d.pivot_insert (vertices_upper x)

private lemma pivot_mem_upper : d.pivot (upper x) ∈ vertices (upper x) := by
  rw [pivot_upper, vertices_upper]
  exact Set.mem_insert _ _

variable {x} {y : d.Lower}

private lemma le_of_le_upper (h : x.val ≤ upper y) (he : d.pivot x.val = d.pivot y.val) :
    x.val ≤ y.val := by
  have hv : vertices x.val ⊆ vertices (upper y) := vertices.monotone h
  rw [vertices_upper, ← he, Set.subset_insert_iff_of_notMem x.property] at hv
  exact vertices.le_iff_le.mp hv

private lemma le_upper (x : d.Lower) : x.val ≤ upper x := by
  rw [← vertices.le_iff_le, vertices_upper]
  exact Set.subset_insert _ _

private lemma upper_injective : Function.Injective (upper (d := d)) := by
  intro x y h
  have he := (pivot_upper x).symm.trans ((congrArg d.pivot h).trans (pivot_upper y))
  exact Subtype.ext (le_antisymm (le_of_le_upper ((le_upper x).trans h.le) he)
    (le_of_le_upper ((le_upper y).trans h.ge) he.symm))

private lemma exists_upper (hs : d.pivot s ∈ vertices s) :
    ∃ x : d.Lower, s = upper x := by
  obtain ⟨t, ht⟩ := d.exists_delete hs
  have hp := d.pivot_delete ht
  have h : d.pivot t ∉ vertices t := by
    rw [ht, hp]
    exact fun hm => hm.2 rfl
  refine ⟨⟨t, h⟩, vertices.injective ?_⟩
  rw [vertices_upper]
  dsimp only
  rw [hp, ht, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs]

private def pairingCore (d : InfPivot A) : A.PairingCore where
  ι := d.Lower
  dim x := x.val.dim
  simplex := upperSimplex
  index x := (d.cut x.val).castSucc
  nonDegenerate₁ := upperSimplex_nonDegenerate
  nonDegenerate₂ x := by rw [δ_upperSimplex]; exact x.val.nonDegenerate
  notMem₁ := upperSimplex_notMem
  notMem₂ x := by rw [δ_upperSimplex]; exact x.val.notMem
  injective_type₁' {x y} h := upper_injective ((Subcomplex.N.eq_iff_sMk_eq _ _).mpr h)
  injective_type₂' {x y} h := by
    rw [δ_upperSimplex, δ_upperSimplex] at h
    exact Subtype.ext ((Subcomplex.N.eq_iff_sMk_eq _ _).mpr h)
  type₁_ne_type₂' x y h := by
    rw [δ_upperSimplex] at h
    have e : upper x = y.val := (Subcomplex.N.eq_iff_sMk_eq _ _).mpr h
    exact y.property (e ▸ pivot_mem_upper x)
  surjective' s := by
    by_cases h : d.pivot s ∈ vertices s
    · obtain ⟨x, rfl⟩ := exists_upper h
      exact ⟨x, Or.inl rfl⟩
    · refine ⟨⟨s, h⟩, Or.inr ?_⟩
      rw [δ_upperSimplex]

private instance (d : InfPivot A) : (d.pairingCore).IsInner where
  ne_zero x := Fin.ne_of_val_ne (fun h => d.cut_ne_zero x.val (Fin.ext h))
  ne_last _ := Fin.castSucc_ne_last _

private lemma type₂_eq (x : d.Lower) : (d.pairingCore).type₂ x = x.val := by
  rw [Subcomplex.N.eq_iff_sMk_eq]
  simp only [Subcomplex.PairingCore.type₂, pairingCore, Subcomplex.N.mk_simplex, δ_upperSimplex]

end

/-- A distinct lower member of equal dimension in a paired chain must either have
a strictly smaller endpoint interval or have a strictly larger pivot. -/
private noncomputable def weakRank (d : InfPivot A) :
    d.pairingCore.WeakRankFunction ((Pᵒᵈ × P) ×ₗ Pᵒᵈ) where
  rank x := toLex (ends x.val, OrderDual.toDual (d.pivot x.val))
  lt {x y} h hd := by
    have hxy : x.val ≤ upper y := (type₂_eq x).symm.le.trans h.2.le
    have hv : vertices x.val ⊆ vertices (upper y) := vertices.monotone hxy
    have he := d.ends_insert (vertices_upper y)
    have hl := (ends_le _ hv).trans_eq he
    rw [Prod.Lex.toLex_lt_toLex]
    rcases hl.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    refine Or.inr ⟨heq, ?_⟩
    have hp : d.pivot y.val ≤ d.pivot x.val :=
      (pivot_upper y).symm.le.trans
        (d.pivot_le (heq.trans he.symm) (hv ⟨d.cut x.val, rfl⟩))
    refine lt_of_le_of_ne hp fun he' => ?_
    have hlt := lt_of_le_of_ne (le_of_le_upper hxy he') (mt Subtype.ext h.1)
    exact (SSet.N.dim_lt_of_lt hlt).ne hd

end InfPivot

/-- A subcomplex of the nerve of a finite meet semilattice is strong inner anodyne
if membership only depends on the endpoints and every missing interval `[x,y]`
has a point `p < y` whose meet with any vertex in `(x,y]` strictly exceeds `x`. -/
public theorem strongInnerAnodyneExtensions_of_infPivot [Finite P]
    (R : P → P → Prop)
    (mem : ∀ {n : ℕ} (s : (nerve P) _⦋n⦌), s ∈ A.obj _ ↔ R (s.obj 0) (s.obj (Fin.last n)))
    (refl : ∀ x, R x x)
    (hp : ∀ x y, x ≤ y → ¬ R x y →
      ∃ p : P, p < y ∧ ∀ z : P, x < z → z ≤ y → x < z ⊓ p) :
    strongInnerAnodyneExtensions A.ι := by
  let d : InfPivot A := ⟨R, mem, refl, hp⟩
  have := d.weakRank.isRegular
  exact d.pairingCore.pairing.strongInnerAnodyneExtensions

end CategoryTheory.nerve
