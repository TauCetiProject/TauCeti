/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Glue
public import TauCeti.Combinatorics.PlanarMatching.Factorization

/-!
# The strands and the circles of a composite of Temperley–Lieb diagrams

Stack a diagram `g : m → p` on top of a diagram `f : n → m`. The arcs of the two diagrams are the
edges of a graph on the `n` bottom points of `f`, the `m` points of the middle row and the `p` top
points of `g`, in which the middle point `j` is both the top point of `f` and the bottom point of
`g` in position `j` from the left. This is the glued graph `TauCeti.PerfectMatching.glueGraph` of
the matchings of `f` and `g`, read row by row (`TauCeti.TLDiagram.rowMatching`).

The composite `TauCeti.TLDiagram.comp f g` is built by contracting the `m` pairs of glued points one
after the other. This file shows that it is the composite one reads off the picture:

* it joins two outer points exactly when a path along the arcs of `f` and `g` connects them
  (`TauCeti.TLDiagram.comp_rowMatching_val_eq_iff`);
* its circles are those of `f`, those of `g` and one for each closed component of the graph, a
  component that stays in the middle row
  (`TauCeti.TLDiagram.circles_comp_eq_add_ncard_closedComponents`). The closed components count the
  circles closed by the contractions, the exponent of the loop value in the linear Temperley–Lieb
  category (`TauCeti.TLDiagram.glueMiddleCircles_append_eq_ncard_closedComponents`).

So the matching and the circles of a composite can be found by following arcs, without contracting
any pair of points.

If every bottom point of `D : n → m` lies on a through strand, following the strands shows that `D`
followed by its reflection is the identity up to circles
(`TauCeti.TLDiagram.matching_comp_verticalReflect_of_through_eq`). So such a diagram can be
cancelled on the right (`TauCeti.TLDiagram.matching_comp_eq_matching_comp_iff_of_through_eq`).

For three diagrams `f`, `g`, `h` stacked on top of each other, gluing `f` to `g` and then the result
to `h` closes as many circles as gluing `g` to `h` and then `f` to the result
(`TauCeti.TLDiagram.ncard_closedComponents_add_ncard_closedComponents_comp`).

For two Brauer diagrams on the same number of strands, `TauCeti.composeDiagram_val_eq_iff` describes
the strands of the composite, `TauCeti.middleLoopCount` counts the closed loops, and
`TauCeti.BrauerDiagram.natCard_middleLabelling` counts the extensions to the middle row, constant
along the arcs, of a labelling of the outer points that is constant along the arcs of the composite.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845.
-/

public section

namespace TauCeti

namespace PlanarMatching

variable {n m p k K : ℕ} {L : Type*}

/-! ### Boundary points and points of the glued graph -/

/-- The point of the glued graph at which the boundary point `u` sits, when a planar matching of
`n + m + (m + p)` points is glued across the middle. The first `n` boundary points are the bottom
points, the last `p`, read backwards, are the top points, and the two boundary points
`n + m - 1 - j` and `n + m + j` of a contracted pair both sit at the middle point `j`. -/
private def vertex (m : ℕ) (hK : K = n + m + (m + p)) (u : Fin K) : Fin n ⊕ Fin m ⊕ Fin p :=
  if h₁ : (u : ℕ) < n then .inl ⟨u, h₁⟩
  else if h₂ : (u : ℕ) < n + m then .inr (.inl ⟨n + m - 1 - u, by omega⟩)
  else if h₃ : (u : ℕ) < n + m + m then .inr (.inl ⟨u - (n + m), by omega⟩)
  else .inr (.inr ⟨K - 1 - u, by omega⟩)

private theorem vertex_eq_inl_iff {hK : K = n + m + (m + p)} {u : Fin K} {i : Fin n} :
    vertex m hK u = .inl i ↔ (u : ℕ) = i := by
  unfold vertex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private theorem vertex_eq_inr_inl_iff {hK : K = n + m + (m + p)} {u : Fin K} {j : Fin m} :
    vertex m hK u = .inr (.inl j) ↔ (u : ℕ) + j + 1 = n + m ∨ (u : ℕ) = n + m + j := by
  unfold vertex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private theorem vertex_eq_inr_inr_iff {hK : K = n + m + (m + p)} {u : Fin K} {c : Fin p} :
    vertex m hK u = .inr (.inr c) ↔ (u : ℕ) + c + 1 = K := by
  unfold vertex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- With no middle point, each boundary point sits at the outer point in the same position. -/
private theorem vertex_zero {hK : K = n + 0 + (0 + p)} (u : Fin K) :
    vertex 0 hK u =
      ((finSumFinRevEquiv n p (n + p) rfl).symm (Fin.cast (by omega) u)).map id .inr := by
  obtain ⟨x, hx⟩ := (finSumFinRevEquiv n p (n + p) rfl).surjective (Fin.cast (by omega) u)
  rw [← hx, Equiv.symm_apply_apply]
  have hx' := congrArg Fin.val hx
  rcases x with i | c
  · rw [finSumFinRevEquiv_inl_val, Fin.val_cast] at hx'
    exact vertex_eq_inl_iff.mpr hx'.symm
  · rw [finSumFinRevEquiv_inr_val, Fin.val_cast] at hx'
    exact vertex_eq_inr_inr_iff.mpr (by omega)

/-- The points of a glued graph with `m` middle points as points of one with `m + 1` middle points,
the new middle point being the leftmost. Its two boundary points form the innermost pair, the one
that `TauCeti.PlanarMatching.glueMiddle` contracts first. -/
private def addMiddle : Fin n ⊕ Fin m ⊕ Fin p → Fin n ⊕ Fin (m + 1) ⊕ Fin p :=
  Sum.map id (Sum.map Fin.succ id)

private theorem addMiddle_map (x : Fin n ⊕ Fin p) :
    addMiddle (m := m) (x.map id .inr) = x.map id .inr := by
  rcases x with i | c <;> rfl

section Contract

variable {hK : k + 2 = n + (m + 1) + (m + 1 + p)} {hk : k = n + m + (m + p)} {a : Fin (k + 1)}

/-- Every boundary point other than the contracted pair `a`, `a + 1` keeps its place in the glued
graph when the points are renumbered. -/
private theorem vertex_skipPair (ha : (a : ℕ) = n + m) (i : Fin k) :
    vertex (m + 1) hK (a.skipPair i) = addMiddle (vertex m hk i) := by
  have hi := Fin.val_skipPair a i
  rcases hv : vertex m hk i with i' | j | c
  · rw [vertex_eq_inl_iff] at hv
    refine vertex_eq_inl_iff.mpr ?_
    simp only [id]
    split_ifs at hi <;> omega
  · rw [vertex_eq_inr_inl_iff] at hv
    refine vertex_eq_inr_inl_iff.mpr ?_
    simp only [Fin.val_succ]
    split_ifs at hi <;> omega
  · rw [vertex_eq_inr_inr_iff] at hv
    refine vertex_eq_inr_inr_iff.mpr ?_
    simp only [id]
    split_ifs at hi <;> omega

private theorem vertex_castSucc (ha : (a : ℕ) = n + m) :
    vertex (m + 1) hK a.castSucc = .inr (.inl 0) :=
  vertex_eq_inr_inl_iff.mpr (.inl (by simp; omega))

private theorem vertex_succ (ha : (a : ℕ) = n + m) :
    vertex (m + 1) hK a.succ = .inr (.inl 0) :=
  vertex_eq_inr_inl_iff.mpr (.inr (by simp; omega))

end Contract

/-! ### Labellings constant along the arcs -/

-- The strands and the circles are detected by labellings, without following a path. Contracting a
-- pair of glued points removes a middle point. A labelling of the other points extends to it in one
-- way when an arc leads from it to another point, and freely when the contraction closes a circle.

/-- A labelling of the points of the glued graph is constant along the arcs of the planar
matching `z` that is glued across the middle. -/
private def IsLabeling (m : ℕ) (hK : K = n + m + (m + p)) (z : PlanarMatching K)
    (h : Fin n ⊕ Fin m ⊕ Fin p → L) : Prop :=
  ∀ u, h (vertex m hK (z.val.val u)) = h (vertex m hK u)

/-- A labelling of the points of a glued graph with `m + 1` middle points is a labelling of the
points other than the leftmost middle point, together with a label there. -/
private def splitMiddle :
    (Fin n ⊕ Fin (m + 1) ⊕ Fin p → L) ≃ (Fin n ⊕ Fin m ⊕ Fin p → L) × L where
  toFun h := (h ∘ addMiddle, h (.inr (.inl 0)))
  invFun t := Sum.elim (t.1 ∘ .inl)
    (Sum.elim (Fin.cons t.2 (t.1 ∘ .inr ∘ .inl)) (t.1 ∘ .inr ∘ .inr))
  left_inv h := by
    funext v
    rcases v with i | j | c
    · rfl
    · cases j using Fin.cases <;> rfl
    · rfl
  right_inv t := Prod.ext (funext fun v => by rcases v with i | j | c <;> rfl) rfl

private theorem splitMiddle_symm_comp_addMiddle (h : Fin n ⊕ Fin m ⊕ Fin p → L) (t : L) :
    splitMiddle.symm (h, t) ∘ addMiddle = h :=
  congrArg Prod.fst (splitMiddle.apply_symm_apply (h, t))

private theorem splitMiddle_symm_apply_zero (h : Fin n ⊕ Fin m ⊕ Fin p → L) (t : L) :
    splitMiddle.symm (h, t) (.inr (.inl 0)) = t :=
  congrArg Prod.snd (splitMiddle.apply_symm_apply (h, t))

section Contract

variable {hK : k + 2 = n + (m + 1) + (m + 1 + p)} {hk : k = n + m + (m + p)} {a : Fin (k + 1)}

/-- **Contracting a middle point.** A labelling is constant along the arcs of `z` exactly when it is
constant along the arcs of the contracted matching and the removed middle point has the label of the
point that the arc at `a` leads to. -/
private theorem isLabeling_succ_iff (ha : (a : ℕ) = n + m) {z : PlanarMatching (k + 2)}
    {h : Fin n ⊕ Fin (m + 1) ⊕ Fin p → L} :
    IsLabeling (m + 1) hK z h ↔
      IsLabeling m hk (z.contract a) (h ∘ addMiddle) ∧
        h (vertex (m + 1) hK (z.val.val a.castSucc)) = h (.inr (.inl 0)) := by
  have hl : vertex (m + 1) hK a.castSucc = .inr (.inl 0) := vertex_castSucc ha
  have hr : vertex (m + 1) hK a.succ = .inr (.inl 0) := vertex_succ ha
  constructor
  · refine fun hh => ⟨fun i => ?_, by rw [hh, hl]⟩
    simp only [Function.comp_apply, ← vertex_skipPair (hK := hK) ha, skipPair_contract_val]
    split_ifs with h₁ h₂
    · rw [hh, hr, ← hl, ← h₁, hh]
    · rw [hh, hl, ← hr, ← h₂, hh]
    · rw [hh]
  · rintro ⟨hh, h₀⟩
    have key (i : Fin k) : h (vertex (m + 1) hK (z.val.val (a.skipPair i))) =
        h (vertex (m + 1) hK (a.skipPair i)) := by
      have hi := hh i
      simp only [Function.comp_apply, ← vertex_skipPair (hK := hK) ha, skipPair_contract_val] at hi
      split_ifs at hi with h₁ h₂
      · rw [h₁, hl, ← h₀, z.val.apply_eq_of_apply_eq h₁]
      · rw [h₂, hr, ← h₀, hi]
      · exact hi
    intro u
    by_cases h₁ : u = a.castSucc
    · rw [h₁, h₀, hl]
    by_cases h₂ : u = a.succ
    · subst h₂
      by_cases h₃ : z.val.val a.succ = a.castSucc
      · rw [h₃, hl, hr]
      · obtain ⟨j, hj⟩ := Fin.exists_skipPair_eq a h₃ (z.val.apply_ne _)
        rw [← hj, ← key j, hj, z.val.apply_apply]
    · obtain ⟨i, rfl⟩ := Fin.exists_skipPair_eq a h₁ h₂
      exact key i

/-- The labellings with given labels `o` at the outer points are as many as those of the contracted
matching, times the number of labels if the contraction closes a circle. -/
private theorem natCard_isLabeling_succ (ha : (a : ℕ) = n + m) (z : PlanarMatching (k + 2))
    (o : Fin n ⊕ Fin p → L) :
    Nat.card {h : Fin n ⊕ Fin (m + 1) ⊕ Fin p → L //
        IsLabeling (m + 1) hK z h ∧ ∀ x, h (x.map id .inr) = o x} =
      Nat.card {h : Fin n ⊕ Fin m ⊕ Fin p → L //
        IsLabeling m hk (z.contract a) h ∧ ∀ x, h (x.map id .inr) = o x} *
        if z.val.val a.castSucc = a.succ then Nat.card L else 1 := by
  by_cases hz : z.val.val a.castSucc = a.succ
  · -- The two contracted points are joined to each other: the label at the middle point is free.
    rw [ite_eq_left hz, ← Nat.card_prod]
    refine Nat.card_congr ((splitMiddle.subtypeEquiv fun h => ?_).trans
      Equiv.prodSubtypeFstEquivSubtypeProd)
    rw [isLabeling_succ_iff (hk := hk) ha, hz, vertex_succ ha]
    simp [splitMiddle, addMiddle_map]
  · -- An arc joins the middle point to another point, whose label it must have.
    obtain ⟨j, hj⟩ := Fin.exists_skipPair_eq a (z.val.apply_ne _) hz
    have hv (h : Fin n ⊕ Fin (m + 1) ⊕ Fin p → L) :
        h (vertex (m + 1) hK (z.val.val a.castSucc)) = (h ∘ addMiddle) (vertex m hk j) := by
      rw [← hj, vertex_skipPair (hk := hk) ha, Function.comp_apply]
    rw [ite_eq_right hz, mul_one]
    refine Nat.card_congr
      { toFun := fun h => ⟨h.val ∘ addMiddle,
          ((isLabeling_succ_iff (hk := hk) ha).mp h.property.1).1,
          fun x => by rw [Function.comp_apply, addMiddle_map, h.property.2]⟩
        invFun := fun h => ⟨splitMiddle.symm (h.val, h.val (vertex m hk j)),
          (isLabeling_succ_iff (hk := hk) ha).mpr ⟨?_, ?_⟩, fun x => ?_⟩
        left_inv := fun h => Subtype.ext (splitMiddle.symm_apply_eq.mpr (Prod.ext rfl ?_))
        right_inv := fun h => Subtype.ext (splitMiddle_symm_comp_addMiddle _ _) }
    · rw [splitMiddle_symm_comp_addMiddle]
      exact h.property.1
    · exact (hv _).trans ((congrFun (splitMiddle_symm_comp_addMiddle _ _) _).trans
        (splitMiddle_symm_apply_zero _ _).symm)
    · rw [← addMiddle_map, ← Function.comp_apply (f := splitMiddle.symm _),
        splitMiddle_symm_comp_addMiddle, h.property.2]
    · exact (hv h.val).symm.trans ((isLabeling_succ_iff (hk := hk) ha).mp h.property.1).2

end Contract

/-- **Labels are carried along the strands**: a labelling constant along the arcs of `z` has the
same label at two outer points joined by the glued matching. -/
private theorem IsLabeling.apply_glueMiddle : ∀ (m : ℕ) {K : ℕ} (hK : K = n + m + (m + p))
    (z : PlanarMatching K) (h : Fin n ⊕ Fin m ⊕ Fin p → L), IsLabeling m hK z h →
      ∀ u, h (((finSumFinRevEquiv n p (n + p) rfl).symm
          ((glueMiddle m (cast hK z)).val.val u)).map id .inr) =
        h (((finSumFinRevEquiv n p (n + p) rfl).symm u).map id .inr)
  | 0, K, hK, z, h, hh, u => by
    obtain ⟨u, rfl⟩ := (finCongr (show K = n + p by omega)).surjective u
    rw [finCongr_apply, glueMiddle_zero, cast_cast, cast_apply_val_apply,
      ← vertex_zero (hK := hK), ← vertex_zero (hK := hK)]
    exact hh u
  | m + 1, K, hK, z, h, hh, u => by
    obtain rfl : K = n + m + (m + p) + 2 := by omega
    have := IsLabeling.apply_glueMiddle m rfl (z.contract ⟨n + m, by omega⟩) _
      ((isLabeling_succ_iff (hK := hK) rfl).mp hh).1 u
    rw [glueMiddle_succ, cast_cast, cast_refl, Equiv.refl_apply]
    simpa only [cast_refl, Equiv.refl_apply, Function.comp_apply, addMiddle_map] using this

/-- **Each circle carries a free label**: a labelling `o` of the outer points that is constant along
the arcs of the glued matching has `Nat.card L ^ c` extensions to a labelling constant along the
arcs of `z`, where `c` is the number of circles closed by the gluing. -/
private theorem natCard_isLabeling : ∀ (m : ℕ) {K : ℕ} (hK : K = n + m + (m + p))
    (z : PlanarMatching K) (o : Fin n ⊕ Fin p → L),
      (∀ u, o ((finSumFinRevEquiv n p (n + p) rfl).symm
          ((glueMiddle m (cast hK z)).val.val u)) =
        o ((finSumFinRevEquiv n p (n + p) rfl).symm u)) →
      Nat.card {h : Fin n ⊕ Fin m ⊕ Fin p → L //
        IsLabeling m hK z h ∧ ∀ x, h (x.map id .inr) = o x} =
        Nat.card L ^ glueMiddleCircles m (cast hK z)
  | 0, K, hK, z, o, ho => by
    rw [glueMiddleCircles_zero, pow_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun h h' => Subtype.ext (funext fun v => ?_)⟩,
      ⟨⟨Sum.elim (o ∘ .inl) (Sum.elim Fin.elim0 (o ∘ .inr)), fun u => ?_, fun x => ?_⟩⟩⟩
    · rcases v with i | j | c
      · exact (h.property.2 (.inl i)).trans (h'.property.2 (.inl i)).symm
      · exact j.elim0
      · exact (h.property.2 (.inr c)).trans (h'.property.2 (.inr c)).symm
    · have hx (x : Fin n ⊕ Fin p) : Sum.elim (o ∘ .inl) (Sum.elim Fin.elim0 (o ∘ .inr))
          (x.map id .inr) = o x := by rcases x with i | c <;> rfl
      rw [vertex_zero, vertex_zero, hx, hx, ← ho]
      simp
    · rcases x with i | c <;> rfl
  | m + 1, K, hK, z, o, ho => by
    obtain rfl : K = n + m + (m + p) + 2 := by omega
    rw [glueMiddle_succ, cast_cast, cast_refl, Equiv.refl_apply] at ho
    rw [natCard_isLabeling_succ (hk := rfl) (a := ⟨n + m, by omega⟩) rfl,
      natCard_isLabeling m rfl _ o (by simpa using ho), glueMiddleCircles_succ, pow_add]
    simp [pow_ite]

end PlanarMatching

namespace TLDiagram

open PlanarMatching PerfectMatching

variable {n m p q : ℕ}

/-! ### Labellings of a stack of two diagrams -/

private theorem vertex_castAdd (x : Fin n ⊕ Fin m) :
    vertex (n := n) (p := p) m rfl (Fin.castAdd (m + p) (finSumFinRevEquiv n m (n + m) rfl x)) =
      x.map _root_.id .inl := by
  rcases x with i | j
  · exact vertex_eq_inl_iff.mpr (by simp)
  · exact vertex_eq_inr_inl_iff.mpr (.inl (by simp; omega))

private theorem vertex_natAdd (y : Fin m ⊕ Fin p) :
    vertex (n := n) (p := p) m rfl (Fin.natAdd (n + m) (finSumFinRevEquiv m p (m + p) rfl y)) =
      .inr y := by
  rcases y with j | c
  · exact vertex_eq_inr_inl_iff.mpr (.inr (by simp))
  · exact vertex_eq_inr_inr_iff.mpr (by simp; omega)

/-- A labelling is constant along the arcs of the juxtaposed matchings of `f` and `g` exactly when
it is constant along the edges of the glued graph. -/
private theorem isLabeling_append_iff (f : TLDiagram n m) (g : TLDiagram m p) {L : Type*}
    {h : Fin n ⊕ Fin m ⊕ Fin p → L} :
    IsLabeling m rfl (f.matching.append g.matching) h ↔
      ∀ ⦃a b⦄, (f.rowMatching.glueGraph g.rowMatching).Adj a b → h a = h b := by
  simp only [glueGraph_adj_iff]
  constructor
  · rintro hh a b (⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
    · rw [← vertex_castAdd, ← vertex_castAdd, finSumFinRevEquiv_rowMatching_val,
        ← append_val_castAdd, hh]
    · rw [← vertex_natAdd, ← vertex_natAdd, finSumFinRevEquiv_rowMatching_val,
        ← append_val_natAdd, hh]
  · intro hh u
    induction u using Fin.addCases with
    | left u =>
      obtain ⟨x, rfl⟩ := (finSumFinRevEquiv n m (n + m) rfl).surjective u
      rw [append_val_castAdd, ← finSumFinRevEquiv_rowMatching_val, vertex_castAdd, vertex_castAdd]
      exact (hh (.inl ⟨x, rfl, rfl⟩)).symm
    | right u =>
      obtain ⟨y, rfl⟩ := (finSumFinRevEquiv m p (m + p) rfl).surjective u
      rw [append_val_natAdd, ← finSumFinRevEquiv_rowMatching_val, vertex_natAdd, vertex_natAdd]
      exact (hh (.inr ⟨y, rfl, rfl⟩)).symm

/-- The matching glued across the middle joins two positions exactly when the composite, read row by
row, joins the outer points at these positions. -/
private theorem finSumFinRevEquiv_symm_glueMiddle_append_val (f : TLDiagram n m)
    (g : TLDiagram m p) (u : Fin (n + p)) :
    (finSumFinRevEquiv n p (n + p) rfl).symm
        ((glueMiddle m (f.matching.append g.matching)).val.val u) =
      (f.comp g).rowMatching.val ((finSumFinRevEquiv n p (n + p) rfl).symm u) := by
  rw [Equiv.symm_apply_eq, finSumFinRevEquiv_rowMatching_val, matching_comp,
    Equiv.apply_symm_apply]

/-- **Labels are carried along the strands of a composite**: a labelling of a stack that is constant
along the arcs has the same label at two outer points joined by the composite. -/
private theorem apply_comp_rowMatching_val (f : TLDiagram n m) (g : TLDiagram m p) {L : Type*}
    {h : Fin n ⊕ Fin m ⊕ Fin p → L}
    (hh : ∀ ⦃a b⦄, (f.rowMatching.glueGraph g.rowMatching).Adj a b → h a = h b)
    (x : Fin n ⊕ Fin p) :
    h (((f.comp g).rowMatching.val x).map _root_.id .inr) = h (x.map _root_.id .inr) := by
  have := ((isLabeling_append_iff f g).mpr hh).apply_glueMiddle m rfl _ _
    (finSumFinRevEquiv n p (n + p) rfl x)
  simpa only [PlanarMatching.cast_refl, Equiv.refl_apply, Equiv.symm_apply_apply,
    finSumFinRevEquiv_symm_glueMiddle_append_val] using this

/-- **Each circle closed in the middle carries a free label**: labels `o` at the outer points that
are constant along the arcs of the composite have `Nat.card L ^ c` extensions to a labelling of the
stack constant along the arcs, where `c` is the number of circles closed in the middle. -/
private theorem natCard_labeling_stack (f : TLDiagram n m) (g : TLDiagram m p) {L : Type*}
    {o : Fin n ⊕ Fin p → L} (ho : ∀ x, o ((f.comp g).rowMatching.val x) = o x) :
    Nat.card {h : Fin n ⊕ Fin m ⊕ Fin p → L //
      (∀ ⦃a b⦄, (f.rowMatching.glueGraph g.rowMatching).Adj a b → h a = h b) ∧
        ∀ x, h (x.map _root_.id .inr) = o x} =
      Nat.card L ^ glueMiddleCircles m (f.matching.append g.matching) := by
  have := natCard_isLabeling m rfl (f.matching.append g.matching) o fun u => by
    simpa only [PlanarMatching.cast_refl, Equiv.refl_apply,
      finSumFinRevEquiv_symm_glueMiddle_append_val] using ho _
  simpa only [isLabeling_append_iff, PlanarMatching.cast_refl, Equiv.refl_apply] using this

/-! ### The strands and the circles of a composite -/

/-- **The strands of a composite.** The composite `f ≫ g`, with `g` stacked on top of `f`, joins two
outer boundary points exactly when they are distinct and a path along the arcs of `f` and `g`
connects them. The outer points are the bottom points of `f` and the top points of `g`, and the top
point `j` of `f` is glued to the bottom point `j` of `g`, both counted from the left. -/
theorem comp_rowMatching_val_eq_iff (f : TLDiagram n m) (g : TLDiagram m p)
    {x y : Fin n ⊕ Fin p} :
    (f.comp g).rowMatching.val x = y ↔
      x ≠ y ∧ (f.rowMatching.glueGraph g.rowMatching).Reachable
        (x.map _root_.id .inr) (y.map _root_.id .inr) := by
  constructor
  · rintro rfl
    refine ⟨((f.comp g).rowMatching.apply_ne x).symm, ?_⟩
    -- Label each point by its connected component.
    exact SimpleGraph.ConnectedComponent.exact (apply_comp_rowMatching_val f g
      (fun a b => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj) x).symm
  · rintro ⟨hne, hr⟩
    -- Mark the two ends of the arc of the composite at `x`, and extend the marking to the stack.
    have hcard := natCard_labeling_stack f g
      (o := fun y => y = x ∨ y = (f.comp g).rowMatching.val x) fun y => by
        rw [(f.comp g).rowMatching.apply_eq_comm, (f.comp g).rowMatching.val.injective.eq_iff,
          or_comm, eq_comm (b := y)]
    obtain ⟨⟨h, hh, ho⟩⟩ :=
      (Nat.card_pos_iff.mp ((Nat.pow_pos Nat.card_pos).trans_eq hcard.symm)).1
    have := hr.apply_eq_apply hh
    rw [ho, ho] at this
    exact ((this.mp (.inl rfl)).resolve_left hne.symm).symm

/-- If every bottom point of `D` lies on a through strand, each of them is joined to a top point. -/
private theorem exists_rowMatching_val_inl_eq_inr {D : TLDiagram n m} (h : D.through = n)
    (i : Fin n) : ∃ j, D.rowMatching.val (.inl i) = .inr j := by
  have hi := (D.bottomHalf_apply_eq_self_iff i).mp (by
    rw [HalfDiagram.val_eq_one_iff.mpr h, Equiv.Perm.one_apply])
  rcases hD : D.rowMatching.val (.inl i) with i' | j
  · have he := congrArg Fin.val (D.finSumFinRevEquiv_rowMatching_val (.inl i))
    have hc : finSumFinRevEquiv n m (n + m) rfl (.inl i) = i.castAdd m := Fin.ext (by simp)
    rw [hD, finSumFinRevEquiv_inl_val, hc] at he
    have := i'.isLt
    omega
  · exact ⟨j, rfl⟩

/-- **A string-injective diagram followed by its reflection is the identity up to circles**: if
every bottom point of `D` lies on a through strand, each strand of `D` going up from the bottom
comes back down along its mirror image. -/
theorem matching_comp_verticalReflect_of_through_eq {D : TLDiagram n m} (h : D.through = n) :
    (D.comp (verticalReflect n m D)).matching = PlanarMatching.nested n := by
  have key (i : Fin n) :
      (D.comp (verticalReflect n m D)).rowMatching.val (.inl i) = .inr i := by
    obtain ⟨j, hj⟩ := exists_rowMatching_val_inl_eq_inr h i
    have hj' : D.rowMatching.val (.inr j) = .inl i := by rw [← hj, PerfectMatching.apply_apply]
    refine (comp_rowMatching_val_eq_iff _ _).mpr ⟨by simp, ?_⟩
    have h₁ : (D.rowMatching.glueGraph (verticalReflect n m D).rowMatching).Adj
        (.inl i) (.inr (.inl j)) := by simp [hj]
    have h₂ : (D.rowMatching.glueGraph (verticalReflect n m D).rowMatching).Adj
        (.inr (.inl j)) (.inr (.inr i)) := by simp [hj']
    exact h₁.reachable.trans h₂.reachable
  rw [← matching_id, ← rowMatching_eq_rowMatching_iff]
  refine Subtype.ext (Equiv.ext fun x => ?_)
  rcases x with i | i
  · rw [key, id_rowMatching_val, Sum.swap_inl]
  · rw [id_rowMatching_val, Sum.swap_inr, ← key i, PerfectMatching.apply_apply]

/-- **String-injective diagrams can be cancelled on the right**, up to circles: if every bottom
point of `g` lies on a through strand, the matching of `f ≫ g` determines the matching of `f`. -/
theorem matching_comp_eq_matching_comp_iff_of_through_eq {f f' : TLDiagram n m}
    {g : TLDiagram m p} (hg : g.through = m) :
    (f.comp g).matching = (f'.comp g).matching ↔ f.matching = f'.matching := by
  have key (d : TLDiagram n m) :
      ((d.comp g).comp (verticalReflect m p g)).matching = d.matching := by
    rw [comp_assoc, matching_comp, matching_comp_verticalReflect_of_through_eq hg,
      PlanarMatching.glueMiddle_append_nested]
  refine ⟨fun h => ?_, fun h => by rw [matching_comp, matching_comp, h]⟩
  rw [← key f, ← key f', matching_comp, h, ← matching_comp]

/-- **The circles closed by a gluing are the closed components**: contracting the pairs of glued
points of `f` and `g` one after the other closes one circle for each connected component of the
stack all of whose points lie in the middle row. -/
theorem glueMiddleCircles_append_eq_ncard_closedComponents (f : TLDiagram n m)
    (g : TLDiagram m p) :
    glueMiddleCircles m (f.matching.append g.matching) =
      (f.rowMatching.closedComponents g.rowMatching).ncard := by
  -- Both numbers count the markings of the stack that vanish at the outer points.
  have h₁ := natCard_labeling_stack f g (o := fun _ => False) fun _ => rfl
  have h₂ := natCard_labeling_eq_pow_ncard_closedComponents (D := f.rowMatching)
    (E := g.rowMatching) (o := fun _ => False) fun _ _ _ => rfl
  rw [h₁, Nat.card_eq_fintype_card, Fintype.card_prop] at h₂
  exact Nat.pow_right_injective le_rfl h₂

/-- **The circles of a composite.** The circles of `f ≫ g` are those of `f`, those of `g` and the
closed components formed in the middle: the connected components of the stack all of whose points
lie in the middle row. -/
theorem circles_comp_eq_add_ncard_closedComponents (f : TLDiagram n m) (g : TLDiagram m p) :
    (f.comp g).circles =
      f.circles + g.circles + (f.rowMatching.closedComponents g.rowMatching).ncard := by
  rw [circles_comp, glueMiddleCircles_append_eq_ncard_closedComponents]

/-- **Both ways of stacking three diagrams close the same number of circles.** The circles closed by
gluing `f` to `g`, and then the composite to `h`, are as many as those closed by gluing `g` to `h`,
and then `f` to the composite. -/
theorem ncard_closedComponents_add_ncard_closedComponents_comp (f : TLDiagram n m)
    (g : TLDiagram m p) (h : TLDiagram p q) :
    (f.rowMatching.closedComponents g.rowMatching).ncard +
        ((f.comp g).rowMatching.closedComponents h.rowMatching).ncard =
      (g.rowMatching.closedComponents h.rowMatching).ncard +
        (f.rowMatching.closedComponents (g.comp h).rowMatching).ncard := by
  have := congrArg circles (comp_assoc f g h)
  simp only [circles_comp_eq_add_ncard_closedComponents] at this
  omega

/-- Stacking the cap on top of the cup closes the two middle points up into a single circle. This
circle is one edge of the stack and not a cycle, which has at least three points. -/
example : (cup.rowMatching.closedComponents cap.rowMatching).ncard = 1 ∧
    ∀ v (w : (cup.rowMatching.glueGraph cap.rowMatching).Walk v v), ¬w.IsCycle := by
  refine ⟨?_, fun v w hw => ?_⟩
  · have h := congrArg circles cup_comp_cap
    rw [circles_comp_eq_add_ncard_closedComponents] at h
    simpa using h
  · have := hw.three_le_length.trans hw.length_le_natCard
    simp at this

end TLDiagram

end TauCeti
