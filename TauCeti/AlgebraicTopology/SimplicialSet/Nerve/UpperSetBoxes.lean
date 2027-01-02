/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Minimal

/-!
# An interval cover of the nonempty upper sets of a grid

Order nonempty upper sets of `P × P` by reverse inclusion. A pair `(p,q)` specifies
a box whose lower bound is the union of the two strips starting at `p` and `q`, and
whose upper bound is the union of the corresponding segments along the top edges.
The boxes with `q = ⊤` already cover the vertices, by taking `p` to be the minimum
first coordinate of a point of the upper set.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.30, Remark 5.31 and Lemmas 5.34 and 6.8.
-/

@[expose] public section

universe u

namespace CategoryTheory.nerve

/-- The lattice of nonempty upper sets of a finite square is finite. -/
lemma finite_upperSetBoxes (P : Type u) [Preorder P] [OrderTop P] [Finite P] :
    Finite (Set.Iic (UpperSet.Ici (⊤ : P × P))) := by
  let : Finite (UpperSet (P × P)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  infer_instance

section

variable (P : Type u) [Preorder P] [OrderTop P]

/-- The common endpoint formula, parametrized by the fixed boundary coordinate. -/
def upperSetBoxEndpoint (t : P) : P × P →o Set.Iic (UpperSet.Ici (⊤ : P × P)) where
  toFun p := ⟨UpperSet.Ici (p.1, t) ⊓ UpperSet.Ici (t, p.2),
    inf_le_left.trans (UpperSet.le_Ici.mpr (show (p.1, t) ≤ ⊤ from le_top))⟩
  monotone' := by
    intro p q h
    change UpperSet.Ici (p.1, t) ⊓ UpperSet.Ici (t, p.2) ≤
      UpperSet.Ici (q.1, t) ⊓ UpperSet.Ici (t, q.2)
    exact inf_le_inf (UpperSet.le_Ici.mpr (show (p.1, t) ≤ (q.1, t) from ⟨h.1, le_rfl⟩))
      (UpperSet.le_Ici.mpr (show (t, p.2) ≤ (t, q.2) from ⟨le_rfl, h.2⟩))

/-- The right endpoint `η(p,q)` of the box indexed by `(p,q)`. -/
def upperSetBoxUpper : P × P →o Set.Iic (UpperSet.Ici (⊤ : P × P)) :=
  upperSetBoxEndpoint P ⊤

/-- The upper endpoints in the final row. -/
def upperSetBoxUpperTop : P →o Set.Iic (UpperSet.Ici (⊤ : P × P)) :=
  (upperSetBoxUpper P).comp (OrderHom.id.prod (OrderHom.const P ⊤))

variable [OrderBot P]

/-- The left endpoint `ξ(p,q)` of the box indexed by `(p,q)`. -/
def upperSetBoxLower : P × P →o Set.Iic (UpperSet.Ici (⊤ : P × P)) :=
  upperSetBoxEndpoint P ⊥

/-- The lower endpoints in the final row. -/
def upperSetBoxLowerTop : P →o Set.Iic (UpperSet.Ici (⊤ : P × P)) :=
  (upperSetBoxLower P).comp (OrderHom.id.prod (OrderHom.const P ⊤))

end

section

variable {P : Type u} [Preorder P] [OrderTop P]
  {x : Set.Iic (UpperSet.Ici (⊤ : P × P))} {p : P × P}

/-- The two terminal-edge points detect the upper bound of a box. -/
lemma le_upperSetBoxUpper_iff :
    x ≤ upperSetBoxUpper P p ↔ (p.1, ⊤) ∈ x.val ∧ (⊤, p.2) ∈ x.val := by
  change x.val ≤ UpperSet.Ici (p.1, ⊤) ⊓ UpperSet.Ici (⊤, p.2) ↔ _
  rw [le_inf_iff, UpperSet.le_Ici, UpperSet.le_Ici]

lemma le_upperSetBoxUpperTop_iff {i : P} :
    x ≤ upperSetBoxUpperTop P i ↔ (i, ⊤) ∈ x.val := by
  change x ≤ upperSetBoxUpper P (i, ⊤) ↔ _
  rw [le_upperSetBoxUpper_iff]
  exact and_iff_left (UpperSet.le_Ici.mp x.property)

variable [OrderBot P]

/-- The lower bound says that every point belongs to one of the two strips. -/
lemma upperSetBoxLower_le_iff :
    upperSetBoxLower P p ≤ x ↔ ∀ z ∈ x.val, p.1 ≤ z.1 ∨ p.2 ≤ z.2 := by
  change (x.val : Set (P × P)) ⊆
    Set.Ici (p.1, ⊥) ∪ Set.Ici (⊥, p.2) ↔ _
  simp only [Set.subset_def, Set.mem_union, SetLike.mem_coe, Set.mem_Ici,
    Prod.le_def, bot_le, and_true, true_and]

/-- Every lower endpoint lies below every upper endpoint, even for different boxes. -/
lemma upperSetBoxLower_le_upperSetBoxUpper (p q : P × P) :
    upperSetBoxLower P p ≤ upperSetBoxUpper P q :=
  le_upperSetBoxUpper_iff.mpr ⟨Or.inr ⟨bot_le, le_top⟩, Or.inl ⟨le_top, bot_le⟩⟩

lemma upperSetBox_lowerTop_le_upperTop (i j : P) :
    upperSetBoxLowerTop P j ≤ upperSetBoxUpperTop P i :=
  upperSetBoxLower_le_upperSetBoxUpper (j, ⊤) (i, ⊤)

/-- A monotone change of index carries each box into the corresponding box by
upward closure of the direct image, as in Liu–Zheng, Remark 5.31. -/
lemma upperSetBox_reindex {R : Type*} [Preorder R] [OrderTop R] [OrderBot R] (d : P →o R)
    (hx : x ∈ Set.Icc (upperSetBoxLower P p) (upperSetBoxUpper P p)) :
    upperClosure (d.prodMap d '' (x.val : Set (P × P))) ∈
      Set.Icc (upperSetBoxLower R (d.prodMap d p)).val
        (upperSetBoxUpper R (d.prodMap d p)).val := by
  constructor
  · intro z hz
    obtain ⟨_, ⟨a, ha, rfl⟩, hz⟩ := mem_upperClosure.mp hz
    rcases upperSetBoxLower_le_iff.mp hx.1 a ha with h | h
    · exact Or.inl ⟨(d.monotone h).trans hz.1, bot_le⟩
    · exact Or.inr ⟨bot_le, (d.monotone h).trans hz.2⟩
  · obtain ⟨hl, hr⟩ := le_upperSetBoxUpper_iff.mp hx.2
    change _ ≤ UpperSet.Ici (d p.1, (⊤ : R)) ⊓ UpperSet.Ici ((⊤ : R), d p.2)
    rw [le_inf_iff, UpperSet.le_Ici, UpperSet.le_Ici]
    exact ⟨mem_upperClosure.mpr ⟨_, ⟨_, hl, rfl⟩, ⟨le_rfl, le_top⟩⟩,
      mem_upperClosure.mpr ⟨_, ⟨_, hr, rfl⟩, ⟨le_top, le_rfl⟩⟩⟩

end

/-- The final row of boxes already covers the entire lattice of nonempty upper sets. -/
lemma upperSetBox_cover {P : Type u} [Preorder P] [OrderTop P] [OrderBot P]
    [Std.Total (α := P) (· ≤ ·)] [WellFoundedLT P]
    (x : Set.Iic (UpperSet.Ici (⊤ : P × P))) :
    ∃ i : P, upperSetBoxLowerTop P i ≤ x ∧ x ≤ upperSetBoxUpperTop P i := by
  obtain ⟨a, ha, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ x.val) Prod.fst
    ⟨⊤, UpperSet.le_Ici.mp x.property⟩
  refine ⟨a.1, upperSetBoxLower_le_iff.mpr ?_, le_upperSetBoxUpperTop_iff.mpr ?_⟩
  · intro z hz
    exact Or.inl ((total_of (· ≤ ·) a.1 z.1).elim id (hmin hz))
  · exact x.val.upper (show a ≤ (a.1, ⊤) from ⟨le_rfl, le_top⟩) ha

end CategoryTheory.nerve
