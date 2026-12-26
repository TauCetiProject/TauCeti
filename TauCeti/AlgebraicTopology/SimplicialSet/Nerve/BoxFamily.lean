/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterInduction
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.BoxAnodyne
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.BoxParameters
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Anodyne

/-!
# The parameter family of a box

The simultaneous boxes of Liu–Zheng form a simplicial family. Over any simplex in
the union of the boxes there is a least allowed parameter. Thus the nerve of the
allowed parameters includes in the parameter square by an anodyne extension.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.30 and Lemma 5.35.
-/

open CategoryTheory MonoidalCategory SSet Simplicial

universe u

namespace CategoryTheory.nerve

attribute [local instance high] Preorder.smallCategory

variable (P : Type u) [LinearOrder P] [OrderTop P] [OrderBot P]

/-- The parameters over a chain are the boxes containing both its endpoints. -/
@[expose]
public def boxFamily :
    ParameterFamily (nerve (Set.Iic (UpperSet.Ici (⊤ : P × P)))) (nerve (P × P)) where
  fiber {n} s := boxParameterNerve (s.obj 0) (s.obj (Fin.last n.unop.len))
  mono _ s := boxParameterNerve_mono
    (s.monotone (Fin.zero_le _)) (s.monotone (Fin.le_last _))

/-- The simultaneous box subcomplex of the parameter square times the lattice nerve. -/
@[expose]
public def simultaneousBoxes :
    (nerve (P × P) ⊗ nerve (Set.Iic (UpperSet.Ici (⊤ : P × P)))).Subcomplex :=
  (boxFamily P).region (upperSetBoxNerve P) ⊥

variable {P} {n : ℕ} {s : (nerve (Set.Iic (UpperSet.Ici (⊤ : P × P)))) _⦋n⦌}

/-- All upper sets in the chain must belong to every indicated box. -/
public lemma mem_simultaneousBoxes_iff (p : (nerve (P × P)) _⦋n⦌) :
    (p, s) ∈ (simultaneousBoxes P).obj _ ↔
      ∀ i j, upperSetBoxLower P (p.obj i) ≤ s.obj j ∧ s.obj j ≤ upperSetBoxUpper P (p.obj i) := by
  constructor
  · intro h i j
    have hi := (mem_boxParameterNerve_iff p).mp (h.2.resolve_left (by simp)) i
    exact ⟨hi.1.trans (s.monotone (Fin.zero_le _)), (s.monotone (Fin.le_last _)).trans hi.2⟩
  · intro h
    refine ⟨⟨p.obj 0, h 0⟩, Or.inr ((mem_boxParameterNerve_iff p).mpr ?_)⟩
    exact fun i => ⟨(h i 0).1, (h i (Fin.last n)).2⟩

variable [Finite P]

/-- Every vertex of the lattice belongs to a box. -/
public lemma mem_upperSetBoxNerve_vertex
    (x : (nerve (Set.Iic (UpperSet.Ici (⊤ : P × P)))) _⦋0⦌) :
    x ∈ (upperSetBoxNerve P).obj _ := by
  obtain ⟨i, hi⟩ := upperSetBox_cover (x.obj 0)
  exact (mem_intervalCover_iff x).mpr ⟨(i, ⊤), hi⟩

/-- The inclusion of each parameter subcomplex over a simplex in the box union is
anodyne. -/
public lemma anodyneExtensions_boxFamily (hs : s ∈ (upperSetBoxNerve P).obj _) :
    anodyneExtensions ((boxFamily P).fiber s).ι := by
  have h : (boxParameters (s.obj 0) (s.obj (Fin.last n))).Nonempty :=
    (mem_intervalCover_iff _).mp hs
  obtain ⟨_, ha⟩ := exists_isLeast_boxParameters h
  exact anodyneExtensions_range_nerveMap_subtype ha

/-- Only finitely many parameter subcomplexes occur. -/
public lemma finite_boxFamily_fibers (P : Type u) [LinearOrder P] [OrderTop P]
    [OrderBot P] [Finite P] :
    ((boxFamily P).fibers (upperSetBoxNerve P)).Finite := by
  have := finite_upperSetBoxes P
  refine (Set.finite_range (Function.uncurry (boxParameterNerve (P := P)))).subset ?_
  rintro _ ⟨n, x, -, rfl⟩
  exact ⟨(x.obj 0, x.obj (Fin.last n.unop.len)), rfl⟩

end CategoryTheory.nerve
