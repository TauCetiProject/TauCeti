/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Generator
public import TauCeti.Combinatorics.PlanarMatching.Through
import TauCeti.Combinatorics.PlanarMatching.CornerDrag

/-!
# Factoring Temperley–Lieb diagrams at an innermost arc, and the tower decomposition

An arc of a Temperley–Lieb diagram joining two adjacent boundary points can be split off the
diagram as a cap or a cup:

* if the bottom points `a` and `a + 1` of `f : a + 2 + b → m` are joined, then `f` is the cap on
  these two points, with `a` straight strands on its left and `b` on its right, followed by a
  diagram `a + b → m` (`TauCeti.TLDiagram.exists_eq_tensor_cap_comp`). Some two adjacent bottom
  points are joined unless every bottom point is the end of a through strand
  (`TauCeti.TLDiagram.exists_eq_tensor_cap_comp_of_through_ne`);
* dually, if two adjacent top points are joined, `f` is a diagram followed by a cup on them
  (`TauCeti.TLDiagram.exists_eq_comp_tensor_cup`). Some two adjacent top points are joined unless
  every top point is the end of a through strand
  (`TauCeti.TLDiagram.exists_eq_comp_tensor_cup_of_through_ne`);
* if the bottom-right point is joined to the top-right point, `f` is a diagram with a straight
  strand on its right (`TauCeti.TLDiagram.exists_eq_tensor_id_one`).

Together with the innermost arc lemma `TauCeti.PlanarMatching.exists_le_val_apply_eq_val_add_one`
these give the **tower decomposition** of the diagrams on `n + 2` strands
(`TauCeti.TLDiagCat.exists_eq_whiskerRight_or_exists_eq_whiskerRight_comp_e_comp_whiskerRight`):
either the last strand is straight, and the diagram is `g ▷ of 1` for a diagram `g` on `n + 1`
strands, or the diagram is `g ▷ of 1 ≫ e (n + 2) (Fin.last n) ≫ h ▷ of 1` for diagrams `g` and `h`
on `n + 1` strands. This is the diagram counterpart of the tower normal form of the presented
Temperley–Lieb algebra,
`TauCeti.TemperleyLieb.span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top`, and it shows that
the Temperley–Lieb generators generate the diagram algebras.

## Implementation notes

An arc at the two rightmost bottom points is a cap juxtaposed on the right, by
`TauCeti.PlanarMatching.insertAdjacentArcEquiv`. An arc at the bottom points `a`, `a + 1` is moved
there by dragging the `b` bottom corners on its right up to the top boundary, which relabels no
boundary point (`TauCeti.TLDiagram.dragRight`), and the cap is carried back down along the
naturality of corner-dragging, `TauCeti.TLDiagram.dragRight_symm_comp`. Cups follow by vertical
reflection. In the tower decomposition, a diagram whose last strand is not straight factors
through `n` points at an innermost cap or cup, and dragging the corners of the two factors turns
the factorization into one through the last generator.

## References

* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §2.8.
* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §2.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace TLDiagram

open PlanarMatching

variable {n m a b : ℕ}

/-- **Splitting off a straight strand.** A diagram `n + 1 → m + 1` that joins its bottom-right
point to its top-right point is a diagram `n → m` with a straight strand on its right. -/
theorem exists_eq_tensor_id_one (f : TLDiagram (n + 1) (m + 1))
    (h : (f.matching.val.val ⟨n, by omega⟩ : ℕ) = n + 1) :
    ∃ g : TLDiagram n m, f = g.tensor (id 1) := by
  let x : PlanarMatching (n + 2 + m) := f.matching.cast (by omega)
  have hx : (x.val.val ⟨n, by omega⟩ : ℕ) = n + 1 := by
    rw [coe_cast_val_apply_mk]
    exact h
  refine ⟨⟨(x.cast (by omega : n + 2 + m = (n + m) + 2)).contract ⟨n, by omega⟩, f.circles⟩, ?_⟩
  ext : 1
  · rw [matching_tensor, matching_id]
    have key := insertBlock_nested_one_contract_cast x hx
    refine PlanarMatching.ext fun ⟨i, hi⟩ => Fin.ext ?_
    rw [coe_cast_val_apply_mk, key, coe_cast_val_apply_mk]
  · simp

private theorem tensor_cap_tensor_id_succ :
    ((((id a).tensor cap).tensor (id b)).tensor (id 1) :
        TLDiagram (a + 2 + (b + 1)) (a + (b + 1))) =
      ((id a).tensor cap).tensor (id (b + 1)) := by
  rw [tensor_assoc, id_tensor_id]
  -- The type ascription above and the remaining `cast` rely on `a + 2 + (b + 1)` and
  -- `a + 2 + b + 1` being equal by definition (`Nat.add` reduces on its second argument), so the
  -- `cast` is along a reflexive equation and is the identity.
  exact DFunLike.congr_fun (cast_refl _ _) _

/-- **Splitting off an innermost cap.** A diagram `a + 2 + b → m` that joins its bottom points `a`
and `a + 1` is the cap on these two points, with `a` straight strands on its left and `b` on its
right, followed by a diagram `a + b → m`. -/
theorem exists_eq_tensor_cap_comp (f : TLDiagram (a + 2 + b) m)
    (h : (f.matching.val.val ⟨a, by omega⟩ : ℕ) = a + 1) :
    ∃ g : TLDiagram (a + b) m, f = (((id a).tensor cap).tensor (id b)).comp g := by
  induction b generalizing m with
  | zero =>
    obtain ⟨y, key⟩ : ∃ y : PlanarMatching (a + m), y.insertBlock (nested 1) = f.matching :=
      ⟨_, by simpa only [insertAdjacentArcEquiv_apply_val] using
        congrArg Subtype.val ((insertAdjacentArcEquiv a m).apply_symm_apply ⟨f.matching, h⟩)⟩
    let g : TLDiagram a m := ⟨y, f.circles⟩
    refine ⟨g, ?_⟩
    have hg : ((id a).tensor cap).comp g = g.tensor cap := by
      simpa using tensor_comp_tensor (id a) cap g (id 0)
    rw [tensor_id_zero, hg]
    ext : 1
    · rw [matching_tensor, cap_matching]
      refine PlanarMatching.ext fun ⟨i, hi⟩ => Fin.ext ?_
      rw [coe_cast_val_apply_mk]
      simp only [g, key]
    · simp [g]
  | succ b ih =>
    obtain ⟨g, hg⟩ := ih (dragRight (a + 2 + b) m f) (by simpa [coe_cast_val_apply_mk] using h)
    refine ⟨(dragRight (a + b) m).symm g, ?_⟩
    rw [← (dragRight (a + 2 + b) m).symm_apply_apply f, hg, dragRight_symm_comp,
      tensor_cap_tensor_id_succ]
    -- The two sides differ only in the size `a + 0 + b`, which is `a + b` by definition.
    rfl

/-- **Splitting off an innermost cup.** A diagram `m → a + 2 + b` that joins its top points `a`
and `a + 1`, counted from the left, is a diagram `m → a + b` followed by the cup on these two
points, with `a` straight strands on its left and `b` on its right. In the counterclockwise
numbering these top points are `m + b + 1` and `m + b`. -/
theorem exists_eq_comp_tensor_cup (f : TLDiagram m (a + 2 + b))
    (h : (f.matching.val.val ⟨m + b, by omega⟩ : ℕ) = m + b + 1) :
    ∃ g : TLDiagram m (a + b), f = g.comp (((id a).tensor cup).tensor (id b)) := by
  have h' : (f.matching.val.val ⟨m + b + 1, by omega⟩ : ℕ) = m + b := by
    have hx : f.matching.val.val ⟨m + b, by omega⟩ = ⟨m + b + 1, by omega⟩ := Fin.ext h
    have := f.matching.val.prop.involutive ⟨m + b, by omega⟩
    rw [hx] at this
    rw [this]
  obtain ⟨g, hg⟩ := exists_eq_tensor_cap_comp (verticalReflect m (a + 2 + b) f) (by
    rw [coe_verticalReflect_matching_val_apply]
    simp only [show m + (a + 2 + b) - 1 - a = m + b + 1 by omega, h']
    omega)
  refine ⟨verticalReflect (a + b) m g, ?_⟩
  apply (verticalReflect m (a + 2 + b)).injective
  have hcup : verticalReflect a (a + 2) ((id a).tensor cup) = (id a).tensor cap := by
    simpa using verticalReflect_tensor (id a) cup
  rw [hg, verticalReflect_comp, verticalReflect_verticalReflect, verticalReflect_tensor, hcup,
    verticalReflect_id]

/-- **A diagram with fewer through strands than top points ends with a cup.** It is a diagram to two
points fewer, followed by the cup on two adjacent top points, with straight strands on both
sides. By `TauCeti.TLDiagram.through_le_bottom` this covers the diagrams with more top points than
bottom points. -/
theorem exists_eq_comp_tensor_cup_of_through_ne (f : TLDiagram n m) (hf : f.through ≠ m) :
    ∃ (a b : ℕ) (h : a + 2 + b = m) (g : TLDiagram n (a + b)),
      f = TLDiagram.cast rfl h (g.comp (((id a).tensor cup).tensor (id b))) := by
  obtain ⟨⟨i, hi⟩, h⟩ := f.topHalf.exists_val_apply_eq_val_add_one hf
  rw [topHalf_apply] at h
  split_ifs at h with hn
  · simp only at h hn
    obtain ⟨b, rfl⟩ : ∃ b, i + 2 + b = m := ⟨m - (i + 2), by omega⟩
    simp only [show n + (i + 2 + b) - 1 - i = n + b + 1 by omega] at h hn
    have hx : f.matching.val.val ⟨n + b + 1, by omega⟩ = ⟨n + b, by omega⟩ := Fin.ext (by
      simp only
      omega)
    have h' := f.matching.val.prop.involutive ⟨n + b + 1, by omega⟩
    rw [hx] at h'
    obtain ⟨g, hg⟩ := exists_eq_comp_tensor_cup f (congrArg Fin.val h')
    exact ⟨i, b, rfl, g, by simpa using hg⟩
  · simp at h

/-- **A diagram with fewer through strands than bottom points starts with a cap.** It is the cap on
two adjacent bottom points, with straight strands on both sides, followed by a diagram from two
points fewer. By `TauCeti.TLDiagram.through_le_top` this covers the diagrams with more bottom points
than top points. -/
theorem exists_eq_tensor_cap_comp_of_through_ne (f : TLDiagram n m) (hf : f.through ≠ n) :
    ∃ (a b : ℕ) (h : a + 2 + b = n) (g : TLDiagram (a + b) m),
      f = TLDiagram.cast h rfl ((((id a).tensor cap).tensor (id b)).comp g) := by
  obtain ⟨a, b, rfl, g, hg⟩ :=
    exists_eq_comp_tensor_cup_of_through_ne (verticalReflect n m f) (by simpa using hf)
  refine ⟨a, b, rfl, verticalReflect m (a + b) g, (verticalReflect (a + 2 + b) m).injective ?_⟩
  have hcap : verticalReflect (a + 2) (a + 0) ((id a).tensor cap) = (id a).tensor cup := by
    simpa using verticalReflect_tensor (id a) cap
  rw [hg, cast_refl, cast_refl, Equiv.refl_apply, Equiv.refl_apply, verticalReflect_comp,
    verticalReflect_tensor, hcap, verticalReflect_id]
  -- The two sides differ only in the size `a + 0 + b`, which is `a + b` by definition.
  exact congrArg (TLDiagram.comp · _) (verticalReflect_verticalReflect g).symm

/-- A diagram on `n + 2` strands that does not join its bottom-right point to its top-right point
factors through `n` points. -/
private theorem exists_comp_eq_of_ne (D : TLDiagram (n + 2) (n + 2))
    (hD : (D.matching.val.val ⟨n + 1, by omega⟩ : ℕ) ≠ n + 2) :
    ∃ (X : TLDiagram (n + 2) n) (Y : TLDiagram n (n + 2)), X.comp Y = D := by
  set x := D.matching
  have hp : (x.val.val ⟨n + 1, by omega⟩ : ℕ) ≠ n + 1 := x.coe_val_apply_ne _
  rcases Nat.lt_or_gt_of_ne hp with hlt | hgt
  · -- The bottom-right point lies on a cap: an innermost cap of the bottom boundary splits off.
    obtain ⟨c, -, hc₂, hc⟩ := x.exists_le_val_apply_eq_val_add_one
      (a := x.val.val ⟨n + 1, by omega⟩) (by
        rw [x.val.prop.involutive]
        exact Fin.lt_def.mpr hlt)
    rw [x.val.prop.involutive] at hc₂
    simp only at hc₂
    have h₁ : n + 2 = c + 2 + (n - c) := by omega
    obtain ⟨g, hg⟩ := exists_eq_tensor_cap_comp (TLDiagram.cast h₁ rfl D) (by
      rw [matching_cast, coe_cast_val_apply_mk]
      exact hc)
    have h₂ : c + 0 + (n - c) = n := by omega
    refine ⟨cast h₁.symm h₂ (((id c).tensor cap).tensor (id (n - c))), cast h₂ rfl g, ?_⟩
    rw [cast_comp_cast, ← hg, cast_cast, cast_refl, Equiv.refl_apply]
  · -- The bottom-right point is joined to a top point other than the top-right one: the top
    -- points in between carry an innermost cup.
    have hgt' : n + 2 < (x.val.val ⟨n + 1, by omega⟩ : ℕ) := by omega
    have hmem := x.val_apply_mem_Ioo (a := ⟨n + 1, by omega⟩) (b := ⟨n + 2, by omega⟩)
      (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr hgt')
    have hr₁ := Fin.lt_def.mp hmem.1
    have hr : (x.val.val ⟨n + 2, by omega⟩ : ℕ) ≠ n + 2 := x.coe_val_apply_ne _
    simp only at hr₁
    obtain ⟨c, hc₁, -, hc⟩ := x.exists_le_val_apply_eq_val_add_one
      (a := ⟨n + 2, by omega⟩) (Fin.lt_def.mpr (by simp only; omega))
    have hc₁' := Fin.le_def.mp hc₁
    simp only at hc₁'
    have h₁ : n + 2 = (n - (c - (n + 2))) + 2 + (c - (n + 2)) := by omega
    obtain ⟨g, hg⟩ := exists_eq_comp_tensor_cup (TLDiagram.cast rfl h₁ D) (by
      rw [matching_cast, coe_cast_val_apply_mk]
      simp only [show n + 2 + (c - (n + 2)) = c by omega]
      exact hc)
    have h₂ : n - (c - (n + 2)) + 0 + (c - (n + 2)) = n := by omega
    refine ⟨cast rfl h₂ g, cast h₂ h₁.symm (((id _).tensor cup).tensor (id _)), ?_⟩
    rw [cast_comp_cast, ← hg, cast_cast, cast_refl, Equiv.refl_apply]

end TLDiagram

namespace TLDiagCat

variable {n : ℕ}

/-- **The tower decomposition of diagrams.** Every diagram on `n + 2` strands either has a straight
last strand, and is then a diagram on `n + 1` strands with a straight strand on its right, or is
`g ▷ of 1 ≫ e (n + 2) (Fin.last n) ≫ h ▷ of 1` for diagrams `g` and `h` on `n + 1` strands. -/
theorem exists_eq_whiskerRight_or_exists_eq_whiskerRight_comp_e_comp_whiskerRight
    (f : of (n + 2) ⟶ of (n + 2)) :
    (∃ g : of (n + 1) ⟶ of (n + 1), f = g ▷ of 1) ∨
      ∃ g h : of (n + 1) ⟶ of (n + 1), f = g ▷ of 1 ≫ e (n + 2) (Fin.last n) ≫ h ▷ of 1 := by
  by_cases hD : (f.diagram.matching.val.val ⟨n + 1, by dsimp; omega⟩ : ℕ) = n + 2
  · obtain ⟨g, hg⟩ := TLDiagram.exists_eq_tensor_id_one f.diagram hD
    exact .inl ⟨Hom.mk g, hom_ext hg⟩
  · obtain ⟨X, Y, hXY⟩ := TLDiagram.exists_comp_eq_of_ne f.diagram hD
    set A := TLDiagram.dragRight (n + 1) n X
    set B := (TLDiagram.dragRight n (n + 1)).symm Y
    have hX : X = (A.tensor (.id 1)).comp ((TLDiagram.id n).tensor .cap) := by
      rw [← TLDiagram.dragRight_symm_eq_comp, Equiv.symm_apply_apply]
    have hY : Y = ((TLDiagram.id n).tensor .cup).comp (B.tensor (.id 1)) := by
      rw [← TLDiagram.dragRight_eq_comp, Equiv.apply_symm_apply]
    refine .inr ⟨Hom.mk A, Hom.mk B, hom_ext ?_⟩
    rw [← hXY, hX, hY]
    simp only [diagram_comp, diagram_whiskerRight, e_last, diagram_whiskerLeft, diagram_cap,
      diagram_cup]
    rw [TLDiagram.comp_assoc, ← TLDiagram.comp_assoc ((TLDiagram.id n).tensor TLDiagram.cap),
      TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]

end TLDiagCat

end TauCeti
