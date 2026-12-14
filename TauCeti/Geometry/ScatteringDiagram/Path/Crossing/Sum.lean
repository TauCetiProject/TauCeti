/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Additive crossing sums

An admissible polygonal path pairs with a family of additive wall coefficients
by summing the signed coefficient of each crossing. A full affine hyperplane
contributes the drop in its positive half-space indicator, so a loop pairs to
zero whenever the walls with nonzero coefficients are full hyperplanes.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Sum.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0, original copyright 2026 Mei contributors).
-/

public section

noncomputable section

open Set TauCeti TauCeti.WallComplement

namespace Quiver.Path

variable {V ι E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [AddCommGroup E] {W : ι → Set V} {x y z : WallComplement W}

/-- The sum of the signed coefficients of all indexed crossings, including every simultaneous
crossing and repeated visit. Positive normal velocity contributes the negative coefficient. -/
def wallCrossingSum (p : AdmissiblePLPath x y) (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) : E :=
  (p.wallPathProduct ν (Multiplicative.ofAdd ∘ c) (fun _ _ _ => Commute.all _ _)).toAdd

/-- Additive crossing sums are wall path products with labels in the multiplicative copy of
the coefficient group. -/
theorem wallCrossingSum_eq_toAdd_wallPathProduct (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    p.wallCrossingSum ν c =
      (p.wallPathProduct ν (Multiplicative.ofAdd ∘ c) (fun _ _ _ => Commute.all _ _)).toAdd :=
  (rfl)

/-- The crossing sum can be computed over the flattened signed event list in reverse traversal
order. -/
theorem wallCrossingSum_eq_sum_flatMap (p : AdmissiblePLPath x y) (ν : ι → V →ₗ[ℝ] ℝ)
    (c : ι → E) :
    p.wallCrossingSum ν c =
      (((p.signedCrossingEvents ν).reverse.flatMap Finset.toList).map
        fun a => a.2 • c a.1).sum := by
  simp only [wallCrossingSum, wallPathProduct_eq_prod_flatMap, toAdd_list_sum, List.map_map,
    Function.comp_def, toAdd_zpow, toAdd_ofAdd]

/-- The signed event list computes the additive crossing sum. -/
theorem wallCrossingSum_eq_sum_signedCrossingEvents
    (p : AdmissiblePLPath x y) (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    p.wallCrossingSum ν c =
      ((p.signedCrossingEvents ν).map (fun S => ∑ a ∈ S, a.2 • c a.1)).sum := by
  classical
  simp only [wallCrossingSum, wallPathProduct_eq_prod_signedCrossingEvents, toAdd_list_sum,
    List.map_map, Function.comp_def, toAdd_zpow, toAdd_ofAdd, Finset.sum_map_toList,
    List.map_reverse, List.sum_reverse]

/-- The empty path has zero crossing sum. -/
@[simp]
theorem wallCrossingSum_nil (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    (Quiver.Path.nil : AdmissiblePLPath x x).wallCrossingSum ν c = 0 := by
  simp [wallCrossingSum]

/-- Concatenation adds the crossing sums. -/
@[simp]
theorem wallCrossingSum_comp (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z)
    (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    (p.comp q).wallCrossingSum ν c = p.wallCrossingSum ν c + q.wallCrossingSum ν c := by
  simp [wallCrossingSum, add_comm]

/-- Reversal negates the crossing sum. -/
@[simp]
theorem wallCrossingSum_reverse (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E)
    (hν : ∀ j, LinearMap.ker (ν j) ≤ (affineSpan ℝ (W j)).direction) :
    p.reverse.wallCrossingSum ν c = -p.wallCrossingSum ν c := by
  simp only [wallCrossingSum, wallPathProduct_reverse _ _ _ hν, toAdd_inv]

end Quiver.Path

namespace Quiver.Hom

variable {V ι E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [AddCommGroup E] {W : ι → Set V} {x y : WallComplement W}

open Classical in
/-- On a segment each indexed wall contributes once if crossed. -/
theorem wallCrossingSum_toPath (e : x ⟶ y) (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    let _ := Fintype.ofFinite ι
    e.toPath.wallCrossingSum ν c =
      ∑ j, (if ∃ t, (j, t) ∈ crossings x y then
        crossingExponent (ν j (y.val - x.val)) else 0) • c j := by
  classical
  let := Fintype.ofFinite ι
  rw [Quiver.Path.wallCrossingSum, Quiver.Path.wallPathProduct_toPath, segmentPathProduct_eq_prod,
    toAdd_prod]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [toAdd_zpow, Function.comp_apply, toAdd_ofAdd]
  · simp only [toAdd_one, zero_zsmul]

end Quiver.Hom

namespace AddMonoidHom

variable {V ι E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [AddCommGroup E] [AddCommGroup F] {W : ι → Set V} {x y : WallComplement W}

/-- Additive coefficient maps commute with crossing sums. -/
@[simp]
theorem map_wallCrossingSum (f : E →+ F) (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E) :
    f (p.wallCrossingSum ν c) = p.wallCrossingSum ν (fun j => f (c j)) := by
  simp [Quiver.Path.wallCrossingSum_eq_sum_signedCrossingEvents, map_list_sum, List.map_map,
    Function.comp_def]

end AddMonoidHom

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ι → Set V}

open Classical in
/-- When a wall agrees with a hyperplane along the segment, its signed crossing exponent,
extended by zero on a segment missing the wall, is the drop in the positive side indicator. -/
theorem crossingExponent_eq_side_sub (x y : WallComplement W)
    (ν : V →ₗ[ℝ] ℝ) (b : ℝ) (j : ι)
    (hW : ∀ v ∈ segment ℝ x.val y.val, v ∈ W j ↔ ν v = b) :
    (if ∃ t, (j, t) ∈ crossings x y then
      crossingExponent (ν (y.val - x.val)) else 0) =
      (if b < ν x.val then 1 else 0 : ℤ) - (if b < ν y.val then 1 else 0) := by
  have hx : ν x.val ≠ b := fun he => x.notMem j ((hW _ (left_mem_segment ℝ _ _)).mpr he)
  have hy : ν y.val ≠ b := fun he => y.notMem j ((hW _ (right_mem_segment ℝ _ _)).mpr he)
  have himage : ν '' segment ℝ x.val y.val = uIcc (ν x.val) (ν y.val) := by
    rw [← segment_eq_uIcc]
    exact image_segment ℝ ν.toAffineMap x.val y.val
  have hc : (∃ t, (j, t) ∈ crossings x y) ↔ b ∈ uIcc (ν x.val) (ν y.val) := by
    rw [← himage, segment_eq_image_lineMap, image_image]
    simp only [mem_crossings, mem_image]
    exact exists_congr fun t => and_congr_right fun ht =>
      hW _ (lineMap_mem_segment ℝ _ _ ht)
  rw [hc, map_sub]
  simp only [mem_uIcc, crossingExponent]
  split_ifs <;> norm_num at * <;> grind

end TauCeti.WallComplement

namespace Quiver.Path

variable {V ι E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [AddCommGroup E] {W : ι → Set V} {x y : WallComplement W}

open Classical in
/-- The crossing sum is an endpoint difference when every wall with a nonzero
coefficient is a full affine hyperplane. -/
theorem wallCrossingSum_eq_sum_side_sub (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ) (b : ι → ℝ) (c : ι → E)
    (hW : ∀ j, c j ≠ 0 → W j = {v | ν j v = b j}) :
    let _ := Fintype.ofFinite ι
    p.wallCrossingSum ν c = ∑ j,
      ((if b j < ν j x.val then 1 else 0 : ℤ) -
        (if b j < ν j y.val then 1 else 0)) • c j := by
  let := Fintype.ofFinite ι
  have he {u v : WallComplement W} (e : u ⟶ v) :
      e.toPath.wallCrossingSum ν c = ∑ j,
        ((if b j < ν j u.val then 1 else 0 : ℤ) -
          (if b j < ν j v.val then 1 else 0)) • c j := by
    rw [e.wallCrossingSum_toPath]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · rw [crossingExponent_eq_side_sub u v (ν j) (b j) j
        (fun _ _ => by simp only [hW j hj, mem_ofPred_eq])]
  let side (u : WallComplement W) : E := ∑ j, (if b j < ν j u.val then 1 else 0 : ℤ) • c j
  have hside (u v : WallComplement W) : side u - side v = ∑ j,
      ((if b j < ν j u.val then 1 else 0 : ℤ) -
        (if b j < ν j v.val then 1 else 0)) • c j := by
    simp only [side, sub_eq_add_neg, add_zsmul, neg_zsmul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
  rw [wallCrossingSum, wallPathProduct_eq_unop_weight, ← MulOpposite.coe_symm_opMulEquiv,
    map_weight]
  simp only [MulOpposite.coe_symm_opMulEquiv, MulOpposite.unop_op]
  have hweight :
      p.weight (fun e => segmentPathProduct ν (Multiplicative.ofAdd ∘ c)
        (fun _ _ _ => Commute.all _ _) e) =
      p.weight (fun e => Multiplicative.ofAdd (e.toPath.wallCrossingSum ν c)) := by
    apply weight_congr
    intro u v e
    simp only [wallCrossingSum, wallPathProduct_toPath, ofAdd_toAdd]
  rw [hweight, weight_ofAdd, toAdd_ofAdd]
  calc
    _ = p.addWeight (fun {u v} _ => -(-side u) + 0 + (-side v)) := by
      apply addWeight_congr
      intro u v e
      rw [he, ← hside]
      simp only [neg_neg, add_zero, sub_eq_add_neg]
    _ = _ := by
      rw [p.addWeight_neg_add_add (fun u => -side u) (fun _ => 0), ← hside]
      simp only [addWeight_const, nsmul_zero, neg_neg, add_zero, sub_eq_add_neg]

/-- Linear contributions of full affine hyperplanes cancel along a closed admissible path,
even in the presence of arbitrary walls with zero coefficients. -/
theorem wallCrossingSum_loop_eq_zero (p : AdmissiblePLPath x x)
    (ν : ι → V →ₗ[ℝ] ℝ) (c : ι → E)
    (hW : ∀ j, c j ≠ 0 → ∃ b, W j = {v | ν j v = b}) :
    p.wallCrossingSum ν c = 0 := by
  classical
  let b (j : ι) : ℝ := if h : c j = 0 then 0 else (hW j h).choose
  have hb (j : ι) (hj : c j ≠ 0) : W j = {v | ν j v = b j} := by
    simpa only [b, dite_eq_right hj] using (hW j hj).choose_spec
  rw [wallCrossingSum_eq_sum_side_sub p ν b c hb]
  simp

end Quiver.Path
