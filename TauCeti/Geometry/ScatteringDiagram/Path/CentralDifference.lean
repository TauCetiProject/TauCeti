/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Algebra.Lie.BCHGroup
public import Mathlib.GroupTheory.Subgroup.Center
import TauCeti.Algebra.BigOperators.Group.List

/-!
# Central differences of wall path products

On a common wall presentation, consider two labellings whose images in a
central quotient agree wall by wall. The quotient of their wall path products
is the image of the wall path product of their pointwise differences in the
kernel. The difference labelling is consistent when the original labellings are.
For graded nilpotent labels, one can then test each homogeneous component by
projecting the kernel-valued path product.

For BCH labellings, agreement of segment products in a central quotient suffices
to express the logarithmic difference of path products as additive transport
with the differences of the wall logarithms as coefficients. Labellings can
differ in the quotient on individual walls crossed simultaneously.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/CentralDifference.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.
See also Travis Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
-/

public section

open TauCeti

namespace Quiver.Path

variable {V ι G H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [Group G] [Group H] {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {a b : ι → G} {c : ι → H}
  {ha : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a i) (a j)}
  {hb : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (b i) (b j)}
  {hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (c i) (c j)}
  {x y : WallComplement W}

/-- Multiplying a labelling by the mapped correction labelling on the left multiplies
its wall path product by the mapped correction's wall path product on the left,
provided the mapped correction labels commute with the other labels across all indices. -/
theorem wallPathProduct_eq_map_mul_of_eq_mul (p : AdmissiblePLPath x y) (f : H →* G)
    (hcb : ∀ i j, Commute (f (c i)) (b j)) (ha' : ∀ i, a i = f (c i) * b i) :
    p.wallPathProduct ν a ha = f (p.wallPathProduct ν c hc) * p.wallPathProduct ν b hb := by
  classical
  rw [map_wallPathProduct, wallPathProduct_eq_prod_flatMap, wallPathProduct_eq_prod_flatMap,
    wallPathProduct_eq_prod_flatMap]
  simp only [ha', fun i (n : ℤ) => (hcb i i).mul_zpow n]
  exact List.prod_map_mul_of_pairwise_commute
    (List.pairwise_of_forall_mem_list fun i _ j _ => ((hcb j.1 i.1).symm).zpow_zpow _ _)

section BCH

open WallComplement BCHGroup

variable {L L' : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [LieRing L'] [LieAlgebra ℚ L'] [LieRing.IsNilpotent L']

private theorem log_event_prod (ν : ι → V →ₗ[ℝ] ℝ) (a : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → ⁅log (a j), log (a k)⁆ = 0)
    (e : x ⟶ y) (t : ℝ) :
    log (((signedCrossingEvent ν x y t).toList.map fun j => a j.1 ^ j.2).prod) =
      ((signedCrossingEvent ν x y t).toList.map fun j => j.2 • log (a j.1)).sum := by
  rw [log_list_prod]
  · simp only [log_zpow]
  · intro j hj k hk
    have hs (c : ι × ℤ) (hc : c ∈ (signedCrossingEvent ν x y t).toList) :
        c.1 ∈ crossingWalls x y t :=
      (mem_crossingWalls x y t c.1).mpr
        ((mem_signedCrossingEvent ν x y t c.1 c.2).mp (Finset.mem_toList.mp hc)).1
    rw [log_zpow, log_zpow, zsmul_lie, lie_zsmul,
      ha _ _ (affineSpan_eq_of_mem_crossingWalls e (hs _ hj) (hs _ hk)), zsmul_zero, zsmul_zero]

/-- Equality of segment products in a quotient with central kernel makes the logarithmic
difference of path products the signed sum of the differences of the label logarithms.
The signed sum is expressed as wall transport in the multiplicative copy of the
additive Lie algebra. -/
theorem ofAdd_log_wallPathProduct_div (ν : ι → V →ₗ[ℝ] ℝ) (a b : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → ⁅log (a j), log (a k)⁆ = 0)
    (hb : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → ⁅log (b j), log (b k)⁆ = 0)
    (f : L →ₗ⁅ℚ⁆ L') (hf : f.ker ≤ LieAlgebra.center ℚ L)
    (hab : ∀ {u v : WallComplement W} (e : u ⟶ v),
      BCHGroup.map f (segmentPathProduct ν a
        (fun j k h => commute_of_lie_log_eq_zero (ha j k h)) e) =
      BCHGroup.map f (segmentPathProduct ν b
        (fun j k h => commute_of_lie_log_eq_zero (hb j k h)) e))
    (p : AdmissiblePLPath x y) :
    Multiplicative.ofAdd (log
      (p.wallPathProduct ν a
        (fun j k h => commute_of_lie_log_eq_zero (ha j k h)) /
       p.wallPathProduct ν b
        (fun j k h => commute_of_lie_log_eq_zero (hb j k h)))) =
      p.wallPathProduct ν (fun j => Multiplicative.ofAdd (log (a j) - log (b j)))
        (fun _ _ _ => Commute.all _ _) := by
  classical
  let A (S : Finset (ι × ℤ)) := (S.toList.map fun j => a j.1 ^ j.2).prod
  let B (S : Finset (ι × ℤ)) := (S.toList.map fun j => b j.1 ^ j.2).prod
  have heq :
      ∀ S ∈ (p.signedCrossingEvents ν).reverse, BCHGroup.map f (A S) = BCHGroup.map f (B S) := by
    intro S hS
    obtain ⟨u, v, -, e, -, t, -, ht, rfl⟩ :=
      (mem_signedCrossingEvents ν p S).mp (List.mem_reverse.mp hS)
    obtain ⟨-, -, u', v', e', -, -, he'⟩ := exists_segmentCrossingEvents_eq_singleton ν e ht
    have hprod (c : ι → BCHGroup L) (hc) :
        segmentPathProduct ν c hc e' =
          ((signedCrossingEvent ν u v t).toList.map fun j => c j.1 ^ j.2).prod := by
      rw [← wallPathProduct_toPath, wallPathProduct_eq_prod_signedCrossingEvents]
      simp [Quiver.Hom.toPath, he']
    simpa only [hprod, A, B] using hab e'
  apply Multiplicative.toAdd.injective
  simp only [wallPathProduct_eq_prod_signedCrossingEvents, toAdd_ofAdd]
  rw [log_list_prod_div_prod f hf _ A B heq, toAdd_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro S hS
  obtain ⟨u, v, -, e, -, t, -, -, rfl⟩ :=
    (mem_signedCrossingEvents ν p S).mp (List.mem_reverse.mp hS)
  simp only [A, B, Function.comp_apply, toAdd_list_sum, List.map_map,
    log_event_prod ν a ha e t, log_event_prod ν b hb e t]
  simp only [Finset.sum_map_toList, ofAdd_sub, Function.comp_apply, toAdd_zpow, toAdd_div,
    toAdd_ofAdd, smul_sub, Finset.sum_sub_distrib]

end BCH

end Quiver.Path

namespace TauCeti.WallComplement

variable {V ι G H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [Group G] [Group H] {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {a b : ι → G}
  {ha : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a i) (a j)}
  {hb : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (b i) (b j)}

/-- Suppose that one labelling is obtained from a second by multiplying by the image of
a correction labelling under an injective homomorphism. If those images commute with the
second labelling across all indices, consistency of both original labellings implies
consistency of the correction. -/
theorem IsConsistent.of_eq_mul (hA : IsConsistent ν a ha) (hB : IsConsistent ν b hb)
    {c : ι → H}
    {hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (c i) (c j)}
    (f : H →* G) (hf : Function.Injective f) (hcb : ∀ i j, Commute (f (c i)) (b j))
    (ha' : ∀ i, a i = f (c i) * b i) :
    IsConsistent ν c hc := by
  rw [isConsistent_iff]
  intro x y p q
  apply hf
  have hp := p.wallPathProduct_eq_map_mul_of_eq_mul (ν := ν) (ha := ha) (hb := hb) (hc := hc)
    f hcb ha'
  have hq := q.wallPathProduct_eq_map_mul_of_eq_mul (ν := ν) (ha := ha) (hb := hb) (hc := hc)
    f hcb ha'
  rw [hA.wallPathProduct_eq p q, hB.wallPathProduct_eq p q] at hp
  exact mul_right_cancel (hp.symm.trans hq)

/-- The differences between two labellings that agree in a central quotient form a
kernel-valued labelling that is consistent whenever both original labellings are.
Its wall path product maps to the quotient of the two original wall path products. -/
theorem IsConsistent.exists_central_label_difference
    (hA : IsConsistent ν a ha) (hB : IsConsistent ν b hb)
    (f : G →* H) (hker : f.ker ≤ Subgroup.center G) (hab : ∀ i, f (a i) = f (b i)) :
    ∃ (c : ι → f.ker)
      (hc : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (c i) (c j)),
      (∀ i, (c i : G) = a i / b i) ∧ IsConsistent ν c hc ∧
        ∀ ⦃x y : WallComplement W⦄ (p : AdmissiblePLPath x y),
          ((p.wallPathProduct ν c hc : f.ker) : G) =
            p.wallPathProduct ν a ha / p.wallPathProduct ν b hb := by
  let c (i : ι) : f.ker := ⟨a i / b i, (f.div_mem_ker_iff).mpr (hab i)⟩
  have hcG (i : ι) (g : G) : Commute (c i : G) g := (hker (c i).property).comm g
  have hc (i j : ι) : Commute (c i) (c j) :=
    (commute_map_iff (f := f.ker.subtype) Subtype.val_injective).mp (hcG i (c j))
  have ha' (i : ι) : a i = (c i : G) * b i := (div_mul_cancel _ _).symm
  refine ⟨c, fun i j _ => hc i j, fun _ => rfl,
    hA.of_eq_mul hB f.ker.subtype Subtype.val_injective (fun i j => hcG i (b j)) ha', ?_⟩
  intro x y p
  apply eq_div_iff_mul_eq'.mpr
  exact (p.wallPathProduct_eq_map_mul_of_eq_mul f.ker.subtype
    (fun i j => hcG i (b j)) ha').symm

end TauCeti.WallComplement
