/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product
public import TauCeti.Algebra.Lie.BCHGroup

/-!
# Logarithmic differences of wall transport

When two BCH labellings give the same segment products in a central quotient, the
logarithm of the difference of the original path products is additive transport
with the differences of the wall logarithms as coefficients. The argument isolates
each crossing event, so the two labellings can differ in the quotient on individual
walls that are crossed simultaneously.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/CentralDifference.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open TauCeti TauCeti.WallComplement TauCeti.BCHGroup

namespace Quiver.Path

variable {V ι L L' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [LieRing L'] [LieAlgebra ℚ L'] [LieRing.IsNilpotent L']
  {W : ι → Set V} {x y : WallComplement W}

private theorem exists_signedCrossingEvent_eq_of_mem (ν : ι → V →ₗ[ℝ] ℝ)
    (p : AdmissiblePLPath x y) {S : Finset (ι × ℤ)} (hS : S ∈ p.signedCrossingEvents ν) :
    ∃ (u v : WallComplement W) (e : u ⟶ v) (t : ℝ),
      t ∈ orderedCrossingTimes e ∧ signedCrossingEvent ν u v t = S := by
  induction p with
  | nil => simp at hS
  | cons p e ih =>
    rw [signedCrossingEvents_cons] at hS
    rcases List.mem_append.mp hS with hS | hS
    · exact ih hS
    · obtain ⟨t, ht, rfl⟩ := (mem_segmentCrossingEvents ν e S).mp hS
      exact ⟨_, _, e, t, ht, rfl⟩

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
theorem ofAdd_log_wallPathProduct_div [FiniteDimensional ℝ V]
    (hclosed : ∀ j, IsClosed (W j)) (ν : ι → V →ₗ[ℝ] ℝ) (a b : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → ⁅log (a j), log (a k)⁆ = 0)
    (hb : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → ⁅log (b j), log (b k)⁆ = 0)
    (f : L →ₗ⁅ℚ⁆ L') (hf : f.ker ≤ LieAlgebra.center ℚ L)
    (hab : ∀ {u v : WallComplement W} (e : u ⟶ v),
      BCHGroup.map f (segmentPathProduct ν a
        (fun j k h => by simpa only [exp_log] using commute_exp_of_lie_eq_zero (ha j k h)) e) =
      BCHGroup.map f (segmentPathProduct ν b
        (fun j k h => by simpa only [exp_log] using commute_exp_of_lie_eq_zero (hb j k h)) e))
    (p : AdmissiblePLPath x y) :
    Multiplicative.ofAdd (log
      (p.wallPathProduct ν a
        (fun j k h => by simpa only [exp_log] using commute_exp_of_lie_eq_zero (ha j k h)) /
       p.wallPathProduct ν b
        (fun j k h => by simpa only [exp_log] using commute_exp_of_lie_eq_zero (hb j k h)))) =
      p.wallPathProduct ν (fun j => Multiplicative.ofAdd (log (a j) - log (b j)))
        (fun _ _ _ => Commute.all _ _) := by
  classical
  let A (S : Finset (ι × ℤ)) := (S.toList.map fun j => a j.1 ^ j.2).prod
  let B (S : Finset (ι × ℤ)) := (S.toList.map fun j => b j.1 ^ j.2).prod
  have heq :
      ∀ S ∈ (p.signedCrossingEvents ν).reverse, BCHGroup.map f (A S) = BCHGroup.map f (B S) := by
    intro S hS
    obtain ⟨u, v, e, t, ht, rfl⟩ :=
      exists_signedCrossingEvent_eq_of_mem ν p (List.mem_reverse.mp hS)
    obtain ⟨u', v', e', he'⟩ := exists_segmentCrossingEvents_eq_singleton ν hclosed e ht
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
  obtain ⟨u, v, e, t, _, rfl⟩ :=
    exists_signedCrossingEvent_eq_of_mem ν p (List.mem_reverse.mp hS)
  simp only [A, B, Function.comp_apply, toAdd_list_sum, List.map_map,
    log_event_prod ν a ha e t, log_event_prod ν b hb e t]
  simp only [Finset.sum_map_toList, ofAdd_sub, Function.comp_apply, toAdd_zpow, toAdd_div,
    toAdd_ofAdd, smul_sub, Finset.sum_sub_distrib]

end Quiver.Path
