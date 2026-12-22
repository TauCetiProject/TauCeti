/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup
public import TauCeti.Geometry.ScatteringDiagram.Path.Product
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Isolation

/-!
# Logarithmic differences of BCH wall path products

Central logarithmic differences of segment products suffice to express the logarithmic
difference of path products as additive transport with the differences of the wall
logarithms as coefficients. Labellings can differ in the quotient on individual walls
crossed simultaneously.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/CentralDifference.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.
See also Travis Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
-/

public section

open TauCeti TauCeti.WallComplement TauCeti.BCHGroup

variable {V ι L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  {W : ι → Set V} {x y : WallComplement W}

namespace TauCeti.WallComplement

/-- The logarithm of a simultaneous crossing product is the sum of the signed label logarithms. -/
theorem log_crossingEventProduct (ν : ι → V →ₗ[ℝ] ℝ) (a : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (a j) (a k))
    (e : x ⟶ y) (t : ℝ) :
    log (crossingEventProduct ν a ha e t) =
      ∑ j ∈ signedCrossingEvent ν x y t, j.2 • log (a j.1) := by
  let S := signedCrossingEvent ν x y t
  rw [crossingEventProduct_eq_prod_toList, log_list_prod]
  · simp only [log_zpow, Finset.sum_map_toList]
  · apply List.pairwise_of_forall_mem_list
    intro j hj k hk
    have hs (c : ι × ℤ) (hc : c ∈ S.toList) : c.1 ∈ crossingWalls x y t :=
      (mem_crossingWalls x y t c.1).mpr
        ((mem_signedCrossingEvent ν x y t c.1 c.2).mp (Finset.mem_toList.mp hc)).1
    exact commute_iff_lie_log_eq_zero.mp
      ((ha _ _ (affineSpan_eq_of_mem_crossingWalls e (hs _ hj) (hs _ hk))).zpow_zpow _ _)

end TauCeti.WallComplement

namespace Quiver.Path

/-- If the simultaneous crossing products along a path have central logarithmic differences,
the logarithmic difference of its two products is the signed sum of the differences of the
label logarithms, expressed as wall transport in the multiplicative copy of the Lie algebra. -/
theorem ofAdd_log_wallPathProduct_div_of_crossingEventProduct
    (ν : ι → V →ₗ[ℝ] ℝ) (a b : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (a j) (a k))
    (hb : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (b j) (b k))
    (p : AdmissiblePLPath x y)
    (hab : ∀ {u v : WallComplement W} (q : AdmissiblePLPath x u) (e : u ⟶ v)
      (r : AdmissiblePLPath v y) (t : ℝ), p = (q.cons e).comp r → t ∈ orderedCrossingTimes e →
        log (crossingEventProduct ν a ha e t / crossingEventProduct ν b hb e t) ∈
          LieAlgebra.center ℚ L) :
    Multiplicative.ofAdd (log (p.wallPathProduct ν a ha / p.wallPathProduct ν b hb)) =
      p.wallPathProduct ν (fun j => Multiplicative.ofAdd (log (a j) - log (b j)))
        (fun _ _ _ => Commute.all _ _) := by
  classical
  let prod (c : ι → BCHGroup L) (S : Finset (ι × ℤ)) := (S.toList.map fun j => c j.1 ^ j.2).prod
  have heq : ∀ S ∈ (p.signedCrossingEvents ν).reverse,
      log (prod a S / prod b S) ∈ LieAlgebra.center ℚ L := by
    intro S hS
    obtain ⟨u, v, q, e, r, t, hp, ht, rfl⟩ :=
      (mem_signedCrossingEvents ν p S).mp (List.mem_reverse.mp hS)
    simpa only [crossingEventProduct_eq_prod_toList, prod] using hab q e r t hp ht
  apply Multiplicative.toAdd.injective
  simp only [wallPathProduct_eq_prod_signedCrossingEvents, toAdd_ofAdd]
  rw [log_list_prod_div_prod _ (prod a) (prod b) heq, toAdd_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro S hS
  obtain ⟨u, v, -, e, -, t, -, -, rfl⟩ :=
    (mem_signedCrossingEvents ν p S).mp (List.mem_reverse.mp hS)
  have hevent (c : ι → BCHGroup L)
      (hc : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (c j) (c k)) :
      log (prod c (signedCrossingEvent ν u v t)) =
        ∑ j ∈ signedCrossingEvent ν u v t, j.2 • log (c j.1) := by
    simpa only [crossingEventProduct_eq_prod_toList, prod] using log_crossingEventProduct ν c hc e t
  simp only [Function.comp_apply, toAdd_list_sum, List.map_map, hevent a ha, hevent b hb,
    Finset.sum_map_toList, ofAdd_sub, toAdd_zpow, toAdd_div, toAdd_ofAdd, smul_sub,
    Finset.sum_sub_distrib]

/-- Central logarithmic differences on every admissible segment give the signed-sum formula
for the logarithmic difference along any admissible path. -/
theorem ofAdd_log_wallPathProduct_div (ν : ι → V →ₗ[ℝ] ℝ) (a b : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (a j) (a k))
    (hb : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (b j) (b k))
    (hab : ∀ {u v : WallComplement W} (e : u ⟶ v),
      log (segmentPathProduct ν a ha e / segmentPathProduct ν b hb e) ∈ LieAlgebra.center ℚ L)
    (p : AdmissiblePLPath x y) :
    Multiplicative.ofAdd (log (p.wallPathProduct ν a ha / p.wallPathProduct ν b hb)) =
      p.wallPathProduct ν (fun j => Multiplicative.ofAdd (log (a j) - log (b j)))
        (fun _ _ _ => Commute.all _ _) := by
  apply ofAdd_log_wallPathProduct_div_of_crossingEventProduct ν a b ha hb p
  intro u v _ e _ t _ ht
  obtain ⟨-, -, u', v', e', -, -, he'⟩ :=
    exists_segmentCrossingEvents_eq_singleton ν e ht zero_lt_one
  have hsingle (c : ι → BCHGroup L)
      (hc : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (c j) (c k)) :
      segmentPathProduct ν c hc e' = crossingEventProduct ν c hc e t := by
    rw [segmentPathProduct_eq_prod_segmentCrossingEvents, he', crossingEventProduct_eq_prod_toList]
    simp
  simpa only [hsingle a ha, hsingle b hb] using hab e'

/-- If two labellings give the same segment products after a Lie map with central kernel,
their path product quotient has logarithm equal to the sum of signed label-log differences. -/
theorem ofAdd_log_wallPathProduct_div_of_map_eq {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']
    [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') (hf : f.ker ≤ LieAlgebra.center ℚ L)
    (ν : ι → V →ₗ[ℝ] ℝ) (a b : ι → BCHGroup L)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (a j) (a k))
    (hb : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (b j) (b k))
    (hab : ∀ {u v : WallComplement W} (e : u ⟶ v),
      map f (segmentPathProduct ν a ha e) = map f (segmentPathProduct ν b hb e))
    (p : AdmissiblePLPath x y) :
    Multiplicative.ofAdd (log (p.wallPathProduct ν a ha / p.wallPathProduct ν b hb)) =
      p.wallPathProduct ν (fun j => Multiplicative.ofAdd (log (a j) - log (b j)))
        (fun _ _ _ => Commute.all _ _) :=
  p.ofAdd_log_wallPathProduct_div ν a b ha hb (fun e => log_div_mem_center_of_map_eq f hf (hab e))

end Quiver.Path
