/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.CellStructure
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature
public import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group

/-!
# Triangle groups have genus zero

Let `P` be a convex hyperbolic triangle whose angles at the ends of side `0` are acute, and let
`Γ ≤ PSL(2, ℝ)` contain the side-pairing maps of its double, with locally finite translates of the
double whose interiors are pairwise disjoint. The cell structure that the double induces on the
compactified quotient `X(Γ)` has three `0`-cells, one for each vertex cycle `{P 0}`, `{P 1}` and
`{P 2, P 2'}` (finite or a cusp), two `1`-cells, one for each pair of paired sides, and one
`2`-cell. So `χ(X(Γ)) = 3 - 2 + 1 = 2`, and `X(Γ)` has topological genus zero.

This applies to every hyperbolic triangle group: if the angles of `P` are given by a typed triple
`p`, `q`, `r`, the compactified quotient of `P.triangleGroup` has genus zero. This is the genus in
the orbifold signature `(0; p, q, r)` of a triangle group, whose elliptic orders and cusps are
counted in `TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group`.

## Main results

* `ConvexPolygon.eulerChar_compactifiedQuotient_of_doubleTriangle` and
  `ConvexPolygon.genus_compactifiedQuotient_of_doubleTriangle`: a group tiled by a doubled
  triangle has `χ(X(Γ)) = 2` and genus zero.
* `ConvexPolygon.eulerChar_compactifiedQuotient_triangleGroup` and
  `ConvexPolygon.genus_compactifiedQuotient_triangleGroup`: the same for the triangle group of a
  triangle with typed angles.

## References

* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer,
  1983, §10.6 (triangle groups).
* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §4.3 (the signature of a Fuchsian group).
-/

public section

open UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace TauCeti.UpperHalfPlane.ConvexPolygon

variable {P : ConvexPolygon 3}

section Double

variable {h₀ : P.interiorAngle 0 < π / 2} {h₁ : P.interiorAngle 1 < π / 2}
  {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
  (hmap : ∀ i, (P.doubleTriangleSidePairing h₀ h₁).map i ∈ Γ)
  (hlf : LocallyFinite fun γ : Γ ↦ (γ : PSL(2, ℝ)) • (P.doubleTriangle h₀ h₁).carrier)
  (hdisj : ∀ γ : Γ, γ ≠ 1 →
    Disjoint ((γ : PSL(2, ℝ)) • interior (P.doubleTriangle h₀ h₁).carrier)
      (interior (P.doubleTriangle h₀ h₁).carrier))

include hmap hlf hdisj

/-- **A group tiled by a doubled triangle has a sphere as compactified quotient**, in the sense
that `χ(X(Γ)) = 2`: the double gives `X(Γ)` three `0`-cells, two `1`-cells and one `2`-cell. -/
theorem eulerChar_compactifiedQuotient_of_doubleTriangle :
    haveI := (P.doubleTriangleSidePairing h₀ h₁).finiteCWType_compactifiedQuotient hmap hlf hdisj
    eulerChar Γ.CompactifiedQuotient = 2 := by
  have hE := (P.doubleTriangleSidePairing h₀ h₁).two_mul_natCard_sideRepresentative
  have hk : Nat.card {i : Fin 4 // (P.doubleTriangleSidePairing h₀ h₁).pair i = i} = 0 :=
    Nat.card_of_isEmpty
  -- every vertex of `P` is either finite or ideal
  have hV : Nat.card {i : Fin 3 // (P.vertex i).isLeft} +
      Nat.card {i : Fin 3 // (P.vertex i).isRight} = 3 := by
    have h : ∀ i : Fin 3, (P.vertex i).isRight ↔ ¬(P.vertex i).isLeft := fun i ↦ by
      cases P.vertex i <;> simp
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), ← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [SidePairing.eulerChar_compactifiedQuotient _ hmap hlf hdisj,
    natCard_finiteVertexCycle_doubleTriangleSidePairing,
    natCard_idealVertexCycle_doubleTriangleSidePairing, hk]
  omega

/-- **A group tiled by a doubled triangle has genus zero:** its compactified quotient has
topological genus `0`. -/
theorem genus_compactifiedQuotient_of_doubleTriangle :
    haveI := (P.doubleTriangleSidePairing h₀ h₁).finiteCWType_compactifiedQuotient hmap hlf hdisj
    RiemannSurface.genus Γ.CompactifiedQuotient = 0 := by
  have := (P.doubleTriangleSidePairing h₀ h₁).finiteCWType_compactifiedQuotient hmap hlf hdisj
  exact RiemannSurface.genus_eq_of_eulerChar_eq
    (by rw [eulerChar_compactifiedQuotient_of_doubleTriangle hmap hlf hdisj]; norm_num)

end Double

/-! ### Typed triangle parameters -/

variable {p q r : TriangleOrder}

/-- **The Euler characteristic of a triangle group.** If the angles of `P` are given by a typed
triple, the compactified quotient of the triangle group of `P` has Euler characteristic `2`. -/
theorem eulerChar_compactifiedQuotient_triangleGroup (hp : P.interiorAngle 0 = p.angle)
    (hq : P.interiorAngle 1 = q.angle) (hr : P.interiorAngle 2 = r.angle) :
    haveI := (isCofinite_triangleGroup hp hq hr).discreteTopology
    haveI := (isCofinite_triangleGroup hp hq hr).finiteCWType_compactifiedQuotient
    eulerChar P.triangleGroup.CompactifiedQuotient = 2 := by
  obtain ⟨k, h₀, h₁, hlf, hdisj⟩ :=
    exists_rotate_locallyFinite_and_disjoint_doubleTriangle hp hq hr
  have hmap := doubleTriangleSidePairing_map_mem_triangleGroup (P := P.rotate k) (h₀ := h₀)
    (h₁ := h₁)
  have := (isCofinite_triangleGroup hp hq hr).discreteTopology
  generalize hΓ : (P.rotate k).triangleGroup = Γ at hmap hlf hdisj
  rw [P.triangleGroup_rotate k] at hΓ
  subst hΓ
  exact eulerChar_compactifiedQuotient_of_doubleTriangle hmap hlf hdisj

/-- **Triangle groups have genus zero.** If the angles of `P` are given by a typed triple, the
compactified quotient of the triangle group of `P` has topological genus `0`. -/
theorem genus_compactifiedQuotient_triangleGroup (hp : P.interiorAngle 0 = p.angle)
    (hq : P.interiorAngle 1 = q.angle) (hr : P.interiorAngle 2 = r.angle) :
    haveI := (isCofinite_triangleGroup hp hq hr).discreteTopology
    haveI := (isCofinite_triangleGroup hp hq hr).finiteCWType_compactifiedQuotient
    RiemannSurface.genus P.triangleGroup.CompactifiedQuotient = 0 := by
  have := (isCofinite_triangleGroup hp hq hr).discreteTopology
  have := (isCofinite_triangleGroup hp hq hr).finiteCWType_compactifiedQuotient
  exact RiemannSurface.genus_eq_of_eulerChar_eq
    (by rw [eulerChar_compactifiedQuotient_triangleGroup hp hq hr]; norm_num)

end TauCeti.UpperHalfPlane.ConvexPolygon
