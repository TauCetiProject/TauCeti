/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Endpoint
public import TauCeti.Geometry.ScatteringDiagram.Path.Pairing
public import Mathlib.Combinatorics.Quiver.Path.Weight
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Endpoint Stokes along admissible polygonal paths

When a wall cochain is the signed boundary of a full-dimensional potential, its
pairings along an admissible polygonal path sum to the difference of the endpoint
values of the potential. In particular, its pairing vanishes around admissible
loops. The wall family can include extra walls or repeated supports.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Stokes/Path.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original author: Codex. Original copyright: Mei contributors.
-/

public section

open Set TauCeti

namespace Quiver.Path

variable {N V R E ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} [Ring R] [AddCommGroup E] [Module R E]
  {W : ι → Set V} {x y : WallComplement W}

open OrientedCell PolyhedralCochain

/-- Pairings of a wall cochain equal to the boundary of a potential telescope along an
admissible polygonal path. Its wall family contains the supports of the chosen representative
and the participating facets of the potential. -/
theorem addWeightOfEPs_intersectionPairing_eq_sub_of_coboundaryPresentation
    (p : AdmissiblePLPath x y) {g : OrientedCell h 1 →₀ E} {f : OrientedCell h 0 →₀ E}
    (heq : ofFinsupp (R := R) g = ofFinsupp (coboundaryPresentation (R := R) f))
    (hg : ∀ τ ∈ g.support, ∃ j, τ.carrier = W j)
    (hf : ∀ σ ∈ f.support, ∀ τ ∈ σ.boundaryFacets, ∃ j, τ.carrier = W j) :
    p.addWeightOfEPs (fun a b => intersectionPairing (R := R) ![a.val, b.val] g) =
      intersectionPairing (R := R) ![y.val] f - intersectionPairing (R := R) ![x.val] f := by
  let t (a : WallComplement W) := intersectionPairing (R := R) ![a.val] f
  calc
    _ = p.addWeight (fun {a b} _ => -t a + 0 + t b) := by
      apply addWeight_congr
      intro a b e
      dsimp only
      rw [intersectionPairing_eq_sub_of_coboundaryPresentation heq]
      · simp only [t, zero_add, sub_eq_add_neg, add_comm]
      · intro τ hτ
        obtain ⟨j, hj⟩ := hg τ hτ
        exact (e.down.isTransverse_of_carrier_eq τ hj).toIsWeaklyTransverse
      · intro σ hσ τ hτ
        obtain ⟨j, hj⟩ := hf σ hσ τ hτ
        exact e.down.isTransverse_of_carrier_eq τ hj
    _ = _ := by
      rw [p.addWeight_neg_add_add t (fun _ => 0)]
      simp only [t, addWeight_const, nsmul_zero, zero_add, sub_eq_add_neg, add_comm]

end Quiver.Path
