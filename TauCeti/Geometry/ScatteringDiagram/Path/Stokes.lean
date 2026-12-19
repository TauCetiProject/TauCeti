/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Endpoint
public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight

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

namespace TauCeti.WallComplement.AdmissibleSegment

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {W : ι → Set V} {x y : WallComplement W}

/-- An admissible segment is transverse to an oriented cell supported on one of its walls. -/
theorem isTransverse_of_carrier_eq (e : AdmissibleSegment x y) (τ : OrientedCell h 1)
    {j : ι} (hτ : τ.carrier = W j) : τ.IsTransverse ![x.val, y.val] := by
  rw [τ.isTransverse_pair_iff, τ.isWeaklyTransverse_pair_iff, hτ]
  refine ⟨⟨?_, ?_⟩, x.notMem j, y.notMem j⟩
  · rw [segment_eq_image_lineMap]
    apply disjoint_left.mpr
    rintro p ⟨t, ht, rfl⟩ hp
    exact e.regular t ht (mem_singularSupport.mpr (Or.inl ⟨j, hp⟩))
  · rintro ⟨p, hp, hpτ⟩
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact e.transverse j ⟨t, ht, hpτ⟩

end TauCeti.WallComplement.AdmissibleSegment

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
  induction p with
  | nil => simp only [addWeightOfEPs_nil, sub_self]
  | cons p e ih =>
    rw [addWeightOfEPs_cons, ih, intersectionPairing_eq_sub_of_coboundaryPresentation heq]
    · abel
    · intro τ hτ
      obtain ⟨j, hj⟩ := hg τ hτ
      exact (e.down.isTransverse_of_carrier_eq τ hj).toIsWeaklyTransverse
    · intro σ hσ τ hτ
      obtain ⟨j, hj⟩ := hf σ hσ τ hτ
      exact e.down.isTransverse_of_carrier_eq τ hj

end Quiver.Path
