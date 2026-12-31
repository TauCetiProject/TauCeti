/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Tree
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

/-!
# Vanishing of tangent-degree wall Lie words

A bracketed word of wall elements has a recursively determined integral normal.
If all leaf normals annihilate a tangent vector, so does every intermediate normal. A word
with at least two leaves therefore vanishes when all leaf normals annihilate the geometric
direction of its total degree. In particular every such word of zero geometric direction
vanishes, and so does every such word whose direction lies in a real subspace annihilated by
all leaf normals.

Words are elements of Mathlib's `FreeMagma`, and the evaluation of a word at a family of wall
elements is `TauCeti.lieTreeEval`. The total degree of a word is its `FreeMagma.weight` for the leaf
degrees.

## Main definitions and results

* `TauCeti.wallWordNormal`: the integral normal of a bracketed word with prescribed leaf degrees and
  leaf normals.
* `TauCeti.DirectedWallSpaces.lieTreeEval_mem_wall`: the evaluation of a word of wall elements lies
  in the wall space of its total degree and normal.
* `TauCeti.DirectedWallSpaces.lieTreeEval_eq_zero_of_normal_direction_eq_zero`,
  `TauCeti.DirectedWallSpaces.lieTreeEval_eq_zero_of_direction_eq_zero`,
  `TauCeti.DirectedWallSpaces.lieTreeEval_eq_zero_of_direction_mem`: the vanishing criteria.

## Attribution

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/LieWord.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0). Original copyright and author
credit are retained. The wall-space law that drives the induction is Definition 1.2 of Leung,
Ma and Young, *Refined scattering diagrams and theta functions from asymptotic analysis of
Maurer-Cartan equations*.
-/

public section

namespace TauCeti

variable {Γ Λ R L S : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]

/-- The integral normal of a homogeneous bracketed wall word. -/
def wallWordNormal (ρ : Γ →+ Λ) (d : S → Γ) (m : S → Λ →+ ℤ) : FreeMagma S → (Λ →+ ℤ)
  | .of s => m s
  | .mul u v => bracketCharacter ρ (u.weight d) (v.weight d)
      (wallWordNormal ρ d m u) (wallWordNormal ρ d m v)

/-- A leaf retains its prescribed normal. -/
@[simp]
theorem wallWordNormal_of (ρ : Γ →+ Λ) (d : S → Γ) (m : S → Λ →+ ℤ) (s : S) :
    wallWordNormal ρ d m (FreeMagma.of s) = m s := (rfl)

/-- Bracketing words contracts their normals against each other's total degrees. -/
@[simp]
theorem wallWordNormal_mul (ρ : Γ →+ Λ) (d : S → Γ) (m : S → Λ →+ ℤ) (u v : FreeMagma S) :
    wallWordNormal ρ d m (u * v) = bracketCharacter ρ (u.weight d) (v.weight d)
      (wallWordNormal ρ d m u) (wallWordNormal ρ d m v) := (rfl)

/-- A word normal annihilates every vector annihilated by all leaf normals. -/
theorem wallWordNormal_apply_eq_zero (ρ : Γ →+ Λ) (d : S → Γ) (m : S → Λ →+ ℤ)
    {v : Λ} (w : FreeMagma S) (hm : ∀ s ∈ w.leaves, m s v = 0) : wallWordNormal ρ d m w v = 0 := by
  induction w with
  | ih1 s => simpa using hm
  | ih2 u w hu hw =>
    simp only [FreeMagma.leaves_mul, List.mem_append] at hm
    simp [hu fun s hs => hm s (.inl hs), hw fun s hs => hm s (.inr hs)]

namespace DirectedWallSpaces

variable [CommRing R] [LieRing L] [LieAlgebra R L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} (H : DirectedWallSpaces ρ ℒ)
  (d : S → Γ) (m : S → Λ →+ ℤ) (a : S → L)

/-- The evaluation of a homogeneous wall word belongs to the wall space with its recursively
specified degree and normal. -/
theorem lieTreeEval_mem_wall (w : FreeMagma S) (ha : ∀ s ∈ w.leaves, a s ∈ H.wall (d s) (m s)) :
    lieTreeEval a w ∈ H.wall (w.weight d) (wallWordNormal ρ d m w) := by
  induction w with
  | ih1 s => simpa using ha
  | ih2 u v hu hv =>
    simp only [FreeMagma.leaves_mul, List.mem_append] at ha
    simpa only [lieTreeEval_mul, wallWordNormal_mul, FreeMagma.weight_mul] using
      H.bracket_mem (hu fun s hs => ha s (.inl hs)) (hv fun s hs => ha s (.inr hs))

/-- A wall Lie word with at least two leaves vanishes if every leaf normal annihilates the
geometric direction of its total degree. -/
theorem lieTreeEval_eq_zero_of_normal_direction_eq_zero (w : FreeMagma S)
    (ha : ∀ s ∈ w.leaves, a s ∈ H.wall (d s) (m s)) (hw : 2 ≤ w.length)
    (hm : ∀ s ∈ w.leaves, m s (ρ (w.weight d)) = 0) :
    lieTreeEval a w = 0 := by
  cases w with
  | of s => simp [FreeMagma.length] at hw
  | mul u v =>
    simp only [FreeMagma.mul_eq, FreeMagma.leaves_mul, List.mem_append, FreeMagma.weight_mul]
      at ha hm
    simpa only [FreeMagma.mul_eq, lieTreeEval_mul] using H.lie_eq_zero_of_normal_total_eq_zero
      (H.lieTreeEval_mem_wall d m a u fun s hs => ha s (.inl hs))
      (H.lieTreeEval_mem_wall d m a v fun s hs => ha s (.inr hs))
      (wallWordNormal_apply_eq_zero ρ d m u fun s hs => hm s (.inl hs))
      (wallWordNormal_apply_eq_zero ρ d m v fun s hs => hm s (.inr hs))

/-- A wall Lie word with at least two leaves and zero geometric direction vanishes. -/
theorem lieTreeEval_eq_zero_of_direction_eq_zero (w : FreeMagma S)
    (ha : ∀ s ∈ w.leaves, a s ∈ H.wall (d s) (m s)) (hw : 2 ≤ w.length)
    (hdegree : ρ (w.weight d) = 0) : lieTreeEval a w = 0 :=
  H.lieTreeEval_eq_zero_of_normal_direction_eq_zero d m a w ha hw (by simp [hdegree])

/-- A wall Lie word with at least two leaves vanishes if the image of its total geometric
direction in the real vector space `V` of an integral lattice `i : Λ → V` lies in a real
subspace `W` annihilated by the real extension of every leaf normal. -/
theorem lieTreeEval_eq_zero_of_direction_mem {Λ V : Type*} [AddCommGroup Λ] [AddCommGroup V]
    [Module ℝ V] {i : Λ →+ V} {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
    (H : DirectedWallSpaces ρ ℒ) (hi : Toric.IsIntegralLattice i) (W : Submodule ℝ V)
    (d : S → Γ) (m : S → Λ →+ ℤ) (a : S → L)
    (w : FreeMagma S) (hm : ∀ s ∈ w.leaves, ∀ x ∈ W, hi.realCharacter (m s) x = 0)
    (ha : ∀ s ∈ w.leaves, a s ∈ H.wall (d s) (m s)) (hw : 2 ≤ w.length)
    (hdegree : i (ρ (w.weight d)) ∈ W) :
    lieTreeEval a w = 0 :=
  H.lieTreeEval_eq_zero_of_normal_direction_eq_zero d m a w ha hw fun s hs => by
    simpa [hi.realCharacter_apply] using hm s hs _ hdegree

end DirectedWallSpaces

end TauCeti
