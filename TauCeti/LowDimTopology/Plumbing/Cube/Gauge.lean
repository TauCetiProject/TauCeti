/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Generator
import TauCeti.Algebra.Group.ForwardDiff.Potential

/-!
# Rescaling the face coefficients of the cubes of a lattice

A boundary operator on the cubes of the lattice `ℤ^V` has a coefficient for the lower and one for
the upper face of every cube `C` in every direction `v` of `C`. This file studies such coefficients
`a v C` and `b v C` with values in a commutative group `G`, such as the units of a ring. Rescaling
the cubes by a function `g` from the cubes to `G` multiplies the coefficient of a face `D` of `C` by
`g D / g C`. So the coefficients can be rescaled to `1` exactly when there is a function `g` with

`a v C * g (lower face of C) = g C` and `b v C * g (upper face of C) = g C`

for every direction `v` of every cube `C`. The main result is that this holds as soon as it holds
for squares: it is equivalent to the condition that, for any two directions of a cube, the
products of the coefficients along the two paths to each of the four corresponding faces of
codimension two agree (`TauCeti.PlumbingCube.IsFaceCocycle`,
`TauCeti.PlumbingCube.isFaceCocycle_iff_exists`). It expresses that the first cohomology of the face
poset of the cubical decomposition of `ℝ^V` vanishes for every coefficient group.

For two boundary operators whose face coefficients are units, squaring to zero says that the
quotients of their coefficients satisfy this condition. So the operators differ by a rescaling of
the cubes; in particular there is only one integral sign convention for the cubical boundary, up to
changing the signs of cubes.

The rescaling is constructed from the points of the lattice upwards. The quotients
`a v C / b v C` for the edges `C` form a closed function on the edges of the lattice, which has a
potential by `TauCeti.exists_forall_apply_add_single_eq_mul_iff`; the coefficients of the lower
faces then extend it from the points `x` to the cubes based at `x`, one direction at a time.

## Main definitions

* `TauCeti.PlumbingCube.IsFaceCocycle`: the condition on the squares.

## Main results

* `TauCeti.PlumbingCube.isFaceCocycle_iff_exists`: the coefficients satisfy the condition on the
  squares if and only if they can be rescaled to `1`.
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V G : Type*} [DecidableEq V] [CommGroup G]

/-- Coefficients `a v C` of the lower and `b v C` of the upper faces of the cubes `C` of the lattice
`ℤ^V` in the directions `v` of `C` form a **face cocycle** when, for any two distinct directions `v`
and `w` of a cube, the products of the coefficients along the two paths to each of the faces of
codimension two in these directions agree. The values `a v C` and `b v C` for `v ∉ C.directions`
play no role. -/
structure IsFaceCocycle (a b : V → PlumbingCube V → G) : Prop where
  /-- The two paths to the face which is lower in both directions. -/
  lower_lower ⦃C : PlumbingCube V⦄ ⦃v w : V⦄ (hv : v ∈ C.directions) (hw : w ∈ C.directions)
    (hvw : v ≠ w) :
    a v C * a w (C.lowerFace v hv) = a w C * a v (C.lowerFace w hw)
  /-- The two paths to the face which is upper in the direction `v` and lower in `w`. -/
  upper_lower ⦃C : PlumbingCube V⦄ ⦃v w : V⦄ (hv : v ∈ C.directions) (hw : w ∈ C.directions)
    (hvw : v ≠ w) :
    b v C * a w (C.upperFace v hv) = a w C * b v (C.lowerFace w hw)
  /-- The two paths to the face which is upper in both directions. -/
  upper_upper ⦃C : PlumbingCube V⦄ ⦃v w : V⦄ (hv : v ∈ C.directions) (hw : w ∈ C.directions)
    (hvw : v ≠ w) :
    b v C * b w (C.upperFace v hv) = b w C * b v (C.upperFace w hw)

/-- **Extension over the cubes based at a point.** Let `c v S` be elements of a commutative group
for the sets `S` of directions, such that the two products agree when two directions `v` and `w` are
removed in the two possible orders. Then any value at `∅` extends to a function `h` of the sets of
directions in `U` with `c v S * h (S \ v) = h S` for `v ∈ S`. -/
private theorem exists_forall_mul_apply_erase_eq (c : V → Finset V → G)
    (hc : ∀ ⦃S : Finset V⦄ ⦃v w : V⦄, v ∈ S → w ∈ S → v ≠ w →
      c v S * c w (S.erase v) = c w S * c v (S.erase w)) (g₀ : G) (U : Finset V) :
    ∃ h : Finset V → G, h ∅ = g₀ ∧ ∀ S ⊆ U, ∀ v ∈ S, c v S * h (S.erase v) = h S := by
  induction U using Finset.induction with
  | empty => exact ⟨fun _ ↦ g₀, rfl, fun S hS v hv ↦ absurd (hS hv) (by simp)⟩
  | insert u U hu ih =>
    obtain ⟨h, h₀, hh⟩ := ih
    refine ⟨fun S ↦ if u ∈ S then c u S * h (S.erase u) else h S, by simpa using h₀,
      fun S hS v hv ↦ ?_⟩
    beta_reduce
    by_cases huS : u ∈ S
    · have hSU : S.erase u ⊆ U := (Finset.subset_insert_iff).1 hS
      rcases eq_or_ne v u with rfl | hvu
      · simp [huS]
      · -- Remove `u` first and use the relation of `h` on `S \ u`.
        rw [ite_eq_left (Finset.mem_erase_of_ne_of_mem hvu.symm huS), ite_eq_left huS,
          ← hh _ hSU v (Finset.mem_erase_of_ne_of_mem hvu hv), ← mul_assoc, ← mul_assoc,
          hc hv huS hvu, Finset.erase_right_comm]
    · have hSU : S ⊆ U := (Finset.subset_insert_iff_of_notMem huS).1 hS
      rw [ite_eq_right fun hmem ↦ huS (Finset.mem_of_mem_erase hmem), ite_eq_right huS,
        hh S hSU v hv]

namespace IsFaceCocycle

variable {a b : V → PlumbingCube V → G}

/-- The quotients of the two coefficients of the edges form a closed function on the edges of the
lattice. -/
private theorem div_mul_div_eq (h : IsFaceCocycle a b) (v w : V) (x : V → ℤ) :
    a v ⟨x, {v}⟩ / b v ⟨x, {v}⟩ *
        (a w ⟨x + Pi.single v 1, {w}⟩ / b w ⟨x + Pi.single v 1, {w}⟩) =
      a w ⟨x, {w}⟩ / b w ⟨x, {w}⟩ *
        (a v ⟨x + Pi.single w 1, {v}⟩ / b v ⟨x + Pi.single w 1, {v}⟩) := by
  rcases eq_or_ne v w with rfl | hvw
  · rfl
  have hv : v ∈ (⟨x, {v, w}⟩ : PlumbingCube V).directions := by simp
  have hw : w ∈ (⟨x, {v, w}⟩ : PlumbingCube V).directions := by simp
  have hev : ({v, w} : Finset V).erase v = {w} := by simp [hvw]
  have hew : ({v, w} : Finset V).erase w = {v} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using hvw.symm)]
  have h₁ := h.lower_lower hv hw hvw
  have h₂ := h.upper_lower hv hw hvw
  have h₃ := h.upper_lower hw hv hvw.symm
  have h₄ := h.upper_upper hv hw hvw
  simp only [lowerFace_mk, upperFace_mk, hev, hew] at h₁ h₂ h₃ h₄
  -- In additive notation the goal is a linear combination of the four relations.
  replace h₁ := congrArg Additive.ofMul h₁
  replace h₂ := congrArg Additive.ofMul h₂
  replace h₃ := congrArg Additive.ofMul h₃
  replace h₄ := congrArg Additive.ofMul h₄
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div] at h₁ h₂ h₃ h₄ ⊢
  grind

/-- **Face cocycles are coboundaries**: the coefficients of a face cocycle on the cubes of an
integer lattice can be rescaled to `1`. -/
private theorem exists_forall_mul_eq [Finite V] (h : IsFaceCocycle a b) :
    ∃ g : PlumbingCube V → G, ∀ (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions),
      a v C * g (C.lowerFace v hv) = g C ∧ b v C * g (C.upperFace v hv) = g C := by
  have := Fintype.ofFinite V
  -- The value `g₀` on the points of the lattice makes the condition hold for the edges.
  obtain ⟨g₀, hg₀⟩ := exists_forall_apply_add_single_eq_mul_iff.2 h.div_mul_div_eq
  -- The coefficients of the lower faces extend it to the cubes based at each point.
  choose g hg hga using fun x ↦ exists_forall_mul_apply_erase_eq (fun v S ↦ a v ⟨x, S⟩)
    (fun S v w hv hw hvw ↦ by simpa using h.lower_lower (C := ⟨x, S⟩) hv hw hvw) (g₀ x) Finset.univ
  have hlower (x : V → ℤ) (S : Finset V) (v : V) (hv : v ∈ S) :
      a v ⟨x, S⟩ * g x (S.erase v) = g x S := hga x S (Finset.subset_univ _) v hv
  -- The condition for the upper faces follows by induction from that for the edges.
  have hupper (S : Finset V) : ∀ (x : V → ℤ) (v : V), v ∈ S →
      b v ⟨x, S⟩ * g (x + Pi.single v 1) (S.erase v) = g x S := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro x v hv
      rcases (S.erase v).eq_empty_or_nonempty with hS | ⟨w, hw⟩
      · obtain rfl : S = {v} := by rw [← Finset.insert_erase hv, hS, insert_empty_eq]
        rw [← hlower x {v} v hv, hS, hg, hg, hg₀, ← mul_assoc, mul_div_cancel]
      · obtain ⟨hwv, hwS⟩ := Finset.mem_erase.1 hw
        have hrel := h.upper_lower (C := ⟨x, S⟩) hv hwS hwv.symm
        simp only [upperFace_mk, lowerFace_mk] at hrel
        rw [← hlower (x + Pi.single v 1) (S.erase v) w hw, ← mul_assoc, hrel, mul_assoc,
          Finset.erase_right_comm, ih _ (Finset.erase_ssubset hwS) x v
            (Finset.mem_erase_of_ne_of_mem hwv.symm hv), hlower x S w hwS]
  exact ⟨fun C ↦ g C.base C.directions, fun C v hv ↦
    ⟨by simpa using hlower C.base C.directions v hv,
      by simpa using hupper C.directions C.base v hv⟩⟩

end IsFaceCocycle

/-- **The face coefficients of the cubes can be rescaled to one exactly when they satisfy the
relation of every square.** For coefficients `a v C` of the lower and `b v C` of the upper faces of
the cubes `C` of the lattice `ℤ^V` in a commutative group `G`, there is a function `g` from the
cubes to `G` with `a v C * g D = g C` for the lower face `D` and `b v C * g D = g C` for the upper
face `D` of every cube `C` in every direction `v`, if and only if the coefficients form a face
cocycle. -/
theorem isFaceCocycle_iff_exists [Finite V] {a b : V → PlumbingCube V → G} :
    IsFaceCocycle a b ↔
      ∃ g : PlumbingCube V → G, ∀ (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions),
        a v C * g (C.lowerFace v hv) = g C ∧ b v C * g (C.upperFace v hv) = g C := by
  refine ⟨IsFaceCocycle.exists_forall_mul_eq, fun ⟨g, hg⟩ ↦ ?_⟩
  -- Both products are the quotient of the values of `g` at the cube and at the face.
  have key {p q p' q' x y y' z : G} (h₁ : p * y = x) (h₂ : q * z = y) (h₃ : p' * y' = x)
      (h₄ : q' * z = y') : p * q = p' * q' :=
    mul_right_cancel (b := z) (by rw [mul_assoc, h₂, h₁, mul_assoc, h₄, h₃])
  refine ⟨fun C v w hv hw hvw ↦ ?_, fun C v w hv hw hvw ↦ ?_, fun C v w hv hw hvw ↦ ?_⟩
  · refine key (hg C v hv).1 (hg _ w (mem_lowerFace_directions hv hw hvw)).1 (hg C w hw).1 ?_
    rw [C.lowerFace_lowerFace_comm hv hw hvw]
    exact (hg _ v _).1
  · refine key (hg C v hv).2 (hg _ w (mem_upperFace_directions hv hw hvw)).1 (hg C w hw).1 ?_
    rw [C.upperFace_lowerFace_comm hv hw hvw]
    exact (hg _ v _).2
  · refine key (hg C v hv).2 (hg _ w (mem_upperFace_directions hv hw hvw)).2 (hg C w hw).2 ?_
    rw [C.upperFace_upperFace_comm hv hw hvw]
    exact (hg _ v _).2

end PlumbingCube

end TauCeti
