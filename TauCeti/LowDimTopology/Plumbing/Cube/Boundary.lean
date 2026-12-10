/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LowDimTopology.Plumbing.Cube.Generator

/-!
# The cubical boundary of plumbing cubes over `𝔽₂`

The cubical boundary over `𝔽₂` (`TauCeti.PlumbingCube.cubicalBoundary`) sends a plumbing cube to
the sum of its codimension-one faces (`TauCeti.PlumbingCube.faceSum`), its lower and upper face in
each of its directions, without the powers of `U` of the lattice differential. It does not depend
on a plumbing graph or on characteristic weights.

It squares to zero (`TauCeti.PlumbingCube.cubicalBoundary_comp_self`): the boundary of the faces of
a cube reaches each codimension-two face twice, once through each of the two directions it misses,
and the two contributions cancel over `𝔽₂`. The faces of a `(q + 1)`-dimensional cube are
`q`-dimensional (`TauCeti.PlumbingCube.dimension_of_mem_support_faceSum`), so the boundary lowers
the dimension of cubes by one.

## Main definitions

* `TauCeti.PlumbingCube.faceSum`: the sum over `𝔽₂` of the codimension-one faces of a cube.
* `TauCeti.PlumbingCube.cubicalBoundary`: the cubical boundary over `𝔽₂`.

## Main results

* `TauCeti.PlumbingCube.cubicalBoundary_eq_zero_of_forall_directions_eq_empty`: a chain on
  zero-dimensional cubes has vanishing boundary.
* `TauCeti.PlumbingCube.cubicalBoundary_faceSum`: the boundary of the faces of a cube vanishes.
* `TauCeti.PlumbingCube.cubicalBoundary_comp_self`: the cubical boundary squares to zero.
* `TauCeti.PlumbingCube.dimension_of_mem_support_faceSum`: the faces of a `(q + 1)`-dimensional
  cube are `q`-dimensional.
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [DecidableEq V]

/-- The sum over `𝔽₂` of the codimension-one faces of a cube: its lower and its upper face in
each of its directions. -/
noncomputable def faceSum (C : PlumbingCube V) : PlumbingCube V →₀ ZMod 2 :=
  C.directions.attach.sum fun v =>
    Finsupp.single (C.lowerFace v v.property) 1 + Finsupp.single (C.upperFace v v.property) 1

/-- The defining formula of `TauCeti.PlumbingCube.faceSum`. -/
theorem faceSum_def (C : PlumbingCube V) :
    C.faceSum = C.directions.attach.sum fun v =>
      Finsupp.single (C.lowerFace v v.property) 1 + Finsupp.single (C.upperFace v v.property) 1 :=
  (rfl)

/-- The faces of a cube with base point `x`: in each of its directions `v`, the cubes with `v`
erased and base point `x` or `x + E_v`. -/
theorem faceSum_eq_sum (C : PlumbingCube V) :
    C.faceSum = ∑ v ∈ C.directions,
      (Finsupp.single ⟨C.base, C.directions.erase v⟩ 1 +
        Finsupp.single ⟨C.base + Pi.single v 1, C.directions.erase v⟩ 1) := by
  rw [faceSum_def]
  refine Eq.trans ?_ (Finset.sum_attach C.directions _)
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2 <;> ext1 <;> simp

variable (V) in
/-- The **cubical boundary** over `𝔽₂` of chains of plumbing cubes: the `𝔽₂`-linear map sending a
cube to the sum of its codimension-one faces (`TauCeti.PlumbingCube.faceSum`). -/
noncomputable def cubicalBoundary :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube V →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) faceSum

/-- The cubical boundary of a chain is the sum of the faces of its cubes, with their
coefficients. -/
theorem cubicalBoundary_apply (c : PlumbingCube V →₀ ZMod 2) :
    cubicalBoundary V c = c.sum fun C a => a • C.faceSum :=
  Finsupp.linearCombination_apply _ _

/-- The cubical boundary of a single cube is the sum of its faces. -/
@[simp]
theorem cubicalBoundary_single (C : PlumbingCube V) (a : ZMod 2) :
    cubicalBoundary V (Finsupp.single C a) = a • C.faceSum :=
  Finsupp.linearCombination_single _ _ _

/-- A chain supported on zero-dimensional cubes has vanishing cubical boundary: a point has no
faces. -/
theorem cubicalBoundary_eq_zero_of_forall_directions_eq_empty {c : PlumbingCube V →₀ ZMod 2}
    (hc : ∀ C ∈ c.support, C.directions = ∅) : cubicalBoundary V c = 0 := by
  rw [cubicalBoundary_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun C hC => ?_
  rw [faceSum_eq_sum, hc C hC, Finset.sum_empty, smul_zero]

-- The four corners of the square spanned by the directions `v` and `w` at the base point `x`,
-- with the remaining directions `(S.erase v).erase w`.
private noncomputable def squareCorners (x : V → ℤ) (S : Finset V) (v w : V) :
    PlumbingCube V →₀ ZMod 2 :=
  Finsupp.single ⟨x, (S.erase v).erase w⟩ 1 +
      Finsupp.single ⟨x + Pi.single w 1, (S.erase v).erase w⟩ 1 +
    (Finsupp.single ⟨x + Pi.single v 1, (S.erase v).erase w⟩ 1 +
      Finsupp.single ⟨x + Pi.single v 1 + Pi.single w 1, (S.erase v).erase w⟩ 1)

-- The square spanned by `v` and `w` does not depend on their order.
private theorem squareCorners_comm (x : V → ℤ) (S : Finset V) (v w : V) :
    squareCorners x S v w = squareCorners x S w v := by
  rw [squareCorners, squareCorners, Finset.erase_right_comm, add_right_comm x (Pi.single v 1)]
  abel

-- The cubical boundary of the faces of a cube is the sum, over the ordered pairs of distinct
-- directions, of the corners of the squares they span.
private theorem cubicalBoundary_faceSum_eq_sum (C : PlumbingCube V) :
    cubicalBoundary V C.faceSum = ∑ v ∈ C.directions, ∑ w ∈ C.directions.erase v,
      squareCorners C.base C.directions v w := by
  rw [faceSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [map_add, cubicalBoundary_single, one_smul, faceSum_eq_sum, ← Finset.sum_add_distrib,
    squareCorners]

/-- The cubical boundary of the faces of a cube vanishes: each codimension-two face is reached
twice, once through each of the two directions it misses. -/
@[simp]
theorem cubicalBoundary_faceSum (C : PlumbingCube V) : cubicalBoundary V C.faceSum = 0 := by
  rw [cubicalBoundary_faceSum_eq_sum, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ?_) (fun p hp _ h => ?_)
    (fun p hp => ?_) fun _ _ => rfl
  · rw [squareCorners_comm C.base C.directions p.1, ← two_smul (ZMod 2),
      CharTwo.two_eq_zero (R := ZMod 2), zero_smul]
  · simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩

/-- The cubical boundary of a cubical boundary vanishes. -/
@[simp]
theorem cubicalBoundary_cubicalBoundary (c : PlumbingCube V →₀ ZMod 2) :
    cubicalBoundary V (cubicalBoundary V c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single C a => simp

/-- **The cubical boundary squares to zero.** -/
theorem cubicalBoundary_comp_self : (cubicalBoundary V).comp (cubicalBoundary V) = 0 :=
  LinearMap.ext cubicalBoundary_cubicalBoundary


/-- The faces of a `(q + 1)`-dimensional cube are `q`-dimensional. -/
theorem dimension_of_mem_support_faceSum {q : ℕ}
    {C D : PlumbingCube V} (hC : C.dimension = q + 1) (hD : D ∈ C.faceSum.support) :
    D.dimension = q := by
  classical
  rw [faceSum_def] at hD
  obtain ⟨v, _, hDv⟩ := Finsupp.mem_support_finsetSum D hD
  by_cases hl : C.lowerFace v v.property = D
  · rw [← hl, C.dimension_lowerFace_of_mem v.property, hC, Nat.add_sub_cancel]
  by_cases hu : C.upperFace v v.property = D
  · rw [← hu, C.dimension_upperFace_of_mem v.property, hC, Nat.add_sub_cancel]
  simp [hl, hu] at hDv

end PlumbingCube

end TauCeti
