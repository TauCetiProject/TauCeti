/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Data.SignType.Specializes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Data.SignType.Basic
import TauCeti.Data.SignType.Sum

/-!
# The omnitruncated cube

For `n = #ι`, the **omnitruncated cube** in `ι → ℝ` is the polytope

`TauCeti.omnitruncatedCube ι = {a | ∑ i ∈ S, |a i| ≤ #S (2 n - #S) for every S}`.

The sets `S` with one element cut out a cube, those with `n` elements truncate its vertices, and the
others truncate its faces of intermediate dimension; this is the cube truncated at all its faces of
codimension at least two, also known as the permutohedron of type `B`. In the plane it is an octagon
(`TauCeti.mem_omnitruncatedCube_fin_two_iff`). In three dimensions it is the cube `|a i| ≤ 5`
truncated at its vertices by `|a 0| + |a 1| + |a 2| ≤ 9` and at its edges by `|a i| + |a j| ≤ 8`
(`TauCeti.mem_omnitruncatedCube_fin_three_iff`). Classically it has the combinatorial type of the
truncated cuboctahedron, with six octagons, twelve quadrilaterals and eight hexagons as faces,
although its faces are not all regular; this combinatorial type is not formalized here. It is not
the Archimedean truncated cube, which truncates only the vertices.

**The faces.** For a sign vector `r : ι → SignType` with `k` nonzero coordinates, the hyperplane
`∑ i, r i * a i = k (2 n - k)` supports the omnitruncated cube
(`TauCeti.sum_coe_mul_le_of_mem_omnitruncatedCube`), and cuts out its face
`TauCeti.omnitruncatedCubeFace r`. The compactified unstable cell of the Euclidean quartic is
identified with the omnitruncated cube, face by face, in
`TauCeti.Analysis.Calculus.Morse.Quartic.OmnitruncatedCube.Faces`.

## Main definitions

* `TauCeti.omnitruncatedCube ι`: the cube truncated at all its faces of codimension at least two.
* `TauCeti.omnitruncatedCubeFace r`: the face of the omnitruncated cube at the sign vector `r`.

## Main results

* `TauCeti.convex_omnitruncatedCube`, `TauCeti.convex_omnitruncatedCubeFace`: the omnitruncated
  cube and its faces are convex.
* `TauCeti.isCompact_omnitruncatedCube`, `TauCeti.isCompact_omnitruncatedCubeFace`: the
  omnitruncated cube and its faces are compact.
* `TauCeti.mem_omnitruncatedCube_fin_two_iff`, `TauCeti.mem_omnitruncatedCube_fin_three_iff`: the
  omnitruncated cube in dimensions two and three.
* `TauCeti.sum_coe_mul_le_of_mem_omnitruncatedCube`: the hyperplanes of the faces support the
  omnitruncated cube.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The omnitruncated cube -/

variable (ι) in
/-- The **omnitruncated cube** in `ι → ℝ`, for `n = #ι`: the points `a` with
`∑ i ∈ S, |a i| ≤ #S (2 n - #S)` for every set `S` of coordinates. The sets `S` with one element cut
out the cube `|a i| ≤ 2 n - 1`, and those with `k ≥ 2` elements truncate its faces of
codimension `k`. -/
def omnitruncatedCube : Set (ι → ℝ) :=
  {a | ∀ S : Finset ι, ∑ i ∈ S, |a i| ≤ #S * (2 * Fintype.card ι - #S)}

theorem mem_omnitruncatedCube_iff {a : ι → ℝ} :
    a ∈ omnitruncatedCube ι ↔ ∀ S : Finset ι, ∑ i ∈ S, |a i| ≤ #S * (2 * Fintype.card ι - #S) :=
  Iff.rfl

/-- The bound `#S (2 n - #S)` of a nonempty set `S` of coordinates in the omnitruncated cube is
positive. -/
theorem card_mul_two_mul_card_sub_card_pos {S : Finset ι} (hS : S.Nonempty) :
    (0 : ℝ) < #S * (2 * Fintype.card ι - #S) := by
  have h₁ : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have h₂ : (#S : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
  exact mul_pos h₁ (by linarith)

variable (ι) in
theorem convex_omnitruncatedCube : Convex ℝ (omnitruncatedCube ι) := by
  intro a ha b hb s t hs ht hst S
  calc ∑ i ∈ S, |(s • a + t • b) i|
      ≤ ∑ i ∈ S, (s * |a i| + t * |b i|) := sum_le_sum fun i _ ↦ by
        simpa [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s * a i) (t * b i)
    _ = s * ∑ i ∈ S, |a i| + t * ∑ i ∈ S, |b i| := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ s * (#S * (2 * Fintype.card ι - #S)) + t * (#S * (2 * Fintype.card ι - #S)) :=
        add_le_add (mul_le_mul_of_nonneg_left (ha S) hs) (mul_le_mul_of_nonneg_left (hb S) ht)
    _ = #S * (2 * Fintype.card ι - #S) := by rw [← add_mul, hst, one_mul]

variable (ι) in
theorem isClosed_omnitruncatedCube : IsClosed (omnitruncatedCube ι) := by
  rw [omnitruncatedCube, Set.ofPred_forall]
  exact isClosed_iInter fun S ↦ isClosed_le (by fun_prop) continuous_const

variable (ι) in
theorem isCompact_omnitruncatedCube : IsCompact (omnitruncatedCube ι) := by
  -- Each coordinate is bounded by `2 n`, from the set `S = {i}`.
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -(2 * Fintype.card ι : ℝ))
    (b := 2 * Fintype.card ι)).of_isClosed_subset
    (isClosed_omnitruncatedCube ι) fun a ha i _ ↦ abs_le.1 ?_
  have h := ha {i}
  rw [sum_singleton, card_singleton, Nat.cast_one, one_mul] at h
  exact h.trans (sub_le_self _ zero_le_one)

/-- In the plane, the omnitruncated cube is an octagon. -/
theorem mem_omnitruncatedCube_fin_two_iff {a : Fin 2 → ℝ} :
    a ∈ omnitruncatedCube (Fin 2) ↔ (∀ i, |a i| ≤ 3) ∧ |a 0| + |a 1| ≤ 4 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨h₁, h₂⟩ S ↦ ?_⟩
  · have := h {i}
    norm_num at this
    exact this
  · have := h {0, 1}
    norm_num at this
    exact this
  · fin_cases S <;> simp <;> linarith [h₁ 0, h₁ 1, h₂]

/-- In three dimensions, the omnitruncated cube is cut out by `|a i| ≤ 5`, by `|a i| + |a j| ≤ 8`
for `i ≠ j`, and by `|a 0| + |a 1| + |a 2| ≤ 9`. -/
theorem mem_omnitruncatedCube_fin_three_iff {a : Fin 3 → ℝ} :
    a ∈ omnitruncatedCube (Fin 3) ↔
      (∀ i, |a i| ≤ 5) ∧ (∀ i j, i ≠ j → |a i| + |a j| ≤ 8) ∧ |a 0| + |a 1| + |a 2| ≤ 9 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ S ↦ ?_⟩
  · have := h {i}
    norm_num at this
    exact this
  · have := h {i, j}
    rw [sum_pair hij, card_pair hij] at this
    norm_num at this
    exact this
  · have := h univ
    rw [Fin.sum_univ_three] at this
    norm_num at this
    exact this
  · fin_cases S <;> simp <;>
      linarith [h₁ 0, h₁ 1, h₁ 2, h₂ 0 1 (by decide), h₂ 0 2 (by decide), h₂ 1 2 (by decide), h₃]

/-! ### The faces -/

/-- The **face of the omnitruncated cube** at the sign vector `r`, for `k` the number of nonzero
coordinates of `r`: the points `a` of the omnitruncated cube on the supporting hyperplane
`∑ i, r i * a i = k (2 n - k)`, where `n = #ι`. -/
def omnitruncatedCubeFace (r : ι → SignType) : Set (ι → ℝ) :=
  {a ∈ omnitruncatedCube ι |
    ∑ i, (r i : ℝ) * a i = #(signSupport r) * (2 * Fintype.card ι - #(signSupport r))}

theorem mem_omnitruncatedCubeFace_iff {r : ι → SignType} {a : ι → ℝ} :
    a ∈ omnitruncatedCubeFace r ↔ a ∈ omnitruncatedCube ι ∧
      ∑ i, (r i : ℝ) * a i = #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) :=
  Iff.rfl

theorem omnitruncatedCubeFace_subset (r : ι → SignType) :
    omnitruncatedCubeFace r ⊆ omnitruncatedCube ι :=
  fun _ ha ↦ ha.1

/-- The face at the zero sign vector is the whole omnitruncated cube. -/
@[simp]
theorem omnitruncatedCubeFace_zero :
    omnitruncatedCubeFace (0 : ι → SignType) = omnitruncatedCube ι := by
  ext a
  simp [mem_omnitruncatedCubeFace_iff, signSupport_eq_empty.2 rfl]

theorem convex_omnitruncatedCubeFace (r : ι → SignType) : Convex ℝ (omnitruncatedCubeFace r) :=
  (convex_omnitruncatedCube ι).inter <| convex_hyperplane
    ⟨fun a b ↦ by simp [mul_add, sum_add_distrib], fun c a ↦ by simp [mul_sum, mul_left_comm]⟩ _

theorem isClosed_omnitruncatedCubeFace (r : ι → SignType) :
    IsClosed (omnitruncatedCubeFace r) :=
  (isClosed_omnitruncatedCube ι).inter (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_omnitruncatedCubeFace (r : ι → SignType) :
    IsCompact (omnitruncatedCubeFace r) :=
  (isCompact_omnitruncatedCube ι).of_isClosed_subset (isClosed_omnitruncatedCubeFace r)
    (omnitruncatedCubeFace_subset r)

/-- The hyperplane of the face of `r` supports the omnitruncated cube. -/
theorem sum_coe_mul_le_of_mem_omnitruncatedCube {a : ι → ℝ} (ha : a ∈ omnitruncatedCube ι)
    (r : ι → SignType) :
    ∑ i, (r i : ℝ) * a i ≤ #(signSupport r) * (2 * Fintype.card ι - #(signSupport r)) := by
  rw [sum_coe_mul_eq_sum_signSupport]
  exact (sum_le_sum fun i _ ↦ SignType.coe_mul_le_abs _ _).trans
    (mem_omnitruncatedCube_iff.1 ha _)

end TauCeti
