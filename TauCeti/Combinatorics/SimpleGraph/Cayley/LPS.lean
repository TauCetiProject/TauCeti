/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import TauCeti.Algebra.Quaternion.Splitting.PGL
import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant

/-!
# The Lubotzky–Phillips–Sarnak graphs

Let `p` be a natural number, `q` a prime, and `x, y ∈ 𝔽_q` with `x² + y² + 1 = 0`; such `x` and
`y` exist by `CharP.exists_sq_add_sq_add_one_eq_zero` in
`TauCeti.Algebra.CharP.SumSquares`. The integral quaternions of norm `p` that
are congruent to `1` or to `i + j + k` modulo `2` are reduced modulo `q` and mapped to two-by-two
matrices by the representation `ℍ(𝔽_q) → M₂(𝔽_q)` attached to `x` and `y`. For odd `q` this is a
splitting. Each nonsingular matrix contributes its class in `PGL₂(𝔽_q)` to the connection set,
and each singular matrix contributes the identity. The vertex group is the image of
`SL₂(𝔽_q)` if `p` is a square modulo `q`, and of `PGL₂(𝔽_q)` otherwise. In the literature `p` and
`q` are distinct odd primes; the definitions here do not assume this. For even `p` there are no such
quaternions, and the graph has no edges.

## Main definitions

* `TauCeti.lpsQuaternions p`: the integral quaternions of norm `p` that are `≡ 1` or `≡ i + j + k`
  modulo `2`.
* `TauCeti.lpsSet p q x y`: the connection set in `PGL₂(𝔽_q)`.
* `TauCeti.lpsGroup p q`: the vertex group.
* `TauCeti.lpsGraph p q x y`: the Lubotzky–Phillips–Sarnak graph.

## Main results

* `TauCeti.inv_lpsSet`: the connection set is closed under inversion.
* `TauCeti.lpsSet_subset_lpsGroup`: the conic equation ensures containment in the vertex group.
* `TauCeti.lpsGraph_adj`: adjacency in the graph.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  §2.5, p. 58, §2.6, pp. 67–68, and §4.2, p. 113.

The definitions are adapted from `ASGT/ExpanderGraphs/Constructions.lean` of B. Braams,
`lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix SimpleGraph
open scoped MatrixGroups Quaternion Pointwise

namespace TauCeti

/-! ### The quaternions of norm `p` -/

/-- The integral quaternions of norm `p` that are congruent to `1` or to `i + j + k` modulo `2`:
either the real part is odd and the other coordinates are even, or the real part is even and the
other coordinates are odd. -/
def lpsQuaternions (p : ℕ) : Set ℍ[ℤ] :=
  {α | Quaternion.normSq α = p ∧
    ((Odd α.re ∧ Even α.imI ∧ Even α.imJ ∧ Even α.imK) ∨
      (Even α.re ∧ Odd α.imI ∧ Odd α.imJ ∧ Odd α.imK))}

/-- Membership in `lpsQuaternions p`. -/
theorem mem_lpsQuaternions {p : ℕ} {α : ℍ[ℤ]} :
    α ∈ lpsQuaternions p ↔ Quaternion.normSq α = p ∧
      ((Odd α.re ∧ Even α.imI ∧ Even α.imJ ∧ Even α.imK) ∨
        (Even α.re ∧ Odd α.imI ∧ Odd α.imJ ∧ Odd α.imK)) :=
  Iff.rfl

/-- `lpsQuaternions p` is closed under conjugation. -/
@[simp]
theorem star_mem_lpsQuaternions_iff {p : ℕ} {α : ℍ[ℤ]} :
    star α ∈ lpsQuaternions p ↔ α ∈ lpsQuaternions p := by
  simp [mem_lpsQuaternions]

/-- `lpsQuaternions p` is closed under negation. -/
@[simp]
theorem neg_mem_lpsQuaternions_iff {p : ℕ} {α : ℍ[ℤ]} :
    -α ∈ lpsQuaternions p ↔ α ∈ lpsQuaternions p := by
  simp [mem_lpsQuaternions]

/-! ### The graph -/

section Graph

variable (p q : ℕ)

/-- The vertex group of the Lubotzky–Phillips–Sarnak graph: the image of `SL₂(ℤ/q)` in `PGL₂(ℤ/q)`
if `p` is a square modulo `q`, and `PGL₂(ℤ/q)` otherwise. -/
noncomputable def lpsGroup : Subgroup PGL(2, ZMod q) :=
  open scoped Classical in
  if IsSquare (p : ZMod q) then (SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)).range else ⊤

variable {p q}

/-- If `p` is a square modulo `q`, the vertex group is the image of `SL₂(ℤ/q)`. -/
theorem lpsGroup_of_isSquare (h : IsSquare (p : ZMod q)) :
    lpsGroup p q = (SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)).range :=
  ite_eq_left h

/-- If `p` is not a square modulo `q`, the vertex group is `PGL₂(ℤ/q)`. -/
theorem lpsGroup_of_not_isSquare (h : ¬IsSquare (p : ZMod q)) : lpsGroup p q = ⊤ :=
  ite_eq_right h

variable [Fact q.Prime]

variable (p q) in
/-- The connection set of the Lubotzky–Phillips–Sarnak graph: the classes in `PGL₂(𝔽_q)` of the
quaternions in `lpsQuaternions p`, as given by `quaternionSplittingPGL x y`. A quaternion whose
matrix is singular, as happens for `x² + y² + 1 = 0` when `q` divides `p`, contributes the
identity. -/
def lpsSet (x y : ZMod q) : Set PGL(2, ZMod q) :=
  quaternionSplittingPGL x y '' lpsQuaternions p

variable {x y : ZMod q}

/-- Membership in the connection set. -/
theorem mem_lpsSet {g : PGL(2, ZMod q)} :
    g ∈ lpsSet p q x y ↔ ∃ α ∈ lpsQuaternions p, quaternionSplittingPGL x y α = g :=
  Iff.rfl

variable (p x y) in
/-- The connection set is closed under inversion. -/
@[simp]
theorem inv_lpsSet : (lpsSet p q x y)⁻¹ = lpsSet p q x y := by
  have h : ∀ g ∈ lpsSet p q x y, g⁻¹ ∈ lpsSet p q x y := by
    -- The conjugate of a quaternion has the inverse class.
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨star α, star_mem_lpsQuaternions_iff.2 hα, quaternionSplittingPGL_star x y α⟩
  exact Set.Subset.antisymm (fun g hg ↦ inv_inv g ▸ h _ hg) h

/-- For `x² + y² + 1 = 0` the conic equation ensures containment in the vertex group. -/
theorem lpsSet_subset_lpsGroup (hxy : x ^ 2 + y ^ 2 + 1 = 0) :
    lpsSet p q x y ⊆ lpsGroup p q := by
  -- If `p` is a square modulo `q`, the matrices of the quaternions have the square `p` as
  -- determinant, so their classes come from `SL₂`.
  rintro _ ⟨α, hα, rfl⟩
  by_cases hp : IsSquare (p : ZMod q)
  · by_cases h : (quaternionSplitting x y α).det = 0
    · rw [quaternionSplittingPGL_of_det_eq_zero h]
      exact one_mem _
    · have hdet : (quaternionSplitting x y α).det = p := by
        rw [det_quaternionSplitting hxy, (mem_lpsQuaternions.1 hα).1, Int.cast_natCast]
      rw [lpsGroup_of_isSquare hp, quaternionSplittingPGL_of_det_ne_zero h, SetLike.mem_coe,
        ProjGenLinGroup.mk_mem_range_toPGL_iff]
      have hs : IsSquare (GeneralLinearGroup.mkOfDetNeZero _ h).det :=
        Units.isSquare_coe_iff.mp (by simpa [hdet] using hp)
      simpa [isSquare_iff_exists_sq, eq_comm] using hs
  · simp [lpsGroup_of_not_isSquare hp]

variable (p q) in
/-- The Lubotzky–Phillips–Sarnak graph `X^{p,q}`: the Cayley graph of the vertex group
`lpsGroup p q`. Its connection set is the preimage of `lpsSet p q x y` under the subgroup inclusion.
When `x² + y² + 1 = 0`, `lpsSet_subset_lpsGroup` shows that the entire set lies in the subgroup. -/
noncomputable def lpsGraph (x y : ZMod q) : SimpleGraph (lpsGroup p q) :=
  mulCayley (((↑) : lpsGroup p q → PGL(2, ZMod q)) ⁻¹' lpsSet p q x y)

/-- The definition of `lpsGraph` as a Cayley graph. -/
theorem lpsGraph_def (x y : ZMod q) :
    lpsGraph p q x y = mulCayley (((↑) : lpsGroup p q → PGL(2, ZMod q)) ⁻¹' lpsSet p q x y) :=
  (rfl)

/-- Two distinct vertices `g` and `h` of the Lubotzky–Phillips–Sarnak graph are adjacent exactly
when `g⁻¹ h` lies in the connection set. -/
theorem lpsGraph_adj {g h : lpsGroup p q} :
    (lpsGraph p q x y).Adj g h ↔ g ≠ h ∧ (g : PGL(2, ZMod q))⁻¹ * h ∈ lpsSet p q x y := by
  have hS : (((↑) : lpsGroup p q → PGL(2, ZMod q)) ⁻¹' lpsSet p q x y)⁻¹ =
      (↑) ⁻¹' lpsSet p q x y := by
    ext k
    rw [Set.mem_inv, Set.mem_preimage, Set.mem_preimage, Subgroup.coe_inv, ← Set.mem_inv,
      inv_lpsSet]
  rw [lpsGraph_def, mulCayley_adj_iff_ne_and_of_inv_eq hS, Set.mem_preimage, Subgroup.coe_mul,
    Subgroup.coe_inv]

end Graph

end TauCeti
