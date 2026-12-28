/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.IdempotentCut
public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
import Mathlib.Tactic.LinearCombination

/-!
# The neighbour matrix of a pair of edges

Fix an index type `ι` with two marked indices, and write `e` and `e''` for the corresponding basis
vectors. Over a commutative ring `R` with involution `star`, fix an idempotent `j`, an element `η`
and a unit `π`. In the application `ι` is `PairIndex X X''`, which indexes the basis of the sum of
two definite spaces with bases indexed by `X ⊕ Unit` and `X'' ⊕ Unit`, and `e` and `e''` are the
last basis vectors of the two spaces; `R = 𝔸ᶠ[E]` is the ring of finite adeles of a CM field, `j` is
the indicator `IsDedekindDomain.FiniteAdeleRing.indicatorOne P` of a set `P` of places above a split
prime `N`, `η` is a unit of norm `-1` and `π` is an idele with `N = π * conj π`, a uniformiser on
`P`.

The *neighbour axis* is `ρ = e + conj η * conj j * e''`, the *neighbour scale* is
`A = j (π - 1) + conj j ((conj π)⁻¹ - 1)` and the *neighbour matrix* is `γ = 1 + A ρ ρ*`.
When `e ≠ e''` and `P` is disjoint from its conjugate, written `j * conj j = 0`, `ρ` has norm one,
and so has `1 + A`, which is `π` on `P`, `(conj π)⁻¹` on the conjugate places and `1` elsewhere.
Hence `γ`, which scales `ρ` by `1 + A` and fixes its orthogonal complement, is unitary. Its
columns span a neighbour of the standard lattice at `N`; that lattice and its coset
representatives are not treated here.

## Main definitions

* `TauCeti.ThetaLift.PairIndex`: the indices `(X ⊕ Unit) ⊕ X'' ⊕ Unit`.
* `TauCeti.ThetaLift.neighborAxis`: the vector `ρ = e + conj η * conj j * e''`.
* `TauCeti.ThetaLift.neighborScale`: the scalar `A = j (π - 1) + conj j ((conj π)⁻¹ - 1)`.
* `TauCeti.ThetaLift.neighborMatrix`: the matrix `γ = 1 + A ρ ρ*`.
* `TauCeti.ThetaLift.neighborUnitary`: `γ` as an element of the unitary group.

## Main results

* `TauCeti.ThetaLift.star_neighborAxis_dotProduct_self`: `ρ* ρ = 1` when `j * conj j = 0`.
* `TauCeti.ThetaLift.star_one_add_neighborScale_mul`: `conj (1 + A) * (1 + A) = 1`.
* `TauCeti.ThetaLift.neighborMatrix_mem_unitaryGroup`: `γ* γ = 1`.
* `TauCeti.ThetaLift.neighborMatrix_mulVec`: `γ x = x + A ⟨ρ, x⟩ ρ`.
* `TauCeti.ThetaLift.neighborMatrix_mulVec_neighborAxis` and
  `TauCeti.ThetaLift.neighborMatrix_mulVec_of_star_dotProduct_eq_zero`: `γ` scales `ρ` by `1 + A`
  and fixes the vectors orthogonal to `ρ`.
* `TauCeti.ThetaLift.mul_one_add_neighborScale`, `star_mul_one_add_neighborScale` and
  `one_sub_sub_mul_one_add_neighborScale`: `1 + A` is `π` on `j`, `(conj π)⁻¹` on `conj j` and
  `1` elsewhere.

## Provenance

Adapted from grh-lean, file `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations `New.Seesaw.PairIndex`,
`New.Seesaw.neighbourAxis`, `New.Seesaw.neighbourScale`, `New.Seesaw.neighbourMatrix`,
`New.Seesaw.neighbourMatrix_apply`, `New.Seesaw.star_neighbourAxis_dotProduct`,
`New.Seesaw.star_neighbourAxis_dotProduct_self`, `New.Seesaw.star_one_add_neighbourScale_mul`,
`New.Seesaw.neighbourMatrix_mulVec`, `New.Seesaw.neighbourUnitary` and
`New.Seesaw.coe_neighbourUnitary`. There they are stated over the finite adeles of a CM field for
a split squarefree idele and for the index type `PairIndex X X''`; here over any commutative star
ring, with the two properties of the indicator of `P` that are used, and for any two marked indices
of any index type. The unitarity lemma `conjTranspose_mul_one_add_smul_vecMulVec` of
grh-lean is `Matrix.one_add_smul_vecMulVec_star_mem_unitaryGroup` in Tau Ceti.
-/

public section

namespace TauCeti.ThetaLift

open Matrix

/-- The basis indices of the sum of two definite spaces: those of the first space are `X ⊕ Unit`
and those of the second `X'' ⊕ Unit`, `Unit` indexing a last basis vector. -/
abbrev PairIndex (X X'' : Type*) : Type _ := (X ⊕ Unit) ⊕ X'' ⊕ Unit

/-- The index of the last basis vector `e` of the first space. -/
abbrev PairIndex.lastSource {X X'' : Type*} : PairIndex X X'' := Sum.inl (Sum.inr ())

/-- The index of the last basis vector `e''` of the second space. -/
abbrev PairIndex.lastTarget {X X'' : Type*} : PairIndex X X'' := Sum.inr (Sum.inr ())

/-- The two marked indices of `PairIndex X X''` are distinct. -/
theorem PairIndex.lastSource_ne_lastTarget {X X'' : Type*} :
    (lastSource : PairIndex X X'') ≠ lastTarget :=
  Sum.inl_ne_inr

variable {R ι : Type*} [CommRing R] [StarRing R]

/-- The neighbour scale `A = j (π - 1) + conj j ((conj π)⁻¹ - 1)`. When `j * conj j = 0` and `j`
is the indicator of a set of places `P`, the adele `1 + A` is `π` on `P`, `(conj π)⁻¹` on the
conjugate places and `1` elsewhere. -/
def neighborScale (j : R) (π : Rˣ) : R :=
  j * ((π : R) - 1) + star j * (star (↑π⁻¹ : R) - 1)

/-- Unfolding lemma for `neighborScale`. -/
theorem neighborScale_def (j : R) (π : Rˣ) :
    neighborScale j π = j * ((π : R) - 1) + star j * (star (↑π⁻¹ : R) - 1) :=
  (rfl)

variable [DecidableEq ι]

/-- The neighbour axis `ρ = e + conj η * conj j * e''`. For the indicator `j` of a set of places
`P`, it is `e` except at the places conjugate to `P`, where it is `e + conj η e''`. -/
def neighborAxis (e e'' : ι) (j η : R) : ι → R :=
  Pi.single e 1 + Pi.single e'' (star (η * j))

/-- Unfolding lemma for `neighborAxis`. -/
theorem neighborAxis_def (e e'' : ι) (j η : R) :
    neighborAxis e e'' j η = Pi.single e 1 + Pi.single e'' (star (η * j)) :=
  (rfl)

/-- The entry of the neighbour axis at `e` is `1`. -/
@[simp]
theorem neighborAxis_apply_left {e e'' : ι} (hne : e ≠ e'') (j η : R) :
    neighborAxis e e'' j η e = 1 := by
  simp [neighborAxis_def, hne]

/-- The entry of the neighbour axis at `e''` is `conj η * conj j`. -/
@[simp]
theorem neighborAxis_apply_right {e e'' : ι} (hne : e ≠ e'') (j η : R) :
    neighborAxis e e'' j η e'' = star (η * j) := by
  simp [neighborAxis_def, hne.symm]

/-- The entries of the neighbour axis away from `e` and `e''` vanish. -/
@[simp]
theorem neighborAxis_apply_of_ne {e e'' i : ι} (hi : i ≠ e) (hi'' : i ≠ e'') (j η : R) :
    neighborAxis e e'' j η i = 0 := by
  simp [neighborAxis_def, hi, hi'']

/-- The neighbour matrix `γ = 1 + A ρ ρ*`, with `A = neighborScale j π` and
`ρ = neighborAxis e e'' j η`. When `e ≠ e''` and `j` is idempotent with `j * conj j = 0`, it scales
`ρ` by `1 + A` and fixes the orthogonal complement of `ρ`. -/
def neighborMatrix (e e'' : ι) (j η : R) (π : Rˣ) : Matrix ι ι R :=
  1 + neighborScale j π • vecMulVec (neighborAxis e e'' j η) (star (neighborAxis e e'' j η))

/-- Unfolding lemma for `neighborMatrix`. -/
theorem neighborMatrix_def (e e'' : ι) (j η : R) (π : Rˣ) :
    neighborMatrix e e'' j η π =
      1 + neighborScale j π •
        vecMulVec (neighborAxis e e'' j η) (star (neighborAxis e e'' j η)) :=
  (rfl)

/-- The entries of `γ = 1 + A ρ ρ*`. -/
theorem neighborMatrix_apply (e e'' : ι) (j η : R) (π : Rˣ) (i m : ι) :
    neighborMatrix e e'' j η π i m = (if i = m then 1 else 0) +
      neighborScale j π * (neighborAxis e e'' j η i * star (neighborAxis e e'' j η m)) :=
  (rfl)

variable [Fintype ι]

/-- The inner product of `ρ = e + conj η * conj j * e''` with a vector `x` is `x_e + η j x_e''`. -/
theorem star_neighborAxis_dotProduct (e e'' : ι) (j η : R) (x : ι → R) :
    star (neighborAxis e e'' j η) ⬝ᵥ x = x e + η * j * x e'' := by
  simp [neighborAxis_def, Pi.star_single, add_dotProduct]

/-- The neighbour axis has norm one when `e ≠ e''` and `j * conj j = 0`. -/
theorem star_neighborAxis_dotProduct_self {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hjj : j * star j = 0) (η : R) :
    star (neighborAxis e e'' j η) ⬝ᵥ neighborAxis e e'' j η = 1 := by
  rw [star_neighborAxis_dotProduct, neighborAxis_apply_left hne, neighborAxis_apply_right hne,
    star_mul']
  linear_combination η * star η * hjj

/-- Multiplication by `γ = 1 + A ρ ρ*` adds to a vector `x` the multiple `A ⟨ρ, x⟩ ρ` of `ρ`,
where `⟨ρ, x⟩ = x_e + η j x_e''`. -/
theorem neighborMatrix_mulVec (e e'' : ι) (j η : R) (π : Rˣ) (x : ι → R) (i : ι) :
    (neighborMatrix e e'' j η π *ᵥ x) i =
      x i + neighborScale j π * (x e + η * j * x e'') * neighborAxis e e'' j η i := by
  simp only [neighborMatrix_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    star_neighborAxis_dotProduct, op_smul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- When `e ≠ e''` and `j * conj j = 0`, the neighbour matrix `γ = 1 + A ρ ρ*` scales `ρ` by
`1 + A`. -/
theorem neighborMatrix_mulVec_neighborAxis {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    neighborMatrix e e'' j η π *ᵥ neighborAxis e e'' j η =
      (1 + neighborScale j π) • neighborAxis e e'' j η := by
  rw [neighborMatrix_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    star_neighborAxis_dotProduct_self hne hjj, MulOpposite.op_one, one_smul, add_smul, one_smul]

/-- The neighbour matrix `γ = 1 + A ρ ρ*` fixes every vector orthogonal to `ρ`. -/
theorem neighborMatrix_mulVec_of_star_dotProduct_eq_zero (e e'' : ι) (j η : R) (π : Rˣ)
    {x : ι → R} (hx : star (neighborAxis e e'' j η) ⬝ᵥ x = 0) :
    neighborMatrix e e'' j η π *ᵥ x = x := by
  rw [neighborMatrix_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hx,
    MulOpposite.op_zero, zero_smul, smul_zero, add_zero]

/-- For an idempotent `j` with `j * conj j = 0`, the scalar `1 + A`, with `A = neighborScale j π`,
is the product of the cuts of `π` along `j` and of `(conj π)⁻¹` along `conj j`. -/
theorem one_add_neighborScale_eq_cut_mul_cut {j : R} (hj : IsIdempotentElem j)
    (hjj : j * star j = 0) (π : Rˣ) :
    1 + neighborScale j π = hj.cut (π : R) * hj.star.cut (star (↑π⁻¹ : R)) := by
  simp only [IsIdempotentElem.cut_apply, smul_eq_mul, neighborScale_def]
  linear_combination -((π : R) - 1) * (star (↑π⁻¹ : R) - 1) * hjj

/-- For an idempotent `j` with `j * conj j = 0`, the scalar `1 + A` is `π` on `j`. -/
theorem mul_one_add_neighborScale {j : R} (hj : IsIdempotentElem j) (hjj : j * star j = 0)
    (π : Rˣ) : j * (1 + neighborScale j π) = j * π := by
  rw [neighborScale_def]
  linear_combination ((π : R) - 1) * hj.eq + (star (↑π⁻¹ : R) - 1) * hjj

/-- For an idempotent `j` with `j * conj j = 0`, the scalar `1 + A` is `(conj π)⁻¹` on `conj j`. -/
theorem star_mul_one_add_neighborScale {j : R} (hj : IsIdempotentElem j)
    (hjj : j * star j = 0) (π : Rˣ) :
    star j * (1 + neighborScale j π) = star j * star (↑π⁻¹ : R) := by
  rw [neighborScale_def]
  linear_combination ((π : R) - 1) * hjj + (star (↑π⁻¹ : R) - 1) * hj.star.eq

/-- For an idempotent `j` with `j * conj j = 0`, the scalar `1 + A` is `1` off `j` and `conj j`. -/
theorem one_sub_sub_mul_one_add_neighborScale {j : R} (hj : IsIdempotentElem j)
    (hjj : j * star j = 0) (π : Rˣ) :
    (1 - j - star j) * (1 + neighborScale j π) = 1 - j - star j := by
  rw [neighborScale_def]
  linear_combination (-((π : R) - 1)) * hj.eq - (star (↑π⁻¹ : R) - 1) * hj.star.eq -
    ((π : R) - 1 + (star (↑π⁻¹ : R) - 1)) * hjj

/-- For an idempotent `j` with `j * conj j = 0` the scalar `1 + A`, with `A = neighborScale j π`,
has norm one. -/
theorem star_one_add_neighborScale_mul {j : R} (hj : IsIdempotentElem j) (hjj : j * star j = 0)
    (π : Rˣ) : star (1 + neighborScale j π) * (1 + neighborScale j π) = 1 := by
  have hπ : star (π : R) * star (↑π⁻¹ : R) = 1 := by rw [← star_mul', π.mul_inv, star_one]
  have h_star : star (1 + neighborScale j π) = hj.cut (↑π⁻¹ : R) * hj.star.cut (star (π : R)) := by
    rw [one_add_neighborScale_eq_cut_mul_cut hj hjj]
    simp only [IsIdempotentElem.cut_apply, smul_eq_mul, star_mul', star_add, star_sub, star_one,
      star_star]
    ring
  rw [h_star, one_add_neighborScale_eq_cut_mul_cut hj hjj,
    mul_mul_mul_comm, ← map_mul, ← map_mul, π.inv_mul, hπ, map_one, map_one, one_mul]

/-- For `e ≠ e''` and an idempotent `j` with `j * conj j = 0` the neighbour matrix
`γ = 1 + A ρ ρ*` is unitary. -/
theorem neighborMatrix_mem_unitaryGroup {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    neighborMatrix e e'' j η π ∈ unitaryGroup ι R := by
  let z : unitary R := ⟨1 + neighborScale j π,
    Unitary.mem_iff_star_mul_self.2 (star_one_add_neighborScale_mul hj hjj π)⟩
  have hz : (z : R) - 1 = neighborScale j π := add_sub_cancel_left _ _
  have h := one_add_smul_vecMulVec_star_mem_unitaryGroup (neighborAxis e e'' j η)
    (star_neighborAxis_dotProduct_self hne hjj η) z
  rwa [hz] at h

/-- For `e ≠ e''` and an idempotent `j` with `j * conj j = 0` the neighbour matrix satisfies
`γ* γ = 1`. -/
theorem conjTranspose_neighborMatrix_mul_self {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    (neighborMatrix e e'' j η π)ᴴ * neighborMatrix e e'' j η π = 1 :=
  mem_unitaryGroup_iff'.1 (neighborMatrix_mem_unitaryGroup hne hj hjj η π)

/-- The neighbour matrix `γ` as an element of the unitary group, for `e ≠ e''` and an idempotent
`j` with `j * conj j = 0`. -/
def neighborUnitary {e e'' : ι} (hne : e ≠ e'') {j : R} (hj : IsIdempotentElem j)
    (hjj : j * star j = 0) (η : R) (π : Rˣ) : unitaryGroup ι R :=
  ⟨neighborMatrix e e'' j η π, neighborMatrix_mem_unitaryGroup hne hj hjj η π⟩

/-- The matrix of `neighborUnitary` is the neighbour matrix `γ`. -/
@[simp]
theorem coe_neighborUnitary {e e'' : ι} (hne : e ≠ e'') {j : R} (hj : IsIdempotentElem j)
    (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    (neighborUnitary hne hj hjj η π : Matrix ι ι R) = neighborMatrix e e'' j η π :=
  (rfl)

end TauCeti.ThetaLift
