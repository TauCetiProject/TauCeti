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

Take definite spaces with bases indexed by `X ⊕ Unit` and `X'' ⊕ Unit`, and let `e` and `e''` be
their last basis vectors; the basis of their sum is indexed by `PairIndex X X''`. Over a
commutative ring `R` with involution `star`, fix an idempotent `j`, an element `η` and a unit `π`.
In the application `R = 𝔸ᶠ[E]` is the ring of finite adeles of a CM field, `j` is the indicator
`IsDedekindDomain.FiniteAdeleRing.indicatorOne P` of a set `P` of places above a split prime `N`,
`η` is a unit of norm `-1` and `π` is an idele with `N = π * conj π`, a uniformiser on `P`.

The *neighbour axis* is `ρ = e + conj η * conj j * e''`, the *neighbour scale* is
`A = j (π - 1) + conj j ((conj π)⁻¹ - 1)` and the *neighbour matrix* is `γ = 1 + A ρ ρ*`.
When `P` is disjoint from its conjugate, written `j * conj j = 0`, the vector `ρ` has norm one,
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
a split squarefree idele; here over any commutative star ring, with the two properties of the
indicator of `P` that are used. The unitarity lemma `conjTranspose_mul_one_add_smul_vecMulVec` of
grh-lean is `Matrix.one_add_smul_vecMulVec_star_mem_unitaryGroup` in Tau Ceti.
-/

public section

namespace TauCeti.ThetaLift

open Matrix

variable {R : Type*} [CommRing R] [StarRing R] {X X'' : Type*}

/-- The basis indices of the sum of two definite spaces: those of the first space are `X ⊕ Unit`
and those of the second `X'' ⊕ Unit`, `Unit` indexing a last basis vector. -/
abbrev PairIndex (X X'' : Type*) : Type _ := (X ⊕ Unit) ⊕ X'' ⊕ Unit

/-- The index of the last basis vector `e` of the first space. -/
abbrev PairIndex.lastSource : PairIndex X X'' := Sum.inl (Sum.inr ())

/-- The index of the last basis vector `e''` of the second space. -/
abbrev PairIndex.lastTarget : PairIndex X X'' := Sum.inr (Sum.inr ())

open PairIndex

/-- The neighbour axis `ρ = e + conj η * conj j * e''`. For the indicator `j` of a set of places
`P`, it is `e` except at the places conjugate to `P`, where it is `e + conj η e''`. -/
def neighborAxis (j η : R) : PairIndex X X'' → R :=
  Sum.elim (Sum.elim 0 fun _ ↦ 1) (Sum.elim 0 fun _ ↦ star (η * j))

/-- The neighbour axis vanishes on the basis of the first space other than `e`. -/
@[simp]
theorem neighborAxis_inl_inl (j η : R) (x : X) :
    neighborAxis (X'' := X'') j η (Sum.inl (Sum.inl x)) = 0 :=
  (rfl)

/-- The entry of the neighbour axis at `e` is `1`. -/
@[simp]
theorem neighborAxis_inl_inr (j η : R) (u : Unit) :
    neighborAxis (X := X) (X'' := X'') j η (Sum.inl (Sum.inr u)) = 1 :=
  (rfl)

/-- The neighbour axis vanishes on the basis of the second space other than `e''`. -/
@[simp]
theorem neighborAxis_inr_inl (j η : R) (x : X'') :
    neighborAxis (X := X) j η (Sum.inr (Sum.inl x)) = 0 :=
  (rfl)

/-- The entry of the neighbour axis at `e''` is `conj η * conj j`. -/
@[simp]
theorem neighborAxis_inr_inr (j η : R) (u : Unit) :
    neighborAxis (X := X) (X'' := X'') j η (Sum.inr (Sum.inr u)) = star (η * j) :=
  (rfl)

/-- The neighbour scale `A = j (π - 1) + conj j ((conj π)⁻¹ - 1)`. When `j * conj j = 0` and `j`
is the indicator of a set of places `P`, the adele `1 + A` is `π` on `P`, `(conj π)⁻¹` on the
conjugate places and `1` elsewhere. -/
def neighborScale (j : R) (π : Rˣ) : R :=
  j * ((π : R) - 1) + star j * (star (↑π⁻¹ : R) - 1)

/-- Unfolding lemma for `neighborScale`. -/
theorem neighborScale_def (j : R) (π : Rˣ) :
    neighborScale j π = j * ((π : R) - 1) + star j * (star (↑π⁻¹ : R) - 1) :=
  (rfl)

/-- The inner product of `ρ = e + conj η * conj j * e''` with a vector `x` is `x_e + η j x_e''`. -/
theorem star_neighborAxis_dotProduct [Fintype X] [Fintype X''] (j η : R)
    (x : PairIndex X X'' → R) :
    star (neighborAxis j η) ⬝ᵥ x = x lastSource + η * j * x lastTarget := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- The neighbour axis has norm one when `j * conj j = 0`. -/
theorem star_neighborAxis_dotProduct_self [Fintype X] [Fintype X''] {j : R}
    (hj : j * star j = 0) (η : R) :
    star (neighborAxis j η) ⬝ᵥ neighborAxis (X := X) (X'' := X'') j η = 1 := by
  rw [star_neighborAxis_dotProduct, neighborAxis_inl_inr, neighborAxis_inr_inr, star_mul']
  linear_combination η * star η * hj

variable [DecidableEq X] [DecidableEq X'']

/-- The neighbour matrix `γ = 1 + A ρ ρ*`, with `A = neighborScale j π` and
`ρ = neighborAxis j η`. When `j` is idempotent with `j * conj j = 0`, it scales `ρ` by `1 + A`
and fixes the orthogonal complement of `ρ`. -/
def neighborMatrix (j η : R) (π : Rˣ) : Matrix (PairIndex X X'') (PairIndex X X'') R :=
  1 + neighborScale j π • vecMulVec (neighborAxis j η) (star (neighborAxis j η))

/-- Unfolding lemma for `neighborMatrix`. -/
theorem neighborMatrix_def (j η : R) (π : Rˣ) :
    neighborMatrix (X := X) (X'' := X'') j η π =
      1 + neighborScale j π • vecMulVec (neighborAxis j η) (star (neighborAxis j η)) :=
  (rfl)

/-- The entries of `γ = 1 + A ρ ρ*`. -/
theorem neighborMatrix_apply (j η : R) (π : Rˣ) (i m : PairIndex X X'') :
    neighborMatrix j η π i m = (if i = m then 1 else 0) +
      neighborScale j π * (neighborAxis j η i * star (neighborAxis j η m)) :=
  (rfl)

variable [Fintype X] [Fintype X'']

/-- Multiplication by `γ = 1 + A ρ ρ*` adds to a vector `x` the multiple `A ⟨ρ, x⟩ ρ` of `ρ`,
where `⟨ρ, x⟩ = x_e + η j x_e''`. -/
theorem neighborMatrix_mulVec (j η : R) (π : Rˣ) (x : PairIndex X X'' → R)
    (i : PairIndex X X'') :
    (neighborMatrix j η π *ᵥ x) i =
      x i + neighborScale j π * (x lastSource + η * j * x lastTarget) * neighborAxis j η i := by
  simp only [neighborMatrix_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    star_neighborAxis_dotProduct, op_smul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- When `j * conj j = 0`, the neighbour matrix `γ = 1 + A ρ ρ*` scales `ρ` by `1 + A`. -/
theorem neighborMatrix_mulVec_neighborAxis {j : R} (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    neighborMatrix j η π *ᵥ neighborAxis (X := X) (X'' := X'') j η =
      (1 + neighborScale j π) • neighborAxis j η := by
  rw [neighborMatrix_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    star_neighborAxis_dotProduct_self hjj, MulOpposite.op_one, one_smul, add_smul, one_smul]

/-- The neighbour matrix `γ = 1 + A ρ ρ*` fixes every vector orthogonal to `ρ`. -/
theorem neighborMatrix_mulVec_of_star_dotProduct_eq_zero (j η : R) (π : Rˣ)
    {x : PairIndex X X'' → R} (hx : star (neighborAxis j η) ⬝ᵥ x = 0) :
    neighborMatrix j η π *ᵥ x = x := by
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

/-- For an idempotent `j` with `j * conj j = 0` the neighbour matrix `γ = 1 + A ρ ρ*` is unitary. -/
theorem neighborMatrix_mem_unitaryGroup {j : R} (hj : IsIdempotentElem j) (hjj : j * star j = 0)
    (η : R) (π : Rˣ) :
    neighborMatrix (X := X) (X'' := X'') j η π ∈ unitaryGroup (PairIndex X X'') R := by
  let z : unitary R := ⟨1 + neighborScale j π,
    Unitary.mem_iff_star_mul_self.2 (star_one_add_neighborScale_mul hj hjj π)⟩
  have hz : (z : R) - 1 = neighborScale j π := add_sub_cancel_left _ _
  have h := one_add_smul_vecMulVec_star_mem_unitaryGroup (neighborAxis (X := X) (X'' := X'') j η)
    (star_neighborAxis_dotProduct_self hjj η) z
  rwa [hz] at h

/-- For an idempotent `j` with `j * conj j = 0` the neighbour matrix satisfies `γ* γ = 1`. -/
theorem conjTranspose_neighborMatrix_mul_self {j : R} (hj : IsIdempotentElem j)
    (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    (neighborMatrix (X := X) (X'' := X'') j η π)ᴴ * neighborMatrix j η π = 1 :=
  mem_unitaryGroup_iff'.1 (neighborMatrix_mem_unitaryGroup hj hjj η π)

variable (X X'') in
/-- The neighbour matrix `γ` as an element of the unitary group, for an idempotent `j` with
`j * conj j = 0`. -/
def neighborUnitary {j : R} (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) :
    unitaryGroup (PairIndex X X'') R :=
  ⟨neighborMatrix j η π, neighborMatrix_mem_unitaryGroup hj hjj η π⟩

/-- The matrix of `neighborUnitary` is the neighbour matrix `γ`. -/
@[simp]
theorem coe_neighborUnitary {j : R} (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R)
    (π : Rˣ) :
    (neighborUnitary X X'' hj hjj η π : Matrix (PairIndex X X'') (PairIndex X X'') R) =
      neighborMatrix j η π :=
  (rfl)

end TauCeti.ThetaLift
