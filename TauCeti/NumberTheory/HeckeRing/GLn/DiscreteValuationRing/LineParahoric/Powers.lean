/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.SimpleZero
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset

/-!
# Support of powers of the raising Hecke element for the stabiliser of a line

Let `R` be a local ring with maximal ideal `𝔪`, `K` an `R`-algebra, `ι` a finite index type,
`i ∈ ι`, and `J = HeckeRing.GLn.lineParahoric R K i ⊆ GL_ι(K)` the stabiliser of the line `k eᵢ`
modulo `𝔪`. Let `ϖ ∈ 𝔪` map to a unit `π ∈ Kˣ` and put `t = diag(1, …, π, …, 1)` with `π` in
position `i`.

Every matrix `M ∈ M_ι(R)` whose `i`-th column lies in `𝔪` and whose `(· ≠ i)`-block has unit
determinant maps to a matrix over `K` with a simple zero modulo `𝔪`
(`Matrix.HasSimpleZero.of_forall_mem_maximalIdeal`). Modulo `𝔪`, such matrices have block shape
`(0 ∗; 0 g')` with `g'` invertible, while matrices in `J` have block shape `(a ∗; 0 h')` with
`h'` invertible. Consequently, this class of matrices contains `diag(1, …, ϖ, …, 1)` and is closed
under matrix multiplication and under left and right multiplication by `J`. It follows that every
element of the `m`-fold pointwise product `(J t J) ^ m` for `m ≠ 0` has a simple zero modulo `𝔪`
(`HeckeRing.GLn.hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric`).

Whenever `[J : J ∩ t J t⁻¹]` is finite — in particular when `R` is a discrete valuation ring with
finite residue field and uniformizer `ϖ` (`HeckeRing.GLn.isFiniteRelIndex_conjAct_lineParahoric`)
— the indicator `1_{J t J}` belongs to the Hecke function algebra `J.HeckeFunctionAlgebra A` for
any commutative semiring `A`. Every element in the support of `(1_{J t J}) ^ m` (`m ≠ 0`) lies in
`(J t J) ^ m` and therefore has a simple zero modulo `𝔪`
(`HeckeRing.GLn.hasSimpleZero_of_mem_support_pow_indicatorDoubleCoset_lineParahoric`). Over a
characteristic-zero semiring `A`,
`Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_of_isCosetSystem` identifies this
support with the union of the left cosets `(b (c 0) * ⋯ * b (c (m - 1))) J` for any finite coset
system `b` of `J t J / J`.

## Main results

* `HeckeRing.GLn.hasSimpleZero_of_mem_doubleCoset_lineParahoric`,
  `HeckeRing.GLn.hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric`: every element of `J t J` and
  of `(J t J) ^ m` (`m ≠ 0`) has a simple zero modulo `𝔪`.
* `HeckeRing.GLn.hasSimpleZero_of_mem_support_pow_indicatorDoubleCoset_lineParahoric`: for `m ≠ 0`,
  every element in the support of `(1_{J t J}) ^ m` in `J.HeckeFunctionAlgebra A` has a simple zero
  modulo `𝔪`.

## References

The statements follow grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `Lib/Adelic/TraceFormula/LineStabiliser.lean` (`New.lineHecke_pow_mem_spanOn`).
-/

public section

open DoubleCoset IsLocalRing Matrix Subgroup
open scoped Pointwise

namespace HeckeRing.GLn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsLocalRing R]
  {K : Type*} [CommRing K] [Algebra R K]

private theorem exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset
    {i : ι} {ϖ : R} {π : Kˣ} (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {g : GL ι K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) :
    ∃ M : Matrix ι ι R, M.map (algebraMap R K) = (g : Matrix ι ι K) ∧
      (∀ a, M a i ∈ maximalIdeal R) ∧ IsUnit (M.toBlock (· ≠ i) (· ≠ i)).det := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hg
  obtain ⟨γ₁, rfl, hγ₁⟩ := mem_lineParahoric_iff.mp ha
  obtain ⟨γ₂, rfl, hγ₂⟩ := mem_lineParahoric_iff.mp hb
  let T : Matrix ι ι R := Matrix.diagonal (Pi.mulSingle i ϖ)
  have hT_map : T.map (algebraMap R K) =
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π) : Matrix ι ι K) := by
    ext r s
    by_cases hrs : r = s
    · subst hrs
      by_cases hri : r = i <;> simp [T, hri, hπ]
    · simp [T, hrs]
  have hT_col : ∀ r, T r i ∈ maximalIdeal R := fun r ↦ by
    by_cases hri : r = i <;> simp [T, hri, hϖ]
  have hT_det : IsUnit (T.toBlock (· ≠ i) (· ≠ i)).det := by
    rw [toBlock_diagonal_self, det_diagonal, Finset.prod_eq_one fun x _ ↦ by simp [x.property]]
    exact isUnit_one
  have hγ₁T := forall_mul_mem_maximalIdeal_and_isUnit_det_toBlock_left hγ₁
    (GeneralLinearGroup.isUnit_det_toBlock_of_forall_mem_maximalIdeal hγ₁) hT_col hT_det
  have hγ₁Tγ₂ := forall_mul_mem_maximalIdeal_and_isUnit_det_toBlock_right hγ₁T.1 hγ₁T.2 hγ₂
    (GeneralLinearGroup.isUnit_det_toBlock_of_forall_mem_maximalIdeal hγ₂)
  exact ⟨((γ₁ : Matrix ι ι R) * T) * (γ₂ : Matrix ι ι R), by
    simp [Matrix.map_mul, GeneralLinearGroup.val_map_apply, hT_map], hγ₁Tγ₂⟩

private theorem exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset_pow
    {i : ι} {ϖ : R} {π : Kˣ} (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ}
    (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ (doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) ^ m) :
    ∃ M : Matrix ι ι R, M.map (algebraMap R K) = (g : Matrix ι ι K) ∧
      (∀ a, M a i ∈ maximalIdeal R) ∧ IsUnit (M.toBlock (· ≠ i) (· ≠ i)).det := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n generalizing g with
    | zero =>
      rw [pow_one] at hg
      exact exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset hϖ hπ hg
    | succ n ih =>
      rw [pow_succ'] at hg
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨M₁, hM₁_map, hM₁_col, hM₁_det⟩ :=
        exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset hϖ hπ hu
      obtain ⟨M₂, hM₂_map, hM₂_col, hM₂_det⟩ := ih hv
      exact ⟨M₁ * M₂, by rw [Matrix.map_mul, hM₁_map, hM₂_map, Units.val_mul],
        forall_mul_mem_maximalIdeal_and_isUnit_det_toBlock_left (fun a _ ↦ hM₁_col a) hM₁_det
          hM₂_col hM₂_det⟩

/-- Every element of the double coset `J diag(1, …, π, …, 1) J` for the stabiliser `J` of the line
`k eᵢ` modulo the maximal ideal has a simple zero modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_doubleCoset_lineParahoric {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {g : GL ι K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  obtain ⟨M, hM_map, hM_col, hM_det⟩ :=
    exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset hϖ hπ hg
  exact hM_map ▸ Matrix.HasSimpleZero.of_forall_mem_maximalIdeal hM_col hM_det

/-- Every element of the `m`-fold product `(J diag(1, …, π, …, 1) J) ^ m` (`m ≠ 0`) has a simple
zero modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ} (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ (doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) ^ m) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  obtain ⟨M, hM_map, hM_col, hM_det⟩ :=
    exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset_pow hϖ hπ hm hg
  exact hM_map ▸ Matrix.HasSimpleZero.of_forall_mem_maximalIdeal hM_col hM_det

/-- **Simple-zero support of powers of `1_{J t J}`**: for `m ≠ 0`, every element in the support
of `(1_{J t J}) ^ m` in the Hecke function algebra `J.HeckeFunctionAlgebra A` has a simple zero
modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_support_pow_indicatorDoubleCoset_lineParahoric
    {A : Type*} [CommSemiring A] {i : ι} {ϖ : R} {π : Kˣ}
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) •
      lineParahoric R K i).IsFiniteRelIndex (lineParahoric R K i)]
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ} (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ Function.support (⇑(HeckeFunctionAlgebra.indicatorDoubleCoset (lineParahoric R K i) A
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) ^ m) : GL ι K → A)) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) :=
  hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric hϖ hπ hm
    (pow_le_pow_left
      (HeckeFunctionAlgebra.support_indicatorDoubleCoset_subset (lineParahoric R K i) A
        (GeneralLinearGroup.diagonal (Pi.mulSingle i π))) m
      (HeckeFunctionAlgebra.support_pow_subset _ hm hg))

end HeckeRing.GLn
