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

/-- A matrix over a local ring whose `i`-th column lies in the maximal ideal and whose
`(· ≠ i)`-block has unit determinant. -/
private def IsLineZeroBlock (i : ι) (M : Matrix ι ι R) : Prop :=
  (∀ a, M a i ∈ maximalIdeal R) ∧ IsUnit (M.toBlock (· ≠ i) (· ≠ i)).det

/-- If the off-diagonal entries of column `i` of `A` lie in the maximal ideal, then taking the
`(· ≠ i)`-block modulo the maximal ideal is multiplicative on `A * B`. -/
private theorem toBlock_mul_map_residue {i : ι} {A B : Matrix ι ι R}
    (hA : ∀ a, a ≠ i → A a i ∈ maximalIdeal R) :
    ((A * B).toBlock (· ≠ i) (· ≠ i)).map (residue R) =
      (A.toBlock (· ≠ i) (· ≠ i)).map (residue R) *
        (B.toBlock (· ≠ i) (· ≠ i)).map (residue R) := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Matrix.map_apply, toBlock_apply, Matrix.mul_apply, map_sum, map_mul]
  have hzero : residue R (A a i) = 0 := by
    rw [residue_eq_zero_iff]
    exact hA a ha
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, zero_mul, zero_add]
  exact Finset.sum_subtype (Finset.univ.erase i) (fun _ ↦ by simp [Finset.mem_erase])
    (fun x ↦ residue R (A a x) * residue R (B x b))

/-- A matrix in `GL_ι(R)` whose `i`-th column is congruent to a multiple of `eᵢ` has unit
`(· ≠ i)`-block determinant. -/
private theorem isUnit_det_toBlock_of_mem_line {i : ι} {γ : GL ι R}
    (hγ : ∀ a, a ≠ i → (γ : Matrix ι ι R) a i ∈ maximalIdeal R) :
    IsUnit ((γ : Matrix ι ι R).toBlock (· ≠ i) (· ≠ i)).det := by
  have hmul : (((γ : Matrix ι ι R) * (γ⁻¹ : GL ι R)).toBlock (· ≠ i) (· ≠ i)).map (residue R) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext ⟨a, _⟩ ⟨b, _⟩
    simp [Matrix.one_apply]
  rw [toBlock_mul_map_residue hγ] at hmul
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have hne : residue R ((γ : Matrix ι ι R).toBlock (· ≠ i) (· ≠ i)).det ≠ 0 :=
    left_ne_zero_of_mul (hdet.symm ▸ one_ne_zero)
  exact notMem_maximalIdeal.mp (by rwa [← residue_eq_zero_iff])

/-- A product of two matrices satisfying `IsLineZeroBlock` (or of a line-stabilising `γ ∈ GL_ι(R)`
and an `IsLineZeroBlock` matrix) has unit `(· ≠ i)`-block determinant. -/
private theorem isUnit_det_toBlock_mul {i : ι} {A B : Matrix ι ι R}
    (hA_col : ∀ a, a ≠ i → A a i ∈ maximalIdeal R)
    (hA_det : IsUnit (A.toBlock (· ≠ i) (· ≠ i)).det)
    (hB_det : IsUnit (B.toBlock (· ≠ i) (· ≠ i)).det) :
    IsUnit ((A * B).toBlock (· ≠ i) (· ≠ i)).det := by
  have hdet : residue R ((A * B).toBlock (· ≠ i) (· ≠ i)).det =
      residue R (A.toBlock (· ≠ i) (· ≠ i)).det *
        residue R (B.toBlock (· ≠ i) (· ≠ i)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, toBlock_mul_map_residue hA_col, det_mul,
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det]
  have hne : residue R ((A * B).toBlock (· ≠ i) (· ≠ i)).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero ((hA_det.map (residue R)).ne_zero) ((hB_det.map (residue R)).ne_zero)
  exact notMem_maximalIdeal.mp (by rwa [← residue_eq_zero_iff])

private theorem isLineZeroBlock_mul {i : ι} {M₁ M₂ : Matrix ι ι R}
    (h₁ : IsLineZeroBlock i M₁) (h₂ : IsLineZeroBlock i M₂) :
    IsLineZeroBlock i (M₁ * M₂) :=
  ⟨fun _ ↦ Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_left _ _ (h₂.1 c),
    isUnit_det_toBlock_mul (fun a _ ↦ h₁.1 a) h₁.2 h₂.2⟩

private theorem exists_isLineZeroBlock_of_mem_doubleCoset {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {g : GL ι K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) :
    ∃ M : Matrix ι ι R, M.map (algebraMap R K) = (g : Matrix ι ι K) ∧ IsLineZeroBlock i M := by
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
  have hT : IsLineZeroBlock i T := by
    refine ⟨fun r ↦ ?_, ?_⟩
    · by_cases hri : r = i <;> simp [T, hri, hϖ]
    · rw [toBlock_diagonal_self, det_diagonal,
        Finset.prod_eq_one fun x _ ↦ by simp [x.property]]
      exact isUnit_one
  have hγ₁T : IsLineZeroBlock i ((γ₁ : Matrix ι ι R) * T) :=
    ⟨fun r ↦ Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_left _ _ (hT.1 c),
      isUnit_det_toBlock_mul hγ₁ (isUnit_det_toBlock_of_mem_line hγ₁) hT.2⟩
  refine ⟨((γ₁ : Matrix ι ι R) * T) * (γ₂ : Matrix ι ι R), ?_, ?_, ?_⟩
  · simp [Matrix.map_mul, GeneralLinearGroup.val_map_apply, hT_map]
  · intro r
    refine Ideal.sum_mem _ fun c _ ↦ ?_
    by_cases hci : c = i
    · subst hci; exact Ideal.mul_mem_right _ _ (hγ₁T.1 r)
    · exact Ideal.mul_mem_left _ _ (hγ₂ c hci)
  · exact isUnit_det_toBlock_mul (fun r _ ↦ hγ₁T.1 r) hγ₁T.2 (isUnit_det_toBlock_of_mem_line hγ₂)

private theorem exists_isLineZeroBlock_of_mem_doubleCoset_pow {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ} (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ (doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) ^ m) :
    ∃ M : Matrix ι ι R, M.map (algebraMap R K) = (g : Matrix ι ι K) ∧ IsLineZeroBlock i M := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n generalizing g with
    | zero =>
      rw [pow_one] at hg
      exact exists_isLineZeroBlock_of_mem_doubleCoset hϖ hπ hg
    | succ n ih =>
      rw [pow_succ'] at hg
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨M₁, hM₁_map, hM₁⟩ := exists_isLineZeroBlock_of_mem_doubleCoset hϖ hπ hu
      obtain ⟨M₂, hM₂_map, hM₂⟩ := ih hv
      refine ⟨M₁ * M₂, ?_, isLineZeroBlock_mul hM₁ hM₂⟩
      rw [Matrix.map_mul, hM₁_map, hM₂_map, Units.val_mul]

/-- Every element of the double coset `J diag(1, …, π, …, 1) J` for the stabiliser `J` of the line
`k eᵢ` modulo the maximal ideal has a simple zero modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_doubleCoset_lineParahoric {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {g : GL ι K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  obtain ⟨M, hM_map, hM⟩ := exists_isLineZeroBlock_of_mem_doubleCoset hϖ hπ hg
  exact hM_map ▸ Matrix.HasSimpleZero.of_forall_mem_maximalIdeal hM.1 hM.2

/-- Every element of the `m`-fold product `(J diag(1, …, π, …, 1) J) ^ m` (`m ≠ 0`) has a simple
zero modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ} (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ (doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) ^ m) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  obtain ⟨M, hM_map, hM⟩ := exists_isLineZeroBlock_of_mem_doubleCoset_pow hϖ hπ hm hg
  exact hM_map ▸ Matrix.HasSimpleZero.of_forall_mem_maximalIdeal hM.1 hM.2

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
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  have hsub := HeckeFunctionAlgebra.support_pow_subset
    (HeckeFunctionAlgebra.indicatorDoubleCoset (lineParahoric R K i) A
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π))) hm hg
  have hsupp : Function.support
      (HeckeFunctionAlgebra.indicatorDoubleCoset (lineParahoric R K i) A
        (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) : GL ι K → A) ⊆
      doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
        (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i) :=
    fun _ hx ↦ Set.mem_of_indicator_ne_zero
      (by rwa [HeckeFunctionAlgebra.coe_indicatorDoubleCoset] at hx)
  exact hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric hϖ hπ hm
    (pow_le_pow_left hsupp m hsub)

end HeckeRing.GLn
