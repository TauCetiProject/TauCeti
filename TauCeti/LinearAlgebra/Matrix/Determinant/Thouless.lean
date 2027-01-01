/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Thouless' theorem for Slater determinants

The normalized Slater determinant of a finite family of orbitals in a finite-dimensional
one-particle space is an antisymmetric function on configurations. Its inner products are
determinants of overlap matrices. Thouless' theorem parametrizes every Slater determinant
that is not orthogonal to a given orthonormal one by a unique operator mapping the occupied
orbitals into their orthogonal complement. This operator has square zero, and the transformed
determinant is obtained by applying its exponential in every particle.

## Main definitions

* `TauCeti.HartreeFock.slater`: the normalized Slater determinant of a family of orbitals.
* `TauCeti.HartreeFock.orbitalDensity`: the sum of the rank-one operators of a family of orbitals.

## Main results

* `TauCeti.HartreeFock.inner_slater`: the overlap of two Slater determinants.
* `TauCeti.HartreeFock.thouless`: existence and uniqueness of the Thouless parametrization.

## References

* D. J. Thouless, *Stability conditions and nuclear rotations in the Hartree–Fock theory*,
  Nuclear Phys. 21 (1960), 225–232.
-/

public section

namespace TauCeti.HartreeFock

open Matrix

variable {ι : Type*} {N : ℕ}

/-- The normalized Slater determinant of the orbitals `φ`. In the matrix, rows are indexed by
particles and columns by orbitals. -/
noncomputable def slater (φ : Fin N → ι → ℂ) : (Fin N → ι) → ℂ :=
  fun x ↦ ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) * (Matrix.of fun i j ↦ φ j (x i)).det

/-- The sum of the rank-one operators `v ↦ ⟨φ i, v⟩ φ i`, where `⟨u, v⟩ = star u ⬝ᵥ v`. -/
def orbitalDensity (φ : Fin N → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ i, vecMulVec (φ i) (star (φ i))

/-- The value of a Slater determinant at a configuration. -/
theorem slater_apply (φ : Fin N → ι → ℂ) (x : Fin N → ι) :
    slater φ x =
      ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) * (Matrix.of fun i j ↦ φ j (x i)).det := (rfl)

/-- The orbital density as a sum of rank-one matrices. -/
theorem orbitalDensity_def (φ : Fin N → ι → ℂ) :
    orbitalDensity φ = ∑ i, vecMulVec (φ i) (star (φ i)) := (rfl)

/-- Taking linear combinations of the orbitals multiplies their Slater determinant by the
determinant of the coefficient matrix. -/
theorem slater_sum_smul (φ : Fin N → ι → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    slater (fun j ↦ ∑ k, M k j • φ k) = M.det • slater φ := by
  ext x
  have h : (Matrix.of fun i j ↦ (∑ k, M k j • φ k) (x i)) =
      (Matrix.of fun i k ↦ φ k (x i)) * M := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  simp only [slater_apply, h, det_mul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma star_det_orbitals (φ : Fin N → ι → ℂ) (x : Fin N → ι) :
    star (Matrix.of fun i j ↦ φ j (x i)).det =
      ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∏ i, star (φ i (x (σ i))) := by
  rw [det_apply', star_sum]
  simp [star_prod]

private lemma normalization :
    star (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ)) *
      (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ)) * (N.factorial : ℂ) = 1 := by
  have hr : (Real.sqrt (N.factorial : ℝ))⁻¹ * (Real.sqrt (N.factorial : ℝ))⁻¹ *
      (N.factorial : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
  simpa using hc

variable [Fintype ι]

private lemma sum_vecMulVec_star_mulVec (w φ : Fin N → ι → ℂ) (v : ι → ℂ) :
    (∑ i, vecMulVec (w i) (star (φ i))) *ᵥ v = ∑ i, (star (φ i) ⬝ᵥ v) • w i := by
  ext p
  simp [Matrix.sum_mulVec, vecMulVec_mulVec, mul_comm]

/-- The orbital density acts by `v ↦ ∑ i, ⟨φ i, v⟩ • φ i`. -/
@[simp]
theorem orbitalDensity_mulVec (φ : Fin N → ι → ℂ) (v : ι → ℂ) :
    orbitalDensity φ *ᵥ v = ∑ i, (star (φ i) ⬝ᵥ v) • φ i :=
  sum_vecMulVec_star_mulVec φ φ v

/-- Inner products with the orbitals of an orthonormal family are unchanged by applying its
density. -/
theorem inner_orbitalDensity {φ : Fin N → ι → ℂ}
    (hφ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0) (k : Fin N) (v : ι → ℂ) :
    star (φ k) ⬝ᵥ (orbitalDensity φ *ᵥ v) = star (φ k) ⬝ᵥ v := by
  simp [dotProduct_sum, dotProduct_smul, hφ]

/-- The density of an orthonormal family fixes each of its orbitals. -/
theorem orbitalDensity_mulVec_self {φ : Fin N → ι → ℂ}
    (hφ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0) (j : Fin N) :
    orbitalDensity φ *ᵥ φ j = φ j := by
  simp [hφ]

/-- The density of an orthonormal family is an idempotent matrix. -/
theorem orbitalDensity_mul_self {φ : Fin N → ι → ℂ}
    (hφ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0) :
    orbitalDensity φ * orbitalDensity φ = orbitalDensity φ := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec]
  calc
    orbitalDensity φ *ᵥ (orbitalDensity φ *ᵥ v) =
        ∑ i, (star (φ i) ⬝ᵥ (orbitalDensity φ *ᵥ v)) • φ i := orbitalDensity_mulVec _ _
    _ = ∑ i, (star (φ i) ⬝ᵥ v) • φ i := by
      simp only [inner_orbitalDensity hφ]
    _ = orbitalDensity φ *ᵥ v := (orbitalDensity_mulVec _ _).symm

private lemma sum_comp_perm (σ : Equiv.Perm (Fin N)) (F : (Fin N → ι) → ℂ) :
    ∑ x : Fin N → ι, F (x ∘ σ) = ∑ x : Fin N → ι, F x :=
  (Equiv.arrowCongr σ.symm (Equiv.refl ι)).sum_comp F

private lemma overlap_perm (φ ψ : Fin N → ι → ℂ) (σ : Equiv.Perm (Fin N)) :
    ∑ x : Fin N → ι, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        (∏ i, star (φ i (x (σ i)))) * (Matrix.of fun i j ↦ ψ j (x i)).det =
      ∑ f : Fin N → ι, (∏ i, star (φ i (f i))) * (Matrix.of fun i j ↦ ψ j (f i)).det := by
  rw [← sum_comp_perm σ
    (fun f ↦ (∏ i, star (φ i (f i))) * (Matrix.of fun i j ↦ ψ j (f i)).det)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : (Matrix.of fun i j ↦ ψ j ((x ∘ σ) i)) =
      (Matrix.of fun i j ↦ ψ j (x i)).submatrix σ id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq]
  rw [h, det_permute]
  simp only [Function.comp_apply]
  ring

private lemma rectangular_overlap (φ ψ : Fin N → ι → ℂ) :
    (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det =
      ∑ f : Fin N → ι, (∏ i, star (φ i (f i))) * (Matrix.of fun i j ↦ ψ j (f i)).det := by
  have h : (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j) =
      (Matrix.of fun (k : Fin N) (p : ι) ↦ star (φ k p)) *
        (Matrix.of fun (p : ι) (j : Fin N) ↦ ψ j p) := by
    ext i j
    simp [Matrix.mul_apply, dotProduct]
  rw [h, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
  -- Selecting rows f of the matrix of orbitals is the matrix of those orbitals at f.
  rfl

/-- The inner product of two Slater determinants is the determinant of the matrix of inner
products of their orbitals. -/
theorem inner_slater (φ ψ : Fin N → ι → ℂ) :
    star (slater φ) ⬝ᵥ slater ψ = (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det := by
  have h : ∑ x : Fin N → ι, star (Matrix.of fun i j ↦ φ j (x i)).det *
      (Matrix.of fun i j ↦ ψ j (x i)).det =
      (N.factorial : ℂ) * (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det := by
    simp_rw [star_det_orbitals, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [overlap_perm]
    rw [rectangular_overlap]
    simp [Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  calc
    star (slater φ) ⬝ᵥ slater ψ =
        (star (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ)) *
          (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ))) *
        ∑ x : Fin N → ι, star (Matrix.of fun i j ↦ φ j (x i)).det *
          (Matrix.of fun i j ↦ ψ j (x i)).det := by
      simp only [dotProduct, Pi.star_apply, slater_apply, star_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    _ = _ := by
      rw [h, ← mul_assoc, normalization, one_mul]

variable [DecidableEq ι]

private lemma perm_eq_one_of_overlap {i : Fin N} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ k j, k ≠ i → H k j = if k = j then 1 else 0) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ j, H (σ j) j ≠ 0) : σ = 1 := by
  have hcases : ∀ j, σ j = j ∨ σ j = i ∨ j = i := by
    intro j
    by_cases h : σ j = i
    · exact Or.inr (Or.inl h)
    · by_cases hne : σ j = j
      · exact Or.inl hne
      · exact (hσ j (by rw [hH _ _ h, ite_eq_right hne])).elim
  have hfix : ∀ j, j ≠ i → σ j = j := by
    intro j hj
    rcases hcases j with h | h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := σ.surjective j
      have hki : k = i := by
        by_contra hki
        rcases hcases k with hkk | hkk | hkk
        · have hkj : k = j := hkk.symm.trans hk
          apply hj
          calc j = σ k := hk.symm
            _ = σ j := by rw [hkj]
            _ = i := h
        · exact hj (hk.symm.trans hkk)
        · exact hki hkk
      subst k
      exact hσ i (by rw [hk, hH _ _ hj, ite_eq_right hj])
    · exact (hj h).elim
  ext j
  by_cases hj : j = i
  · subst hj
    obtain ⟨k, hk⟩ := σ.surjective j
    by_cases hkj : k = j
    · subst k
      simp [hk]
    · exact (hkj ((hfix k hkj).symm.trans hk)).elim
  · simp [hfix j hj]

section
variable {φ : Fin N → ι → ℂ} {X : Matrix ι ι ℂ}
  (hφ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0)
  (hX : (1 - orbitalDensity φ) * X * orbitalDensity φ = X)
include hφ hX

/-- An operator of Thouless form lands in the orthogonal complement of the occupied orbitals. -/
theorem orbitalDensity_mul_eq_zero_of_thouless : orbitalDensity φ * X = 0 := by
  calc
    orbitalDensity φ * X =
        orbitalDensity φ * ((1 - orbitalDensity φ) * X * orbitalDensity φ) := by rw [hX]
    _ = (orbitalDensity φ - orbitalDensity φ * orbitalDensity φ) * X * orbitalDensity φ := by
      noncomm_ring
    _ = 0 := by simp [orbitalDensity_mul_self hφ]

/-- An operator of Thouless form is unchanged by first projecting onto the occupied orbitals. -/
theorem thouless_mul_orbitalDensity : X * orbitalDensity φ = X := by
  calc
    X * orbitalDensity φ =
        ((1 - orbitalDensity φ) * X * orbitalDensity φ) * orbitalDensity φ := by rw [hX]
    _ = (1 - orbitalDensity φ) * X * (orbitalDensity φ * orbitalDensity φ) := by
      simp only [mul_assoc]
    _ = X := by rw [orbitalDensity_mul_self hφ, hX]

/-- An operator of Thouless form has square zero. -/
theorem thouless_mul_self : X * X = 0 := by
  calc
    X * X = X * orbitalDensity φ * X := by rw [thouless_mul_orbitalDensity hφ hX]
    _ = X * (orbitalDensity φ * X) := mul_assoc _ _ _
    _ = 0 := by rw [orbitalDensity_mul_eq_zero_of_thouless hφ hX, mul_zero]

/-- The image of an operator of Thouless form is orthogonal to every occupied orbital. -/
theorem star_dotProduct_thouless_mulVec (k : Fin N) (v : ι → ℂ) :
    star (φ k) ⬝ᵥ (X *ᵥ v) = 0 := by
  rw [← inner_orbitalDensity hφ k (X *ᵥ v), mulVec_mulVec,
    orbitalDensity_mul_eq_zero_of_thouless hφ hX, zero_mulVec, dotProduct_zero]

/-- An operator of Thouless form is determined by its values on the occupied orbitals. -/
theorem thouless_mulVec (v : ι → ℂ) :
    X *ᵥ v = ∑ i, (star (φ i) ⬝ᵥ v) • (X *ᵥ φ i) := by
  calc
    X *ᵥ v = (X * orbitalDensity φ) *ᵥ v := by rw [thouless_mul_orbitalDensity hφ hX]
    _ = X *ᵥ ∑ i, (star (φ i) ⬝ᵥ v) • φ i := by rw [← mulVec_mulVec, orbitalDensity_mulVec]
    _ = _ := by simp [mulVec_sum, mulVec_smul]

private lemma overlap_update {a : ι → ℂ} (ha : ∀ k, star (φ k) ⬝ᵥ a = 0) (i k j : Fin N) :
    star (Function.update φ i a k) ⬝ᵥ (φ j + X *ᵥ φ j) =
      if k = i then star a ⬝ᵥ (X *ᵥ φ j) else if k = j then 1 else 0 := by
  by_cases hk : k = i
  · subst hk
    have hai : star a ⬝ᵥ φ j = 0 := by rw [star_dotProduct, ha j, star_zero]
    simp [dotProduct_add, hai]
  · simp [hk, dotProduct_add, hφ, star_dotProduct_thouless_mulVec hφ hX]

/-- The single-excitation amplitudes of a Thouless transformation are overlaps with the Slater
determinants obtained by replacing one orbital by an orthogonal vector. -/
theorem inner_slater_update_thouless {a : ι → ℂ} (ha : ∀ k, star (φ k) ⬝ᵥ a = 0) (i : Fin N) :
    star (slater (Function.update φ i a)) ⬝ᵥ slater (fun j ↦ φ j + X *ᵥ φ j)
      = star a ⬝ᵥ (X *ᵥ φ i) := by
  rw [inner_slater, det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp only [map_one, Equiv.Perm.one_apply, overlap_update hφ hX ha, Matrix.of_apply]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro σ _ hσ
    have : ∃ j, (Matrix.of fun k j ↦
        star (Function.update φ i a k) ⬝ᵥ (φ j + X *ᵥ φ j)) (σ j) j = 0 := by
      by_contra h
      push Not at h
      apply hσ
      apply perm_eq_one_of_overlap (i := i)
        (H := Matrix.of fun k j ↦ star (Function.update φ i a k) ⬝ᵥ (φ j + X *ᵥ φ j))
      · intro k j hk
        simpa [hk] using overlap_update hφ hX ha i k j
      · exact h
    obtain ⟨j, hj⟩ := this
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  · simp

/-- The exponential of an operator of Thouless form is `1 + X`. -/
theorem exp_thouless : NormedSpace.exp X = 1 + X := by
  have hp : ∀ n : ℕ, X ^ (n + 2) = 0 := by
    intro n
    induction n with
    | zero => simpa [pow_two] using thouless_mul_self hφ hX
    | succ n ih => rw [pow_succ, ih, zero_mul]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    have : 2 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' this
    simp [hp m]

end

omit [DecidableEq ι] in
private lemma inner_normalized {φ ψ : Fin N → ι → ℂ}
    (hM : IsUnit (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det) (l j : Fin N) :
    star (φ l) ⬝ᵥ (∑ k, (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j)⁻¹ k j • ψ k) =
      if l = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hM) l) j
  simpa [dotProduct_sum, dotProduct_smul, Matrix.mul_apply, Matrix.one_apply, mul_comm] using h

private lemma thouless_exists (φ ψ : Fin N → ι → ℂ)
    (hφ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0)
    (hc : star (slater φ) ⬝ᵥ slater ψ ≠ 0) :
    ∃ X : Matrix ι ι ℂ, (1 - orbitalDensity φ) * X * orbitalDensity φ = X ∧
      slater ψ = (star (slater φ) ⬝ᵥ slater ψ) • slater (fun i ↦ φ i + X *ᵥ φ i) := by
  set M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j with _
  have hcM : star (slater φ) ⬝ᵥ slater ψ = M.det := inner_slater φ ψ
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hcM ▸ hc)
  set χ : Fin N → ι → ℂ := fun j ↦ ∑ k, M⁻¹ k j • ψ k with hχ
  have hinner : ∀ l j, star (φ l) ⬝ᵥ χ j = if l = j then 1 else 0 :=
    fun l j ↦ inner_normalized hunit l j
  have hγ : ∀ j, orbitalDensity φ *ᵥ χ j = φ j := fun j ↦ by simp [hinner]
  set X : Matrix ι ι ℂ := ∑ j, vecMulVec (χ j - orbitalDensity φ *ᵥ χ j) (star (φ j))
    with _
  have hXv : ∀ v, X *ᵥ v =
      ∑ j, (star (φ j) ⬝ᵥ v) • (χ j - orbitalDensity φ *ᵥ χ j) :=
    fun v ↦ sum_vecMulVec_star_mulVec _ _ v
  have hleft : (1 - orbitalDensity φ) * X = X := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, hXv, sub_mulVec, one_mulVec, mulVec_sum, sub_eq_self]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mulVec_smul, mulVec_sub, mulVec_mulVec, orbitalDensity_mul_self hφ, sub_self, smul_zero]
  have hright : X * orbitalDensity φ = X := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, hXv, hXv]
    simp only [inner_orbitalDensity hφ]
  refine ⟨X, by rw [hleft, hright], ?_⟩
  have hfamily : (fun j ↦ φ j + X *ᵥ φ j) = χ := by
    funext j
    simp [hXv, hφ, hγ]
  have hdet : M⁻¹.det * M.det = 1 := by
    rw [← det_mul, Matrix.nonsing_inv_mul _ hunit, det_one]
  rw [hfamily, hχ, slater_sum_smul, smul_smul, hcM, mul_comm, hdet, one_smul]

open scoped ComplexOrder in
/-- **Thouless' theorem.** If the Slater determinant of `ψ` is not orthogonal to that of an
orthonormal family `φ`, there is a unique operator `X` from the occupied space into its orthogonal
complement such that `slater ψ` is the overlap multiplied by the Slater determinant of
`φ i + X *ᵥ φ i`. -/
theorem thouless (φ ψ : Fin N → ι → ℂ)
    (hφ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0)
    (hc : star (slater φ) ⬝ᵥ slater ψ ≠ 0) :
    ∃! X : Matrix ι ι ℂ, (1 - orbitalDensity φ) * X * orbitalDensity φ = X ∧
      slater ψ = (star (slater φ) ⬝ᵥ slater ψ) • slater (fun i ↦ φ i + X *ᵥ φ i) := by
  obtain ⟨X, hX, hXs⟩ := thouless_exists φ ψ hφ hc
  refine ⟨X, ⟨hX, hXs⟩, ?_⟩
  rintro Y ⟨hY, hYs⟩
  have heq : slater (fun i ↦ φ i + Y *ᵥ φ i) = slater (fun i ↦ φ i + X *ᵥ φ i) :=
    smul_right_injective _ hc (hYs.symm.trans hXs)
  have hpt : ∀ i, Y *ᵥ φ i = X *ᵥ φ i := by
    intro i
    set a := Y *ᵥ φ i - X *ᵥ φ i with hadef
    have ha : ∀ k, star (φ k) ⬝ᵥ a = 0 := by
      intro k
      simp [hadef, dotProduct_sub, star_dotProduct_thouless_mulVec hφ hX,
        star_dotProduct_thouless_mulVec hφ hY]
    have h1 := inner_slater_update_thouless hφ hY ha i
    have h2 := inner_slater_update_thouless hφ hX ha i
    rw [heq, h2] at h1
    have hz : star a ⬝ᵥ a = 0 := by
      rw [hadef, dotProduct_sub, ← hadef, h1, sub_self]
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [thouless_mulVec hφ hY, thouless_mulVec hφ hX]
  simp [hpt]

omit [DecidableEq ι] in
private lemma kronecker_det (A : Matrix ι ι ℂ) (φ : Fin N → ι → ℂ) (x : Fin N → ι) :
    ∑ y : Fin N → ι, (∏ i, A (x i) (y i)) * (Matrix.of fun i j ↦ φ j (y i)).det =
      (Matrix.of fun i j ↦ (A *ᵥ φ j) (x i)).det := by
  have hperm : ∀ σ : Equiv.Perm (Fin N),
      ∑ y : Fin N → ι, (∏ i, A (x i) (y i)) * ∏ i, φ i (y (σ i)) =
        ∏ i, (A *ᵥ φ i) (x (σ i)) := by
    intro σ
    calc
      ∑ y : Fin N → ι, (∏ i, A (x i) (y i)) * ∏ i, φ i (y (σ i)) =
          ∑ y : Fin N → ι, ∏ i, A (x (σ i)) ((y ∘ σ) i) * φ i ((y ∘ σ) i) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        exact (Equiv.prod_comp σ (fun i ↦ A (x i) (y i))).symm
      _ = ∑ z : Fin N → ι, ∏ i, A (x (σ i)) (z i) * φ i (z i) :=
        sum_comp_perm σ (fun z ↦ ∏ i, A (x (σ i)) (z i) * φ i (z i))
      _ = ∏ i, ∑ p, A (x (σ i)) p * φ i p := by
        rw [Fintype.prod_sum]
      _ = _ := by simp [mulVec, dotProduct]
  simp only [det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← hperm σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

omit [DecidableEq ι] in
/-- Applying a matrix to every particle transforms the Slater determinant of the orbitals into
the Slater determinant of the transformed orbitals. -/
theorem kroneckerPower_mulVec_slater (A : Matrix ι ι ℂ) (φ : Fin N → ι → ℂ) :
    A.kroneckerPower (Fin N) *ᵥ slater φ = slater (fun j ↦ A *ᵥ φ j) := by
  ext x
  rw [slater_apply, ← kronecker_det, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, kroneckerPower_apply, slater_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Applying `1 + X` to every particle transforms the Slater determinant of `φ` into the Slater
determinant of the transformed orbitals `φ j + X *ᵥ φ j`. -/
theorem kroneckerPower_thouless (φ : Fin N → ι → ℂ) (X : Matrix ι ι ℂ) :
    (1 + X).kroneckerPower (Fin N) *ᵥ slater φ = slater (fun j ↦ φ j + X *ᵥ φ j) := by
  rw [kroneckerPower_mulVec_slater]
  congr 1
  funext j
  simp [add_mulVec]

end TauCeti.HartreeFock
