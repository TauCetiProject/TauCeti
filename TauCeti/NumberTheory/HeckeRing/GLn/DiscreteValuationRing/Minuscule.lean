/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

import Mathlib.Data.Fintype.Fin
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# The minuscule double cosets of `GL_n` over a discretely valued field

Let `R` be a discrete valuation ring with fraction field `K`, residue field `k` with `q` elements,
and uniformizer `ϖ` with image `π` in `K`. For `0 ≤ j ≤ n` let

```text
η_j = diag(π, …, π, 1, …, 1)        (π in the first j entries)
```

(`HeckeRing.GLn.minusculeDiag π n j`). This file shows that the double coset
`GL_n(R) η_j GL_n(R)` is the union of as many left cosets `g GL_n(R)` as there are
`j`-dimensional subspaces of `kⁿ`, the Gaussian binomial coefficient `[n, j]_q`
(`HeckeRing.GLn.degree_minusculeCoset`). These are the double cosets of the split-place Hecke
operators `T_w^{(j)}`.

The number of left cosets in `K η K` is the relative index `[K : K ∩ η K η⁻¹]`. An element `γ` of
`K = GL_n(R)` lies in `η_j K η_j⁻¹` exactly when `η_j⁻¹ γ η_j` is integral, that is when the
entries `γ_{ab}` with `a < j ≤ b` lie in the maximal ideal: conjugation divides exactly those
entries by `π` (`HeckeRing.GLn.map_mem_conjAct_minusculeDiag_iff`). These are the elements whose
reduction modulo `ϖ` stabilizes the subspace `S_j ⊆ kⁿ` of vectors vanishing in the first `j`
coordinates (`TauCeti.zeroPrefixSubspace`). Reduction `GL_n(R) → GL_n(k)`
is surjective, so the index is that of the stabilizer of `S_j` in `GL_n(k)`, which by the
orbit-stabilizer theorem is the number of `(n - j)`-dimensional subspaces of `kⁿ`, namely
`[n, n - j]_q = [n, j]_q`.

## Main definitions

* `HeckeRing.GLn.minusculeDiag π n j`: the diagonal matrix `diag(π^{(j)}, 1^{(n - j)})`.
* `HeckeRing.GLn.minusculeDiagLift ϖ n j` and `HeckeRing.GLn.minusculeDiagLiftCompl ϖ n j`:
  integral representatives of `η_j` and `π η_j⁻¹`, whose product is `ϖ • 1`.

## Main results

* `HeckeRing.GLn.map_mem_conjAct_minusculeDiag_iff`: the integral points of `η_j GL_n(R) η_j⁻¹`.
* `HeckeRing.GLn.relIndex_conjAct_minusculeDiag`: `[K : K ∩ η_j K η_j⁻¹]` is the index of the
  stabilizer of `S_j` in `GL_n(k)`; it is finite if `k` is
  (`HeckeRing.GLn.isFiniteRelIndex_conjAct_minusculeDiag`).
* `HeckeRing.GLn.exists_map_eq_smul_inv_of_mem_doubleCoset_minusculeDiag`: scaling the inverse
  of an element of `K η_j K` by `ϖ` yields an integral matrix.
* `HeckeRing.GLn.cartanExponents_minusculeDiag`: the Cartan exponents of `η_j`.
* `HeckeRing.GLn.transposeMulEquiv_minusculeDiag`: transposition fixes `η_j`;
  `HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`: transposition preserves `K η_j K`.
* `HeckeRing.GLn.doubleCoset_minusculeDiag_eq`: `K η_j K` does not depend on the choice of the
  uniformizer.
* `HeckeRing.GLn.degree_minusculeCoset`: for `j ≤ n`, `K η_j K` is the union of `[n, j]_q` left
  cosets, and `HeckeRing.GLn.degree_minusculeCoset_eq_natCard` identifies the number of left
  cosets with the number of `(n - j)`-dimensional subspaces of `kⁿ` (for `j ≤ n`, the subspaces
  of codimension `j`).

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2, Proposition 3.16.
* A. Krieg, *Hecke algebras*, Memoirs of the AMS 435 (1990), Chapter II.
* M. Emerton and T. Gee, *A geometric perspective on the Breuil–Mézard conjecture*, J. Inst.
  Math. Jussieu 13 (2014), §5.3, for the operators `T_w^{(j)}`.

The decomposition of `K η_j K` into left cosets indexed by subspaces of `kⁿ` is adapted from
grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic PBC),
`Lib/Weil/Unramified/HeckeGL.lean`, declarations `New.basicDoubleCoset_eq`,
`New.heckeGL_eq_sum` and `New.mul_inv_mem_localIntGL_iff`. There the cosets are indexed by the
kernel of the reduction of a representative; here the count is obtained as the index of a
stabilizer. `HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff` is adapted from
`New.transposeGL_mem_basicDoubleCoset` in the same file.
-/

public section

open Matrix Module IsLocalRing TauCeti
open Matrix.GeneralLinearGroup (smul_zeroPrefixSubspace_le_iff le_smul_zeroPrefixSubspace_iff
  mem_stabilizer_zeroPrefixSubspace_iff)
open scoped Pointwise

namespace HeckeRing.GLn

section Minuscule

variable {K : Type*} [Field K]

/-- The diagonal matrix `η_j = diag(π^{(j)}, 1^{(n - j)})`, with `π` in the first `j` entries
and `1` in the others. For a uniformizer `π` its double coset is that of the split-place Hecke
operator `T^{(j)}`. For `j ≥ n` it is the scalar matrix `π`. -/
def minusculeDiag (π : Kˣ) (n j : ℕ) : GL (Fin n) K :=
  GeneralLinearGroup.diagonal fun i ↦ if (i : ℕ) < j then π else 1

/-- The defining equation of `minusculeDiag`, for modules that import it: the definition is not
exposed. -/
theorem minusculeDiag_def (π : Kˣ) (n j : ℕ) :
    minusculeDiag π n j = GeneralLinearGroup.diagonal fun i : Fin n ↦ if (i : ℕ) <
        j then π else 1 :=
  (rfl)

/-- The entries of `diag(π^{(i)}, 1^{(n - i)})⁻¹ M diag(π'^{(j)}, 1^{(n - j)})`: the rows `a < i`
are divided by `π` and the columns `b < j` multiplied by `π'`. For `π' = π` and `i = j` this is
conjugation by `η_j`, which divides the entries `M_{ab}` with `a < j ≤ b` by `π` and multiplies
those with `b < j ≤ a` by `π`. -/
theorem coe_minusculeDiag_inv_mul_mul_apply (π π' : Kˣ) {n : ℕ} (i j : ℕ) (M : GL (Fin n) K)
    (a b : Fin n) :
    (((minusculeDiag π n i)⁻¹ * M * minusculeDiag π' n j : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) a b =
      ((if (a : ℕ) < i then π else 1 : Kˣ)⁻¹ : K) * (M : Matrix (Fin n) (Fin n) K) a b *
        ((if (b : ℕ) < j then π' else 1 : Kˣ) : K) := by
  rw [minusculeDiag, minusculeDiag, ← map_inv, Units.val_mul, Units.val_mul,
      GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, diagonal_mul, Pi.inv_apply,
        Units.val_inv_eq_inv_val]

/-- `diag(π^{(j)}, 1^{(n - j)})` is multiplicative in `π`. -/
theorem minusculeDiag_mul (π π' : Kˣ) (n j : ℕ) :
    minusculeDiag (π * π') n j = minusculeDiag π n j * minusculeDiag π' n j := by
  rw [minusculeDiag, minusculeDiag, minusculeDiag, ← map_mul]
  congr 1
  funext i
  by_cases h : (i : ℕ) < j <;> simp [h]

/-- A ring homomorphism `f` carries `diag(π^{(j)}, 1^{(n - j)})` to
`diag(f(π)^{(j)}, 1^{(n - j)})`. -/
theorem map_minusculeDiag {L : Type*} [Field L] (f : K →+* L) (π : Kˣ) (n j : ℕ) :
    GeneralLinearGroup.map f (minusculeDiag π n j) =
      minusculeDiag (Units.map (f : K →* L) π) n j := by
  rw [minusculeDiag, minusculeDiag, map_diagGL]
  congr 1
  funext i
  split_ifs <;> simp

/-- `diag(π^{(j)}, 1^{(n - j)})⁻¹ = diag(π⁻¹^{(j)}, 1^{(n - j)})`. -/
theorem minusculeDiag_inv (π : Kˣ) (n j : ℕ) :
    (minusculeDiag π n j)⁻¹ = minusculeDiag π⁻¹ n j := by
  rw [minusculeDiag, minusculeDiag, ← map_inv]
  congr 1
  funext i
  by_cases h : (i : ℕ) < j <;> simp [h]

/-- Inverse transpose acts on the minuscule diagonal matrix `η_j` by inversion. -/
@[simp]
theorem inverseTranspose_minusculeDiag (π : Kˣ) (n j : ℕ) :
    GeneralLinearGroup.inverseTranspose (minusculeDiag π n j) = (minusculeDiag π n j)⁻¹ := by
  rw [minusculeDiag_def, inverseTranspose_diagGL, ← map_inv, Pi.inv_def]

/-- For `j ≤ n` the determinant of `η_j = diag(π^{(j)}, 1^{(n - j)})` is `π ^ j`. -/
@[simp]
theorem det_minusculeDiag (π : Kˣ) {n j : ℕ} (hj : j ≤ n) :
    ((minusculeDiag π n j : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = (π : K) ^ j := by
  simp only [minusculeDiag_def, GeneralLinearGroup.coe_diagonal_apply, det_diagonal,
      apply_ite Units.val, Units.val_one]
  simp [Finset.prod_ite, Fin.card_filter_val_lt, hj]

/-- The scalar matrix `π` is `η_j` for every `j ≥ n`. -/
theorem minusculeDiag_of_le (π : Kˣ) {n j : ℕ} (hj : n ≤ j) :
    minusculeDiag π n j = GeneralLinearGroup.scalar (Fin n) π := by
  rw [minusculeDiag, ← diagGL_const]
  congr 1
  funext i
  simp only [show (i : ℕ) < j by omega, ite_true]

/-- `η_j` depends only on `min j n`. -/
@[simp]
theorem minusculeDiag_min (π : Kˣ) (n j : ℕ) :
    minusculeDiag π n (min j n) = minusculeDiag π n j := by
  simp only [minusculeDiag_def]
  congr 1
  funext i
  simp [i.isLt]

/-- `η_0` is the identity. -/
@[simp]
theorem minusculeDiag_zero (π : Kˣ) (n : ℕ) : minusculeDiag π n 0 = 1 := by
  rw [minusculeDiag, ← map_one (GeneralLinearGroup.diagonal (R := K) (n := Fin n))]
  simp

end Minuscule

section IntegralLift

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ}

/-- The integral matrix `diag(ϖ^{(j)}, 1^{(n - j)})` with image `η_j` in `GL_n(K)`. -/
def minusculeDiagLift (ϖ : R) (n j : ℕ) : Matrix (Fin n) (Fin n) R :=
  diagonal fun i ↦ if (i : ℕ) < j then ϖ else 1

/-- The defining equation of `minusculeDiagLift`. -/
theorem minusculeDiagLift_def (ϖ : R) (n j : ℕ) :
    minusculeDiagLift ϖ n j = diagonal (fun i : Fin n ↦ if (i : ℕ) < j then ϖ else 1) :=
  (rfl)

/-- The integral matrix `diag(1^{(j)}, ϖ^{(n - j)})` with image `π η_j⁻¹`. -/
def minusculeDiagLiftCompl (ϖ : R) (n j : ℕ) : Matrix (Fin n) (Fin n) R :=
  diagonal fun i ↦ if (i : ℕ) < j then 1 else ϖ

/-- The defining equation of `minusculeDiagLiftCompl`. -/
theorem minusculeDiagLiftCompl_def (ϖ : R) (n j : ℕ) :
    minusculeDiagLiftCompl ϖ n j = diagonal (fun i : Fin n ↦ if (i : ℕ) < j then 1 else ϖ) :=
  (rfl)

/-- The integral minuscule diagonal and its complementary diagonal multiply to `ϖ • 1`. -/
@[simp]
theorem minusculeDiagLift_mul_minusculeDiagLiftCompl (ϖ : R) (n j : ℕ) :
    minusculeDiagLift ϖ n j * minusculeDiagLiftCompl ϖ n j = ϖ • 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases ha : (a : ℕ) < j <;> simp [minusculeDiagLift_def, minusculeDiagLiftCompl_def, ha]
  · simp [minusculeDiagLift_def, minusculeDiagLiftCompl_def, hab]

/-- The determinant of the integral minuscule diagonal with `j ≤ n` is `ϖ ^ j`. -/
@[simp]
theorem det_minusculeDiagLift (ϖ : R) {n j : ℕ} (hj : j ≤ n) :
    (minusculeDiagLift ϖ n j).det = ϖ ^ j := by
  simp [minusculeDiagLift_def, Finset.prod_ite, Fin.card_filter_val_lt, hj]

/-- Mapping the integral minuscule diagonal to `K` gives `minusculeDiag π n j`. -/
theorem map_minusculeDiagLift (hπ : algebraMap R K ϖ = π) (n j : ℕ) :
    (minusculeDiagLift ϖ n j).map (algebraMap R K) =
      (minusculeDiag π n j : Matrix (Fin n) (Fin n) K) := by
  rw [minusculeDiagLift_def, minusculeDiag_def, GeneralLinearGroup.coe_diagonal_apply,
      diagonal_map (map_zero _)]
  congr 1
  funext i
  split_ifs <;> simp [hπ]

/-- `η_j` times the image of the complementary integral diagonal `diag(1^{(j)}, ϖ^{(n - j)})` is
`π`. -/
theorem minusculeDiag_mul_map_minusculeDiagLiftCompl (hπ : algebraMap R K ϖ = π) (n j : ℕ) :
    (minusculeDiag π n j : Matrix (Fin n) (Fin n) K) *
        (minusculeDiagLiftCompl ϖ n j).map (algebraMap R K) = (π : K) • 1 := by
  rw [← map_minusculeDiagLift hπ, ← Matrix.map_mul, minusculeDiagLift_mul_minusculeDiagLiftCompl,
    Matrix.map_smul _ _ (fun a ↦ by rw [smul_eq_mul, map_mul, Algebra.smul_def]),
    Matrix.map_one _ (map_zero _) (map_one _), ← hπ, algebraMap_smul]

/-- For any element `x` of the minuscule double coset `GL_n(R) η_j GL_n(R)`, scaling `x⁻¹` by `ϖ`
produces a matrix with entries in `R`. -/
theorem exists_map_eq_smul_inv_of_mem_doubleCoset_minusculeDiag (hπ : algebraMap R K ϖ = π)
    {n j : ℕ} {x : GL (Fin n) K}
    (hxD : x ∈ DoubleCoset.doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n))
      (integralGL R K (Fin n))) :
    ∃ B : Matrix (Fin n) (Fin n) R, B.map (algebraMap R K) = ϖ • x⁻¹.val := by
  obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hxD
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  refine ⟨V⁻¹.val * minusculeDiagLiftCompl ϖ n j * U⁻¹.val, ?_⟩
  have hD' : (minusculeDiag π n j).val *
      (minusculeDiagLiftCompl ϖ n j).map (algebraMap R K) =
      ϖ • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [minusculeDiag_mul_map_minusculeDiagLiftCompl hπ, ← hπ, algebraMap_smul]
  have hD : (minusculeDiagLiftCompl ϖ n j).map (algebraMap R K) =
      ϖ • (minusculeDiag π n j)⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg ((minusculeDiag π n j)⁻¹.val * ·) hD'
  simp only [Matrix.map_mul, hD, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, ← map_inv, GeneralLinearGroup.val_map_apply]

end IntegralLift

section Transpose

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] {n : ℕ}

/-- **Transposition fixes `η_j`**, a diagonal matrix. -/
@[simp]
theorem transposeMulEquiv_minusculeDiag (π : Kˣ) (n j : ℕ) :
    (GeneralLinearGroup.transposeMulEquiv (Fin n) (minusculeDiag π n j)).unop =
      minusculeDiag π n j :=
  Units.ext (by simp [minusculeDiag_def])

/-- **Transposition preserves `K₀ η_j K₀`.** -/
theorem transpose_mem_doubleCoset_minusculeDiag_iff (π : Kˣ) (j : ℕ) (g : GL (Fin n) K) :
    (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop ∈
        DoubleCoset.doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n))
          (integralGL R K (Fin n)) ↔
      g ∈ DoubleCoset.doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n))
        (integralGL R K (Fin n)) := by
  -- `gᵀ = θ(g⁻¹)` for the inverse transpose `θ`, which sends `η_j⁻¹` to `η_j`
  have hη : minusculeDiag π n j = GeneralLinearGroup.inverseTranspose (minusculeDiag π n j)⁻¹ := by
    rw [map_inv, inverseTranspose_minusculeDiag, inv_inv]
  conv_lhs => rw [hη]
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    inverseTranspose_mem_doubleCoset_integralGL_iff, DoubleCoset.inv_mem_doubleCoset_inv_iff]

end Transpose

section Cosets

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **The Cartan exponents of `η_j`** are `0`, `n - j` times, and then `1`, `j` times. -/
theorem cartanExponents_minusculeDiag [IsFractionRing R K] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) :
    GeneralLinearGroup.cartanExponents (minusculeDiag π n j) R =
      fun i : Fin n ↦ if n - j ≤ (i : ℕ) then 1 else 0 := by
  have h : minusculeDiag π n j = GeneralLinearGroup.diagonal
      ((fun i : Fin n ↦ π ^ (if n - j ≤ (i : ℕ) then (1 : ℤ) else 0)) ∘ Fin.revPerm) := by
    rw [minusculeDiag_def]
    congr 1
    ext i
    have : n - j ≤ ((Fin.revPerm i : Fin n) : ℕ) ↔ (i : ℕ) < j := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [Function.comp_apply, this]
    split_ifs <;> simp
  rw [h, GeneralLinearGroup.cartanExponents_diagGL_comp_perm,
    GeneralLinearGroup.cartanExponents_diagGL_zpow hϖ hπ]
  intro i k hik
  have : (i : ℕ) ≤ k := hik
  dsimp only
  split_ifs <;> omega

/-- **The integral points of `η_j GL_n(R) η_j⁻¹`.** An element `γ` of `GL_n(R)` lies in
`η_j GL_n(R) η_j⁻¹` exactly when its entries `γ_{ab}` with `a < j ≤ b` lie in the maximal
ideal. -/
theorem map_mem_conjAct_minusculeDiag_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (j : ℕ) (γ : GL (Fin n) R) :
    GeneralLinearGroup.map (algebraMap R K) γ ∈
        ConjAct.toConjAct (minusculeDiag π n j) • integralGL R K (Fin n) ↔
      ∀ a b : Fin n, (a : ℕ) < j → j ≤ (b : ℕ) →
        (γ : Matrix (Fin n) (Fin n) R) a b ∈ maximalIdeal R := by
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, inv_inv]
  constructor
  · rintro ⟨γ', hγ'⟩ a b ha hb
    have h := congrArg (fun x : GL (Fin n) K ↦ (x : Matrix (Fin n) (Fin n) K) a b) hγ'
    simp only [coe_minusculeDiag_inv_mul_mul_apply, ha, show ¬ (b : ℕ) < j by omega, ite_true,
      ite_false, GeneralLinearGroup.val_map_apply, map_apply, Units.val_one, mul_one] at h
    rw [eq_inv_mul_iff_mul_eq₀ hπ0, ← hπ, ← map_mul] at h
    rw [← IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ h,
      hϖ.maximalIdeal_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
  · intro h
    rw [minusculeDiag]
    exact diagGL_inv_mul_map_mul_mem_integralGL hϖ hπ (fun a : Fin n ↦ (a : ℕ) < j)
      fun a b ha hb ↦ h a b ha (not_lt.mp hb)

/-- `GL_n(R) ∩ η_j GL_n(R) η_j⁻¹` is the preimage of the stabilizer of `S_j` under reduction
`GL_n(R) → GL_n(k)`: an entry reduces to zero exactly when it lies in the maximal ideal. -/
theorem map_mem_conjAct_minusculeDiag_iff_mem_stabilizer (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) (γ : GL (Fin n) R) :
    GeneralLinearGroup.map (algebraMap R K) γ ∈
        ConjAct.toConjAct (minusculeDiag π n j) • integralGL R K (Fin n) ↔
      GeneralLinearGroup.map (residue R) γ ∈
        MulAction.stabilizer (GL (Fin n) (ResidueField R))
          (zeroPrefixSubspace (ResidueField R) n j) := by
  rw [map_mem_conjAct_minusculeDiag_iff hϖ hπ, mem_stabilizer_zeroPrefixSubspace_iff]
  simp [residue_eq_zero_iff]

/-- **The number of left cosets in `K η_j K`** is the index in `GL_n(k)` of the stabilizer of
`S_j`: `[K : K ∩ η_j K η_j⁻¹] = [GL_n(k) : Stab(S_j)]`, with `K = GL_n(R)`. -/
theorem relIndex_conjAct_minusculeDiag (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (j : ℕ) :
    (ConjAct.toConjAct (minusculeDiag π n j) • integralGL R K (Fin n)).relIndex
        (integralGL R K (Fin n)) =
      (MulAction.stabilizer (GL (Fin n) (ResidueField R))
        (zeroPrefixSubspace (ResidueField R) n j)).index := by
  set φ := GeneralLinearGroup.map (n := Fin n) (algebraMap R K)
  set ρ := GeneralLinearGroup.map (n := Fin n) (residue R)
  set H := ConjAct.toConjAct (minusculeDiag π n j) • integralGL R K (Fin n)
  have hφ : Function.Injective φ :=
    GeneralLinearGroup.map_injective
      (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ)
  have hρ : Function.Surjective ρ :=
    GeneralLinearGroup.map_surjective _ residue_surjective
  -- `H ∩ GL_n(R)` is the image of the preimage of the stabilizer
  have hcomap : H.comap φ =
      (MulAction.stabilizer _ (zeroPrefixSubspace (ResidueField R) n j)).comap ρ := by
    ext γ
    exact map_mem_conjAct_minusculeDiag_iff_mem_stabilizer hϖ hπ j γ
  have hmap : H ⊓ φ.range = (H.comap φ).map φ := by rw [Subgroup.map_comap_eq, inf_comm]
  rw [← Subgroup.inf_relIndex_right, integralGL, hmap, MonoidHom.range_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _ hφ,
    Subgroup.relIndex_top_right, hcomap, Subgroup.index_comap_of_surjective _ hρ]

/-- Over a finite residue field `K ∩ η_j K η_j⁻¹` has finite index in `K = GL_n(R)`, so the double
coset `K η_j K` has finitely many left cosets of `K`. Here `π` can be the image of any element of
`R`, not only of a uniformizer. -/
theorem isFiniteRelIndex_conjAct_minusculeDiag [Finite (ResidueField R)]
    (hπ : algebraMap R K ϖ = π) (j : ℕ) :
    (ConjAct.toConjAct (minusculeDiag π n j) • integralGL R K (Fin n)).IsFiniteRelIndex
      (integralGL R K (Fin n)) := by
  set K₀ := integralGL R K (Fin n)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ : ϖ ≠ 0 := by
    rintro rfl
    exact π.ne_zero (by rw [← hπ, map_zero])
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hϖ hϖ₀
  -- the statement is multiplicative in `π`
  have hmul (a b : Kˣ)
      (ha : (ConjAct.toConjAct (minusculeDiag a n j) • K₀).IsFiniteRelIndex K₀)
      (hb : (ConjAct.toConjAct (minusculeDiag b n j) • K₀).IsFiniteRelIndex K₀) :
      (ConjAct.toConjAct (minusculeDiag (a * b) n j) • K₀).IsFiniteRelIndex K₀ := by
    rw [minusculeDiag_mul, map_mul, mul_smul]
    refine Subgroup.IsFiniteRelIndex.trans ?_ ha
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at hb ⊢
    rwa [Subgroup.relIndex_pointwise_smul]
  -- it holds for the units of `R`, as then `η_j ∈ K`
  have hu : (ConjAct.toConjAct (minusculeDiag (Units.map (algebraMap R K : R →* K) u) n j) •
      K₀).IsFiniteRelIndex K₀ := by
    rw [Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer ?_)]
    · infer_instance
    · refine MonoidHom.mem_range.mpr
        ⟨GeneralLinearGroup.diagonal fun i ↦ if (i : ℕ) < j then u else 1, ?_⟩
      rw [minusculeDiag, map_diagGL]
      congr 1
      funext i
      split_ifs <;> simp
  rcases eq_or_ne k 0 with rfl | hk
  · convert hu
    exact Units.ext (by simp [← hπ])
  -- it holds for the uniformizer, by the formula for the index
  have hu₀ : IsUnit (algebraMap R K ϖ₀) :=
    (isUnit_pow_iff hk).mp (isUnit_of_mul_isUnit_right (x := algebraMap R K u)
      (by simpa only [← map_pow, ← map_mul, hπ] using π.isUnit))
  have h₀ : (ConjAct.toConjAct (minusculeDiag hu₀.unit n j) • K₀).IsFiniteRelIndex K₀ := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_conjAct_minusculeDiag hϖ₀ rfl]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hpow (m : ℕ) :
      (ConjAct.toConjAct (minusculeDiag (hu₀.unit ^ (m + 1)) n j) • K₀).IsFiniteRelIndex K₀ := by
    induction m with
    | zero => simpa using h₀
    | succ m ih => exact pow_succ hu₀.unit (m + 1) ▸ hmul _ _ ih h₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  convert hmul _ _ hu (hpow m)
  exact Units.ext (by simp [← hπ])

/-- **`K η_j K` does not depend on the uniformizer.** For uniformizers `ϖ, ϖ'` of `R` with images
`π, π'` in `K`, the double cosets of `η_j = diag(π^{(j)}, 1^{(n - j)})` and of
`diag(π'^{(j)}, 1^{(n - j)})` under `GL_n(R)` agree. -/
theorem doubleCoset_minusculeDiag_eq {ϖ' : R} {π' : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hϖ' : Irreducible ϖ') (hπ' : algebraMap R K ϖ' = π') (j : ℕ) :
    DoubleCoset.doubleCoset (minusculeDiag π' n j) (integralGL R K (Fin n))
        (integralGL R K (Fin n)) =
      DoubleCoset.doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n))
        (integralGL R K (Fin n)) := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
  -- the integral diagonal `diag(u^{(j)}, 1^{(n - j)})` carries `η_j` to the diagonal of `π'`
  set t : Fin n → Rˣ := fun i ↦ if (i : ℕ) < j then u else 1
  have hmul : minusculeDiag π' n j =
      minusculeDiag π n j * GeneralLinearGroup.map (algebraMap R K)
          (GeneralLinearGroup.diagonal t) := by
    rw [minusculeDiag_def, minusculeDiag_def, TauCeti.map_diagGL, ← map_mul]
    congr 1
    funext i
    apply Units.ext
    by_cases hi : (i : ℕ) < j <;>
      simp [t, hi, ← hπ, ← hπ', ← hu]
  refine DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.2
    ⟨1, one_mem _, _, ⟨GeneralLinearGroup.diagonal t, rfl⟩, ?_⟩)
  rw [one_mul, hmul]

variable (R) in
/-- The double coset `GL_n(R) η_j GL_n(R)` of `η_j = diag(π^{(j)}, 1^{(n - j)})`, as a double
coset of the local Hecke pair `(GL_n(K), GL_n(R))`. For a uniformizer `π` it indexes the
split-place Hecke operator `T^{(j)}`. -/
def minusculeCoset (π : Kˣ) (n j : ℕ) :
    HeckeCoset (⊤ : Submonoid (GL (Fin n) K)) (integralGL R K (Fin n)) (integralGL R K (Fin n)) :=
  HeckeCoset.mk _ _ ⟨minusculeDiag π n j, Submonoid.mem_top _⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The defining equation of `minusculeCoset`, for modules that import it: the definition is not
exposed. -/
theorem minusculeCoset_def (π : Kˣ) (n j : ℕ) :
    minusculeCoset R π n j = HeckeCoset.mk _ _ ⟨minusculeDiag π n j, Submonoid.mem_top _⟩ :=
  (rfl)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- `T^{(0)}` is the identity double coset `GL_n(R)`. -/
@[simp]
theorem minusculeCoset_zero (π : Kˣ) (n : ℕ) : minusculeCoset R π n 0 = 1 := by
  rw [minusculeCoset_def, HeckeCoset.one_def]
  exact HeckeCoset.mk_congr_val (minusculeDiag_zero π n)

/-- **The coset decomposition of `K η_j K`.** For `j ≤ n` the double coset
`GL_n(R) η_j GL_n(R)` is the union of `[n, j]_q` left cosets `g GL_n(R)`, where `q` is the size
of the residue field. -/
theorem degree_minusculeCoset [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) :
    (minusculeCoset R π n j).degree = gaussianBinomial (Nat.card (ResidueField R)) n j := by
  have := Fintype.ofFinite (ResidueField R)
  rw [minusculeCoset, HeckeCoset.degree_mk, relIndex_conjAct_minusculeDiag hϖ hπ,
    GeneralLinearGroup.index_stabilizer_submodule_eq_gaussianBinomial,
    finrank_zeroPrefixSubspace, Fintype.card_fin, gaussianBinomial_symm _ hj,
    Nat.card_eq_fintype_card]

/-- **`K η_j K` is the union of as many left cosets as there are `(n - j)`-dimensional subspaces
of `kⁿ`**, where `k` is the residue field. For `j ≤ n` these are the subspaces of codimension `j`,
and the coset `g GL_n(R)` corresponds to the image of the lattice `g Rⁿ` in `kⁿ = Rⁿ / ϖ Rⁿ`;
for `j > n` there is a single coset. For a finite residue field `degree_minusculeCoset` gives
the number for `j ≤ n`. -/
theorem degree_minusculeCoset_eq_natCard (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (j : ℕ) :
    (minusculeCoset R π n j).degree =
      Nat.card {W : Submodule (ResidueField R) (Fin n → ResidueField R) //
        finrank (ResidueField R) W = n - j} := by
  rw [minusculeCoset, HeckeCoset.degree_mk, relIndex_conjAct_minusculeDiag hϖ hπ,
    GeneralLinearGroup.index_stabilizer_submodule_eq_natCard, finrank_zeroPrefixSubspace]

end Cosets

end HeckeRing.GLn
