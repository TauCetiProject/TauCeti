/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Eigenspace.Decomposition
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Coprime.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Evaluation of functions on generalized eigenspaces of a matrix

Given a square matrix `A : Matrix n n K` over a field `K` and a function `φ : K → R` valued in a
commutative `K`-algebra `R`, `Matrix.scalarOn A φ` is the matrix over `R` acting on each
generalized `μ`-eigenspace of `A` as scalar multiplication by `φ μ` whenever the generalized
eigenspaces of `A` span `n → K` (for instance, when `K` is algebraically closed).

This construction delegates the eigenspace projection decomposition to `Module.End.scalarOn`
on `A.mulVecLin`, lifts each projection matrix into `Matrix n n R`, and weights it by `φ μ`.
It behaves as an algebra homomorphism from `K → R` to `Matrix n n R` (`Matrix.scalarOn_one`,
`Matrix.scalarOn_mul`), yields invertible matrices (`Matrix.scalarOnGL`) when `φ` takes unit
values on the eigenvalues of `A`, and commutes with conjugation, block-diagonal direct sums,
transposition, inversion, and Kronecker products on eigenvectors.

## Main definitions

* `Matrix.scalarOn`: the matrix over `R` acting on each generalized `μ`-eigenspace of `A` by
  `φ μ`.
* `Matrix.scalarOnGL`: the general linear group element attached to `Matrix.scalarOn` when `φ`
  is unit-valued on the eigenvalues of `A`.

## Main results

* `Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace`, `Matrix.eq_scalarOn_iff`: characteristic
  action on generalized eigenspaces and uniqueness.
* `Matrix.scalarOn_one`, `Matrix.scalarOn_mul`, `Matrix.scalarOn_algebraMap_of_isSemisimple`,
  `Matrix.map_scalarOn`: algebraic and functorial laws.
* `Matrix.mul_scalarOn_of_mul_eq`, `Matrix.scalarOn_conj`, `Matrix.commute_map_scalarOn`:
  intertwining, conjugation, and commutation.
* `Matrix.scalarOn_fromBlocks`, `Matrix.scalarOn_transpose`, `Matrix.scalarOn_inv`:
  compatibility with block-diagonal matrices, transposition, and inversion.
* `Matrix.kronecker_scalarOn_mulVec`, `Matrix.scalarOn_kronecker_mulVec`:
  action of Kronecker products on tensor products of (generalized) eigenvectors.
* `Matrix.scalarOn_semisimplePart`: `Matrix.scalarOn` only sees the semisimple factor of an
  invertible matrix.
-/

public section

open Module Module.End Polynomial

open scoped Kronecker

namespace Matrix

variable {K R S : Type*} [Field K] [CommSemiring R] [Algebra K R] [CommSemiring S] [Algebra K S]
  {m n : Type*} [Fintype m] [Fintype n]

section Definition

open scoped Classical in
/-- Given `A : Matrix n n K` and `φ : K → R` with `R` a commutative `K`-algebra, the matrix
over `R` acting on each generalized `μ`-eigenspace of `A` as scalar multiplication by `φ μ`,
when the generalized eigenspaces of `A` span `n → K`. -/
noncomputable def scalarOn (A : Matrix n n K) (φ : K → R) : Matrix n n R :=
  ∑ α ∈ (minpoly K A).roots.toFinset,
    φ α • (LinearMap.toMatrix' (Module.End.scalarOn A.mulVecLin (Pi.single α 1))).map
      (algebraMap K R)

open scoped Classical in
/-- The defining formula for `Matrix.scalarOn`. -/
theorem scalarOn_def (A : Matrix n n K) (φ : K → R) :
    A.scalarOn φ =
      ∑ α ∈ (minpoly K A).roots.toFinset,
        φ α • (LinearMap.toMatrix' (Module.End.scalarOn A.mulVecLin (Pi.single α 1))).map
          (algebraMap K R) :=
  (rfl)

open scoped Classical in
private lemma mem_roots_minpoly_of_hasEigenvalue {A : Matrix n n K} {μ : K}
    (hμ : HasEigenvalue A.mulVecLin μ) :
    μ ∈ (minpoly K A).roots.toFinset := by
  rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero (Matrix.isIntegral A)), ← minpoly_mulVecLin]
  exact hasEigenvalue_iff_isRoot.mp hμ

private lemma hasEigenvalue_of_mem_maxGenEigenspace_ne_zero {A : Matrix n n K} {μ : K}
    {v : n → K} (hv : v ∈ maxGenEigenspace A.mulVecLin μ) (hv₀ : v ≠ 0) :
    HasEigenvalue A.mulVecLin μ := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace A.mulVecLin μ v).mp hv
  have hk' : v ∈ genEigenspace A.mulVecLin μ k := mem_genEigenspace.mpr ⟨k, le_rfl, hk⟩
  have hne : genEigenspace A.mulVecLin μ k ≠ ⊥ := fun hbot ↦
    hv₀ ((Submodule.mem_bot K).mp (hbot ▸ hk'))
  exact hasEigenvalue_of_hasGenEigenvalue (hasGenEigenvalue_iff.mpr hne)

omit [Fintype m] in
private lemma mulVec_map_algebraMap_comp (M : Matrix m n K) (v : n → K) :
    M.map (algebraMap K R) *ᵥ (algebraMap K R ∘ v) = algebraMap K R ∘ (M *ᵥ v) := by
  ext i
  exact (RingHom.map_mulVec (algebraMap K R) M v i).symm

/-- On a generalized `μ`-eigenvector of `A`, `A.scalarOn φ` acts as scalar multiplication by
`φ μ`. -/
theorem scalarOn_mulVec_of_mem_maxGenEigenspace {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (φ : K → R) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
    A.scalarOn φ *ᵥ (algebraMap K R ∘ v) = φ μ • (algebraMap K R ∘ v) := by
  classical
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hμ := mem_roots_minpoly_of_hasEigenvalue
    (hasEigenvalue_of_mem_maxGenEigenspace_ne_zero hv hv₀)
  have hterm (α : K) :
      ((LinearMap.toMatrix' (Module.End.scalarOn A.mulVecLin (Pi.single α 1))).map
          (algebraMap K R)) *ᵥ (algebraMap K R ∘ v) =
        if α = μ then algebraMap K R ∘ v else 0 := by
    rw [mulVec_map_algebraMap_comp, LinearMap.toMatrix'_mulVec,
      Module.End.scalarOn_apply hA _ hv, Pi.single_apply, eq_comm (a := μ)]
    split_ifs <;> simp [Function.comp_def]
    rfl
  rw [scalarOn_def, sum_mulVec]
  simp only [smul_mulVec, hterm, smul_ite, smul_zero, Finset.sum_ite_eq', hμ, ↓reduceIte]

/-- On an eigenvector `v` of `A` with eigenvalue `μ`, `A.scalarOn φ` acts as scalar
multiplication by `φ μ`. -/
theorem scalarOn_mulVec_of_mulVec_eq_smul {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (φ : K → R) {μ : K} {v : n → K}
    (hv : A *ᵥ v = μ • v) :
    A.scalarOn φ *ᵥ (algebraMap K R ∘ v) = φ μ • (algebraMap K R ∘ v) :=
  scalarOn_mulVec_of_mem_maxGenEigenspace hA φ
    (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr hv))

omit [Fintype m] in
private lemma eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top
    {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {M N : Matrix m n R}
    (h : ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
      M *ᵥ (algebraMap K R ∘ v) = N *ᵥ (algebraMap K R ∘ v)) : M = N := by
  classical
  let W : Submodule K (n → K) :=
    { carrier := {w | M *ᵥ (algebraMap K R ∘ w) = N *ᵥ (algebraMap K R ∘ w)}
      add_mem' {u v} hu hv := by
        have hcomp : algebraMap K R ∘ (u + v) = (algebraMap K R ∘ u) + (algebraMap K R ∘ v) := by
          ext i; simp
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [hcomp, mulVec_add, mulVec_add, hu, hv]
      zero_mem' := by
        have hcomp : algebraMap K R ∘ (0 : n → K) = 0 := by ext i; simp
        simp only [Set.mem_ofPred_eq, hcomp, mulVec_zero]
      smul_mem' c v hv := by
        have hcomp : algebraMap K R ∘ (c • v) = (algebraMap K R c) • (algebraMap K R ∘ v) := by
          ext i; simp [Algebra.smul_def]
        simp only [Set.mem_ofPred_eq] at hv ⊢
        rw [hcomp, mulVec_smul, mulVec_smul, hv] }
  have htop : W = ⊤ := eq_top_iff.mpr (hA ▸ iSup_le fun μ v hv ↦ h μ v hv)
  ext i j
  have hj : Pi.single j (1 : K) ∈ W := htop ▸ Submodule.mem_top
  have hsingle : algebraMap K R ∘ Pi.single j (1 : K) = Pi.single j (1 : R) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  have hcol := congrFun hj i
  simp only [hsingle, mulVec_single_one, col_apply] at hcol
  exact hcol

/-- A matrix over `R` equals `A.scalarOn φ` if and only if it acts by `φ μ` on every generalized
`μ`-eigenvector of `A`. -/
theorem eq_scalarOn_iff {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (φ : K → R) (M : Matrix n n R) :
    M = A.scalarOn φ ↔
      ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
        M *ᵥ (algebraMap K R ∘ v) = φ μ • (algebraMap K R ∘ v) :=
  ⟨fun hM _ _ hv ↦ hM ▸ scalarOn_mulVec_of_mem_maxGenEigenspace hA φ hv, fun hM ↦
    eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦
      (hM μ v hv).trans (scalarOn_mulVec_of_mem_maxGenEigenspace hA φ hv).symm⟩

end Definition

section Algebra

/-- `A.scalarOn φ` depends only on the values of `φ` at the eigenvalues of `A`. -/
theorem scalarOn_congr {A : Matrix n n K} {φ ψ : K → R}
    (h : ∀ μ, HasEigenvalue A.mulVecLin μ → φ μ = ψ μ) :
    A.scalarOn φ = A.scalarOn ψ := by
  classical
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero (Matrix.isIntegral A)),
    ← minpoly_mulVecLin] at hα
  rw [h α (hasEigenvalue_iff_isRoot.mpr hα)]

@[simp]
theorem scalarOn_zero (A : Matrix n n K) : A.scalarOn (0 : K → R) = 0 := by
  classical
  simp [scalarOn]

theorem scalarOn_add (A : Matrix n n K) (φ ψ : K → R) :
    A.scalarOn (φ + ψ) = A.scalarOn φ + A.scalarOn ψ := by
  classical
  simp [scalarOn, add_smul, Finset.sum_add_distrib]

theorem scalarOn_smul (A : Matrix n n K) (r : R) (φ : K → R) :
    A.scalarOn (r • φ) = r • A.scalarOn φ := by
  classical
  simp [scalarOn, Finset.smul_sum, smul_smul]

/-- When the generalized eigenspaces of `A` span, `A.scalarOn` sends the constant function `1`
to the identity matrix. -/
@[simp]
theorem scalarOn_one [DecidableEq n] {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) :
    A.scalarOn (1 : K → R) = 1 := by
  symm
  rw [eq_scalarOn_iff hA]
  intro _ v _
  simp

/-- When the generalized eigenspaces of `A` span, `A.scalarOn` sends the constant function `r`
to the scalar matrix `r • 1`. -/
theorem scalarOn_const [DecidableEq n] {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (r : R) :
    A.scalarOn (fun _ ↦ r) = r • 1 := by
  rw [show (fun _ : K ↦ r) = r • (1 : K → R) from funext fun _ ↦ by simp,
    scalarOn_smul, scalarOn_one hA]

/-- When the generalized eigenspaces of `A` span, `A.scalarOn` is multiplicative in the
function. -/
theorem scalarOn_mul {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (φ ψ : K → R) :
    A.scalarOn (φ * ψ) = A.scalarOn φ * A.scalarOn ψ := by
  symm
  rw [eq_scalarOn_iff hA]
  intro μ v hv
  rw [← mulVec_mulVec, scalarOn_mulVec_of_mem_maxGenEigenspace hA ψ hv, mulVec_smul,
    scalarOn_mulVec_of_mem_maxGenEigenspace hA φ hv, Pi.mul_apply, smul_smul, mul_comm]

open scoped Classical in
/-- For a semisimple matrix `A` whose eigenspaces span, `A.scalarOn (algebraMap K R)` recovers
`A` over `R`. -/
theorem scalarOn_algebraMap_of_isSemisimple {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (hAs : IsSemisimple A.mulVecLin) :
    A.scalarOn (algebraMap K R) = A.map (algebraMap K R) := by
  rw [scalarOn_def]
  have hsum := hAs.sum_smul_scalarOn_single hA
  rw [minpoly_mulVecLin] at hsum
  have hmap : A =
      ∑ α ∈ (minpoly K A).roots.toFinset,
        α • LinearMap.toMatrix' (Module.End.scalarOn A.mulVecLin (Pi.single α 1)) := by
    have h := congrArg LinearMap.toMatrix' hsum
    simpa only [map_sum, map_smul, Matrix.toMatrix'_mulVecLin] using h.symm
  conv_rhs => rw [hmap, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), Algebra.smul_def]

/-- Entrywise application of a `K`-algebra homomorphism commutes with `Matrix.scalarOn`. -/
@[simp]
theorem map_scalarOn (f : R →ₐ[K] S) (A : Matrix n n K) (φ : K → R) :
    (A.scalarOn φ).map f = A.scalarOn (f ∘ φ) := by
  classical
  simp only [scalarOn_def]
  rw [← AlgHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [AlgHom.mapMatrix_apply, Matrix.map_smul' f _ _ (map_mul f), Matrix.map_map]
  ext i j
  simp [AlgHom.commutes]

end Algebra

section Units

variable [DecidableEq n]

/-- The invertible matrix over `R` acting on each generalized `μ`-eigenspace of `A` by `φ μ`,
when `φ` takes unit values at every eigenvalue of `A`. -/
noncomputable def scalarOnGL (A : Matrix n n K)
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (φ : K → R)
    (hφ : ∀ μ, HasEigenvalue A.mulVecLin μ → IsUnit (φ μ)) : GL n R where
  val := A.scalarOn φ
  inv := A.scalarOn (fun μ ↦ Ring.inverse (φ μ))
  val_inv := by
    rw [← scalarOn_mul hA, ← scalarOn_one hA]
    exact scalarOn_congr fun μ hμ ↦ Ring.mul_inverse_cancel _ (hφ μ hμ)
  inv_val := by
    rw [← scalarOn_mul hA, ← scalarOn_one hA]
    exact scalarOn_congr fun μ hμ ↦ Ring.inverse_mul_cancel _ (hφ μ hμ)

@[simp]
theorem coe_scalarOnGL (A : Matrix n n K) (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (φ : K → R) (hφ : ∀ μ, HasEigenvalue A.mulVecLin μ → IsUnit (φ μ)) :
    (scalarOnGL A hA φ hφ : Matrix n n R) = A.scalarOn φ :=
  (rfl)

@[simp]
theorem coe_inv_scalarOnGL (A : Matrix n n K) (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (φ : K → R) (hφ : ∀ μ, HasEigenvalue A.mulVecLin μ → IsUnit (φ μ)) :
    (((scalarOnGL A hA φ hφ)⁻¹ : GL n R) : Matrix n n R) =
      A.scalarOn (fun μ ↦ Ring.inverse (φ μ)) :=
  (rfl)

/-- `A.scalarOn φ` is invertible when `φ` takes unit values on the eigenvalues of `A`. -/
theorem isUnit_scalarOn {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (φ : K → R) (hφ : ∀ μ, HasEigenvalue A.mulVecLin μ → IsUnit (φ μ)) :
    IsUnit (A.scalarOn φ) :=
  ⟨scalarOnGL A hA φ hφ, rfl⟩

end Units

section Structural

private lemma mulVec_mem_maxGenEigenspace_of_mul_eq {A : Matrix n n K} {B : Matrix m m K}
    {P : Matrix m n K} (hP : P * A = B * P) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
    P *ᵥ v ∈ maxGenEigenspace B.mulVecLin μ := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace A.mulVecLin μ v).mp hv
  refine (mem_maxGenEigenspace B.mulVecLin μ (P *ᵥ v)).mpr ⟨k, ?_⟩
  let fA : Module.End K (n → K) := A.mulVecLin - μ • 1
  let fB : Module.End K (m → K) := B.mulVecLin - μ • 1
  have hcomm : P.mulVecLin ∘ₗ fA = fB ∘ₗ P.mulVecLin := by
    ext x i
    have hmul : (P * A) *ᵥ x = (B * P) *ᵥ x := congrArg (· *ᵥ x) hP
    simp only [fA, fB, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, mulVecLin_apply, map_sub, map_smul, ← mulVec_mulVec] at hmul ⊢
    rw [hmul]
  have hpow : ∀ l : ℕ, P.mulVecLin ((fA ^ l) v) = (fB ^ l) (P.mulVecLin v) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      calc P.mulVecLin ((fA ^ (l + 1)) v) = P.mulVecLin (fA ((fA ^ l) v)) := by
            rw [pow_succ', mul_apply_eq_comp]
        _ = fB (P.mulVecLin ((fA ^ l) v)) := LinearMap.congr_fun hcomm _
        _ = fB ((fB ^ l) (P.mulVecLin v)) := by rw [ih]
        _ = (fB ^ (l + 1)) (P.mulVecLin v) := by rw [← mul_apply_eq_comp, ← pow_succ']
  simpa only [fA, fB, mulVecLin_apply, hk, map_zero] using (hpow k).symm

/-- Any intertwiner `P * A = B * P` over `K` also intertwines `A.scalarOn φ` and
`B.scalarOn φ`. -/
theorem mul_scalarOn_of_mul_eq {A : Matrix n n K} {B : Matrix m m K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤) {P : Matrix m n K} (hP : P * A = B * P)
    (φ : K → R) :
    P.map (algebraMap K R) * A.scalarOn φ = B.scalarOn φ * P.map (algebraMap K R) := by
  refine eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    scalarOn_mulVec_of_mem_maxGenEigenspace hA φ hv, mulVec_smul,
    mulVec_map_algebraMap_comp,
    scalarOn_mulVec_of_mem_maxGenEigenspace hB φ (mulVec_mem_maxGenEigenspace_of_mul_eq hP hv)]

/-- `Matrix.scalarOn` is equivariant under conjugation by `GL n K`. -/
theorem scalarOn_conj [DecidableEq n] {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (P : GL n K) (φ : K → R) :
    ((P : Matrix n n K) * A * ((P⁻¹ : GL n K) : Matrix n n K)).scalarOn φ =
      (P : Matrix n n K).map (algebraMap K R) * A.scalarOn φ *
        ((P⁻¹ : GL n K) : Matrix n n K).map (algebraMap K R) := by
  let B : Matrix n n K := (P : Matrix n n K) * A * ((P⁻¹ : GL n K) : Matrix n n K)
  have hPB : (P : Matrix n n K) * A = B * (P : Matrix n n K) := by
    simp [B, mul_assoc]
  have hsurj : Function.Surjective (P : Matrix n n K).mulVecLin :=
    (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv.surjective
  have hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤ := by
    have hmap : ∀ μ, (maxGenEigenspace A.mulVecLin μ).map (P : Matrix n n K).mulVecLin =
        maxGenEigenspace B.mulVecLin μ :=
      _root_.TauCeti.map_maxGenEigenspace_eq_of_intertwine hsurj
        (fun x ↦ by
          simp only [mulVecLin_apply, mulVec_mulVec]
          exact congrArg (· *ᵥ x) hPB) hA
    simp_rw [← hmap, ← Submodule.map_iSup, hA, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hsurj
  have hmul := mul_scalarOn_of_mul_eq hA hB hPB φ
  calc
    B.scalarOn φ = B.scalarOn φ * (1 : Matrix n n R) := by rw [Matrix.mul_one]
    _ = B.scalarOn φ *
          ((P : Matrix n n K).map (algebraMap K R) *
            ((P⁻¹ : GL n K) : Matrix n n K).map (algebraMap K R)) := by
        rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    _ = (P : Matrix n n K).map (algebraMap K R) * A.scalarOn φ *
          ((P⁻¹ : GL n K) : Matrix n n K).map (algebraMap K R) := by
        rw [← Matrix.mul_assoc, ← hmul]

/-- Any matrix commuting with `A` over `K` commutes with `A.scalarOn φ` over `R`. -/
theorem commute_map_scalarOn {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {P : Matrix n n K} (hP : Commute P A)
    (φ : K → R) : Commute (P.map (algebraMap K R)) (A.scalarOn φ) :=
  mul_scalarOn_of_mul_eq hA hA hP.eq φ

private lemma fromBlocks_zero_mulVec_inl (A : Matrix m m K) (B : Matrix n n K) (v : m → K) :
    fromBlocks A 0 0 B *ᵥ Sum.elim v 0 = Sum.elim (A *ᵥ v) 0 := by
  simp [fromBlocks_mulVec]

private lemma fromBlocks_zero_mulVec_inr (A : Matrix m m K) (B : Matrix n n K) (w : n → K) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → K) w = Sum.elim (0 : m → K) (B *ᵥ w) := by
  simp [fromBlocks_mulVec]

/-- If the generalized eigenspaces of `A` and `B` span, then those of `fromBlocks A 0 0 B` span. -/
theorem iSup_maxGenEigenspace_fromBlocks_eq_top
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ = ⊤ := by
  let inlM : (m → K) →ₗ[K] (m ⊕ n → K) :=
    { toFun v := Sum.elim v 0
      map_add' u v := by ext (i | j) <;> simp
      map_smul' c v := by ext (i | j) <;> simp }
  let inrM : (n → K) →ₗ[K] (m ⊕ n → K) :=
    { toFun w := Sum.elim (0 : m → K) w
      map_add' u v := by ext (i | j) <;> simp
      map_smul' c w := by ext (i | j) <;> simp }
  have h1 : ∀ μ, (maxGenEigenspace A.mulVecLin μ).map inlM ≤
      maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := fun μ ↦
    Module.End.map_genEigenspace_le inlM
      (LinearMap.ext fun x ↦ fromBlocks_zero_mulVec_inl A B x) μ ⊤
  have h2 : ∀ μ, (maxGenEigenspace B.mulVecLin μ).map inrM ≤
      maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := fun μ ↦
    Module.End.map_genEigenspace_le inrM
      (LinearMap.ext fun x ↦ fromBlocks_zero_mulVec_inr A B x) μ ⊤
  rw [eq_top_iff]
  intro x _
  have hx : x = Sum.elim (fun i ↦ x (Sum.inl i)) (0 : n → K) +
      Sum.elim (0 : m → K) (fun j ↦ x (Sum.inr j)) := by
    ext (i | j) <;> simp
  have hx1 : Sum.elim (fun i ↦ x (Sum.inl i)) (0 : n → K) ∈
      ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := by
    have hm : (fun i ↦ x (Sum.inl i)) ∈ ⨆ μ, maxGenEigenspace A.mulVecLin μ :=
      hA ▸ Submodule.mem_top
    have him := Submodule.mem_map_of_mem (f := inlM) hm
    rw [Submodule.map_iSup] at him
    exact (iSup_le fun μ ↦ (h1 μ).trans
      (le_iSup (fun ν ↦ maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin ν) μ)) him
  have hx2 : Sum.elim (0 : m → K) (fun j ↦ x (Sum.inr j)) ∈
      ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := by
    have hm : (fun j ↦ x (Sum.inr j)) ∈ ⨆ μ, maxGenEigenspace B.mulVecLin μ :=
      hB ▸ Submodule.mem_top
    have him := Submodule.mem_map_of_mem (f := inrM) hm
    rw [Submodule.map_iSup] at him
    exact (iSup_le fun μ ↦ (h2 μ).trans
      (le_iSup (fun ν ↦ maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin ν) μ)) him
  exact hx ▸ Submodule.add_mem _ hx1 hx2

/-- `Matrix.scalarOn` acts blockwise on block-diagonal matrices. -/
theorem scalarOn_fromBlocks
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤) (φ : K → R) :
    (fromBlocks A 0 0 B).scalarOn φ = fromBlocks (A.scalarOn φ) 0 0 (B.scalarOn φ) := by
  classical
  have hAB := iSup_maxGenEigenspace_fromBlocks_eq_top hA hB
  let inlM : Matrix (m ⊕ n) m K :=
    of fun x i ↦ match x with | Sum.inl j => if j = i then 1 else 0 | Sum.inr _ => 0
  let inrM : Matrix (m ⊕ n) n K :=
    of fun x j ↦ match x with | Sum.inl _ => 0 | Sum.inr k => if k = j then 1 else 0
  have hinl : inlM * A = fromBlocks A 0 0 B * inlM := by
    ext (i | j) k <;> simp [inlM, Matrix.mul_apply, Matrix.fromBlocks]
  have hinr : inrM * B = fromBlocks A 0 0 B * inrM := by
    ext (i | j) k <;> simp [inrM, Matrix.mul_apply, Matrix.fromBlocks]
  have hmul1 := mul_scalarOn_of_mul_eq hA hAB hinl φ
  have hmul2 := mul_scalarOn_of_mul_eq hB hAB hinr φ
  ext (i | j) (k | l)
  · simpa [inlM, Matrix.mul_apply, Matrix.fromBlocks] using
      (congrFun (congrFun hmul1 (Sum.inl i)) k).symm
  · simpa [inrM, Matrix.mul_apply, Matrix.fromBlocks] using
      (congrFun (congrFun hmul2 (Sum.inl i)) l).symm
  · simpa [inlM, Matrix.mul_apply, Matrix.fromBlocks] using
      (congrFun (congrFun hmul1 (Sum.inr j)) k).symm
  · simpa [inrM, Matrix.mul_apply, Matrix.fromBlocks] using
      (congrFun (congrFun hmul2 (Sum.inr j)) l).symm

private lemma dotProduct_pow_mulVec (A : Matrix n n K) (k : ℕ) (v w : n → K) :
    ((A.mulVecLin ^ k) v) ⬝ᵥ w = v ⬝ᵥ ((Aᵀ.mulVecLin ^ k) w) := by
  induction k generalizing v w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mulVecLin_apply, dotProduct_comm _ w, dotProduct_mulVec,
      ← mulVec_transpose, dotProduct_comm (Aᵀ *ᵥ w), ih, ← mulVecLin_apply Aᵀ, ← mul_apply_eq_comp,
      ← pow_succ]

private lemma dotProduct_aeval_eq {A : Matrix n n K} (p : K[X]) (v w : n → K) :
    (aeval A.mulVecLin p v) ⬝ᵥ w = v ⬝ᵥ (aeval Aᵀ.mulVecLin p w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, add_dotProduct, dotProduct_add, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, smul_dotProduct,
      dotProduct_smul, dotProduct_pow_mulVec]

private lemma dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose
    {A : Matrix n n K} {μ ν : K} (hμν : μ ≠ ν) {v w : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) (hw : w ∈ maxGenEigenspace Aᵀ.mulVecLin ν) :
    v ⬝ᵥ w = 0 := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace A.mulVecLin μ v).mp hv
  obtain ⟨l, hl⟩ := (mem_maxGenEigenspace Aᵀ.mulVecLin ν w).mp hw
  obtain ⟨a, b, hab⟩ := (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hμν).isUnit).pow
    (m := k) (n := l)
  have h1 : (1 : K[X]) = a * (X - C μ) ^ k + b * (X - C ν) ^ l := hab.symm
  have haeval (f : Module.End K (n → K)) (c : K) (m : ℕ) :
      aeval f ((X - C c) ^ m) = (f - c • 1) ^ m := by
    simp only [map_pow, map_sub, aeval_X, aeval_C]
    rfl
  have hv0 : aeval A.mulVecLin ((X - C μ) ^ k) v = 0 := by rw [haeval]; exact hk
  have hw0 : aeval Aᵀ.mulVecLin ((X - C ν) ^ l) w = 0 := by rw [haeval]; exact hl
  have hsum := congrArg (fun p : K[X] ↦ (aeval A.mulVecLin p v) ⬝ᵥ w) h1
  rw [map_one, one_apply_eq_self, map_add, LinearMap.add_apply, add_dotProduct] at hsum
  have ht1 : (aeval A.mulVecLin (a * (X - C μ) ^ k) v) ⬝ᵥ w = 0 := by
    rw [map_mul, mul_apply_eq_comp, hv0, map_zero, zero_dotProduct]
  have ht2 : (aeval A.mulVecLin (b * (X - C ν) ^ l) v) ⬝ᵥ w = 0 := by
    rw [dotProduct_aeval_eq, map_mul, mul_apply_eq_comp, hw0, map_zero, dotProduct_zero]
  rw [ht1, ht2, add_zero] at hsum
  exact hsum

/-- Transposition commutes with `Matrix.scalarOn` when the generalized eigenspaces of both `A`
and `Aᵀ` span. -/
theorem scalarOn_transpose {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hAT : ⨆ μ, maxGenEigenspace Aᵀ.mulVecLin μ = ⊤) (φ : K → R) :
    (A.scalarOn φ)ᵀ = Aᵀ.scalarOn φ := by
  classical
  rw [eq_scalarOn_iff hAT]
  intro ν w hw
  have hrow : of (fun _ : Unit ↦ (A.scalarOn φ)ᵀ *ᵥ (algebraMap K R ∘ w)) =
      of (fun _ : Unit ↦ φ ν • (algebraMap K R ∘ w)) := by
    refine eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ u hu ↦ ?_
    ext _
    have hdot (z : n → R) :
        (of (fun _ : Unit ↦ z) *ᵥ (algebraMap K R ∘ u)) () = z ⬝ᵥ (algebraMap K R ∘ u) := by
      simp [mulVec]
    rw [hdot, hdot, dotProduct_comm _ (algebraMap K R ∘ u), dotProduct_mulVec, vecMul_transpose,
      scalarOn_mulVec_of_mem_maxGenEigenspace hA φ hu,
      smul_dotProduct, dotProduct_comm, smul_dotProduct, dotProduct_comm (algebraMap K R ∘ w)]
    have hmap : (algebraMap K R ∘ w) ⬝ᵥ (algebraMap K R ∘ u) = algebraMap K R (w ⬝ᵥ u) := by
      simp [dotProduct, map_sum, map_mul]
    rcases eq_or_ne μ ν with rfl | hμν
    · rfl
    · rw [dotProduct_comm _ (algebraMap K R ∘ w), hmap, dotProduct_comm w u,
        dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose hμν hu hw,
        map_zero, smul_zero, smul_zero]
  exact congrFun hrow ()

private lemma mem_maxGenEigenspace_inv_of_mem [DecidableEq n] (A : GL n K) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace (A : Matrix n n K).mulVecLin μ) :
    v ∈ maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    have h := Module.End.maxGenEigenspace_zero_eq_bot_of_injective
      (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.injective
    have hlin : (↑(Matrix.GeneralLinearGroup.toLin A).toLinearEquiv : Module.End K (n → K)) =
        (A : Matrix n n K).mulVecLin := Matrix.GeneralLinearGroup.coe_toLin A
    rw [hlin] at h
    exact hv₀ ((Submodule.mem_bot K).mp (h ▸ hv))
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace (A : Matrix n n K).mulVecLin μ v).mp hv
  refine (mem_maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ⁻¹ v).mpr ⟨k, ?_⟩
  have hinv1 : ((A⁻¹ : GL n K) : Matrix n n K) * (A : Matrix n n K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv2 : (A : Matrix n n K) * ((A⁻¹ : GL n K) : Matrix n n K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let fA : Module.End K (n → K) := (A : Matrix n n K).mulVecLin
  let fAinv : Module.End K (n → K) := ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin
  have hmul1 : fAinv * fA = 1 := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, one_apply_eq_self, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      hinv1, one_mulVec]
  have hmul2 : fA * fAinv = 1 := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, one_apply_eq_self, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      hinv2, one_mulVec]
  have h1 : fAinv * (fA - μ • 1) = 1 - μ • fAinv := by
    rw [mul_sub, hmul1, mul_smul_comm, mul_one]
  have h2 : (fA - μ • 1) * fAinv = 1 - μ • fAinv := by
    rw [sub_mul, hmul2, smul_mul_assoc, one_mul]
  have hcomm : Commute ((-(μ⁻¹)) • fAinv) (fA - μ • 1) := by
    rw [commute_iff_eq, smul_mul_assoc, mul_smul_comm, h1, h2]
  have hfac : fAinv - μ⁻¹ • (1 : Module.End K (n → K)) = ((-(μ⁻¹)) • fAinv) * (fA - μ • 1) := by
    rw [smul_mul_assoc, h1, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ₀, neg_smul,
      neg_one_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
  rw [show ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin - μ⁻¹ • 1 = fAinv - μ⁻¹ • 1 from rfl,
    hfac, hcomm.mul_pow, mul_apply_eq_comp, hk, map_zero]

/-- If the generalized eigenspaces of `A : GL n K` span, then those of `A⁻¹` span as well. -/
theorem iSup_maxGenEigenspace_inv_eq_top [DecidableEq n] (A : GL n K)
    (hA : ⨆ μ, maxGenEigenspace (A : Matrix n n K).mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ = ⊤ := by
  rw [eq_top_iff, ← hA, iSup_le_iff]
  intro μ v hv
  exact le_iSup (fun ν ↦ maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin ν) μ⁻¹
    (mem_maxGenEigenspace_inv_of_mem A hv)

/-- `Matrix.scalarOn` on `A⁻¹` applies the inverted spectral function `μ ↦ φ μ⁻¹` to `A`. -/
theorem scalarOn_inv [DecidableEq n] (A : GL n K)
    (hA : ⨆ μ, maxGenEigenspace (A : Matrix n n K).mulVecLin μ = ⊤) (φ : K → R) :
    ((A⁻¹ : GL n K) : Matrix n n K).scalarOn φ = (A : Matrix n n K).scalarOn (fun μ ↦ φ μ⁻¹) := by
  have hAinv := iSup_maxGenEigenspace_inv_eq_top A hA
  rw [eq_scalarOn_iff hA]
  intro μ v hv
  exact scalarOn_mulVec_of_mem_maxGenEigenspace hAinv φ (mem_maxGenEigenspace_inv_of_mem A hv)

private lemma kronecker_mulVec_prod {M : Matrix m m R} {N : Matrix n n R}
    (v : m → R) (w : n → R) :
    (M ⊗ₖ N) *ᵥ (fun p : m × n ↦ v p.1 * w p.2) =
      fun p : m × n ↦ (M *ᵥ v) p.1 * (N *ᵥ w) p.2 := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The Kronecker product `A.scalarOn φ ⊗ₖ B.scalarOn ψ` acts on a tensor product of generalized
eigenvectors of `A` and `B` by `φ μ * ψ ν`. -/
theorem kronecker_scalarOn_mulVec
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ ν, maxGenEigenspace B.mulVecLin ν = ⊤) (φ ψ : K → R) {μ ν : K}
    {v : m → K} {w : n → K} (hv : v ∈ maxGenEigenspace A.mulVecLin μ)
    (hw : w ∈ maxGenEigenspace B.mulVecLin ν) :
    (A.scalarOn φ ⊗ₖ B.scalarOn ψ) *ᵥ (fun p : m × n ↦ algebraMap K R (v p.1 * w p.2)) =
      (φ μ * ψ ν) • fun p : m × n ↦ algebraMap K R (v p.1 * w p.2) := by
  have hprod : (fun p : m × n ↦ algebraMap K R (v p.1 * w p.2)) =
      fun p : m × n ↦ (algebraMap K R ∘ v) p.1 * (algebraMap K R ∘ w) p.2 := by
    ext p
    simp [map_mul]
  rw [hprod, kronecker_mulVec_prod, scalarOn_mulVec_of_mem_maxGenEigenspace hA φ hv,
    scalarOn_mulVec_of_mem_maxGenEigenspace hB ψ hw]
  ext ⟨i, j⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `(A ⊗ₖ B).scalarOn θ` acts on a tensor product of eigenvectors of `A` and `B` by `θ (μ * ν)`. -/
theorem scalarOn_kronecker_mulVec
    {A : Matrix m m K} {B : Matrix n n K}
    (hAB : ⨆ μ, maxGenEigenspace (A ⊗ₖ B).mulVecLin μ = ⊤) (θ : K → R) {μ ν : K}
    {v : m → K} {w : n → K} (hv : A *ᵥ v = μ • v) (hw : B *ᵥ w = ν • w) :
    (A ⊗ₖ B).scalarOn θ *ᵥ (fun p : m × n ↦ algebraMap K R (v p.1 * w p.2)) =
      θ (μ * ν) • fun p : m × n ↦ algebraMap K R (v p.1 * w p.2) := by
  refine scalarOn_mulVec_of_mulVec_eq_smul hAB θ ?_
  rw [kronecker_mulVec_prod, hv, hw]
  ext ⟨i, j⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Structural

section JordanChevalley

/-- Over an algebraically closed field, an invertible matrix and its semisimple factor have the
same generalized eigenspaces, so `Matrix.scalarOn` does not distinguish them. -/
theorem scalarOn_semisimplePart [DecidableEq n] [IsAlgClosed K] (C : GL n K) (φ : K → R) :
    (GeneralLinearGroup.semisimplePart C : Matrix n n K).scalarOn φ =
      (C : Matrix n n K).scalarOn φ := by
  refine (eq_scalarOn_iff (iSup_maxGenEigenspace_eq_top _) φ _).2 fun μ v hv ↦ ?_
  rw [← GeneralLinearGroup.maxGenEigenspace_semisimplePart] at hv
  exact scalarOn_mulVec_of_mem_maxGenEigenspace (iSup_maxGenEigenspace_eq_top _) φ hv

end JordanChevalley

end Matrix
