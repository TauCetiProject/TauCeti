/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Eigenvectors of matrices, the spectrum and conjugation

Mathlib identifies the spectrum of a square matrix with that of the endomorphism `Matrix.toLin'`
it defines (`Matrix.spectrum_mulVecLin`), and the spectrum of an endomorphism of a
finite-dimensional vector space with its eigenvalues
(`Module.End.hasEigenvalue_iff_mem_spectrum`). This file records
the composite in matrix language: a scalar lies in the spectrum of a matrix over a field exactly
when the matrix has a nonzero eigenvector for it, and over any nontrivial commutative ring a
diagonal entry whose column vanishes off the diagonal lies in the spectrum. Over a domain, the
roots of the characteristic polynomial are exactly the scalars with a nonzero eigenvector, and
exactly those with a nonzero left eigenvector. A left and a right eigenvector of a simple
eigenvalue, a root of multiplicity one of the characteristic polynomial, are never orthogonal for
the dot product. Since the characteristic polynomial commutes with
`algebraMap`, a scalar `r` lies in the spectrum of a matrix `A` over a field `K` exactly when
`algebraMap K L r` lies in the spectrum of `A.map (algebraMap K L)` over any field extension `L`.
The eigenspace at `μ` is trivial when
`A - μ • 1` is invertible. It also records that conjugate matrices have generalized eigenspaces of
the same dimension, and that an endomorphism and its matrix in a basis have eigenspaces of the same
dimension; the coordinates of the basis identify the eigenspace of the endomorphism at `μ` with
the kernel of its matrix minus `μ • 1`. Finally, an eigenvalue of the image of a matrix `M` over
`A` in an `A`-algebra that is a domain is a root of the characteristic polynomial of `M`, and so is
integral over `A`. For generalized eigenspaces, it records transport along intertwiners and to
the inverse of an invertible matrix, the orthogonality of generalized eigenvectors of `A` and `Aᵀ`
for distinct eigenvalues, and an extensionality principle when the generalized eigenspaces span.
The generalized eigenspaces of a block-diagonal matrix `fromBlocks A 0 0 B` span when those of `A`
and of `B` do, and those of the inverse of an invertible matrix span when those of the matrix do.

## Main results

* `Matrix.mem_spectrum_iff_exists_mulVec_eq_smul`: `μ ∈ spectrum K A` if and only if
  `A *ᵥ v = μ • v` for some nonzero vector `v`.
* `Matrix.exists_common_eigenvector`: a nonzero eigenspace invariant under a second matrix
  contains a common eigenvector over an algebraically closed field.
* `Matrix.diag_mem_spectrum_of_forall_ne_eq_zero`: a diagonal entry whose column vanishes off the
  diagonal lies in the spectrum.
* `Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul`,
  `Matrix.isRoot_charpoly_iff_exists_vecMul_eq_smul`: over a domain, `μ` is a root of the
  characteristic polynomial of `A` if and only if `A *ᵥ v = μ • v`, respectively
  `v ᵥ* A = μ • v`, for some nonzero vector `v`.
* `Matrix.dotProduct_ne_zero_of_rootMultiplicity_eq_one`: if `μ` is a simple eigenvalue of `A`,
  `A *ᵥ x = μ • x` and `w ᵥ* A = μ • w` with `x` and `w` nonzero, then `w ⬝ᵥ x ≠ 0`.
* `Matrix.eventually_isUnit_det_smul_one_sub`: the pencil `s • 1 - A` is invertible outside
  a finite set of scalars.
* `Matrix.algebraMap_mem_spectrum_map_iff`: `r` lies in the spectrum of `A` over `K` exactly when
  its image lies in the spectrum of `A.map (algebraMap K L)` over a field extension `L`.
* `Matrix.finrank_eigenspace_toLin'_eq_zero`: if `A - μ • 1` is invertible, the eigenspace of `A`
  at `μ` is zero-dimensional.
* `Matrix.finrank_genEigenspace_toLin'_conj`: the generalized eigenspaces of `P X P⁻¹` and of `X`
  have the same dimension.
* `LinearMap.finrank_eigenspace_toLin'_toMatrix`: the eigenspaces of an endomorphism and of its
  matrix in a basis have the same dimension.
* `Matrix.aeval_charpoly_eq_zero_of_hasEigenvalue_map`: an eigenvalue of `M.map (algebraMap A K)`
  is a root of `M.charpoly`.
* `Matrix.isIntegral_of_hasEigenvalue_map`: such an eigenvalue is integral over `A`.
* `Matrix.mulVec_mem_maxGenEigenspace_of_mul_eq`: an intertwiner `P * A = B * P` maps generalized
  eigenvectors of `A` to generalized eigenvectors of `B` for the same eigenvalue.
* `Matrix.eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top`: when the generalized
  eigenspaces of `A` span, matrices over a `K`-algebra are determined by their action on them.
* `Matrix.dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose`: generalized eigenvectors of `A`
  and of `Aᵀ` for distinct eigenvalues are orthogonal.
* `Matrix.iSup_maxGenEigenspace_fromBlocks_eq_top`: if the generalized eigenspaces of `A` and
  of `B` span, so do those of `fromBlocks A 0 0 B`.
* `Matrix.GeneralLinearGroup.mem_maxGenEigenspace_inv_of_mem`: a generalized `μ`-eigenvector of
  `A : GL n K` is a generalized `μ⁻¹`-eigenvector of `A⁻¹`.
* `Matrix.GeneralLinearGroup.iSup_maxGenEigenspace_inv_eq_top`: if the generalized eigenspaces of
  `A : GL n K` span, so do those of `A⁻¹`.

## Main definitions

* `Module.Basis.eigenspaceEquivKer`: the coordinates of a basis `b` identify the eigenspace of an
  endomorphism `f` at `μ` with the kernel of `[f]_b - μ • 1`.
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- A scalar `μ` lies in the spectrum of a square matrix `A` over a field exactly when `A` has a
nonzero eigenvector for `μ`. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul {A : Matrix n n K} {μ : K} :
    μ ∈ spectrum K A ↔ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, mulVecLin_apply, and_comm]

/-- Over an algebraically closed field, if `P` preserves the eigenspace of `D` at an eigenvalue
`μ`, then that eigenspace contains an eigenvector of `P`. -/
theorem exists_common_eigenvector [IsAlgClosed K] {D P : Matrix n n K} {μ : K}
    (hμ : μ ∈ spectrum K D)
    (h : ∀ w, D *ᵥ w = μ • w → D *ᵥ (P *ᵥ w) = μ • (P *ᵥ w)) :
    ∃ w : n → K, w ≠ 0 ∧ D *ᵥ w = μ • w ∧ ∃ c : K, P *ᵥ w = c • w := by
  let W := Module.End.eigenspace D.mulVecLin μ
  have he (w : n → K) : w ∈ W ↔ D *ᵥ w = μ • w := by
    simp only [W, Module.End.mem_eigenspace_iff, mulVecLin_apply]
  have : Nontrivial W := by
    rw [Submodule.nontrivial_iff_ne_bot]
    rwa [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff] at hμ
  -- The restriction of P acts on a nonzero finite-dimensional space.
  let L : Module.End K W :=
    P.mulVecLin.restrict fun w hw => (he _).mpr (h w ((he w).mp hw))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  exact ⟨w, fun ew => hw.2 (Subtype.ext ew), (he w).mp w.property, c,
    congrArg Subtype.val hw.apply_eq_smul⟩

/-- If column `i` of a square matrix `A` over a nontrivial commutative ring vanishes off the
diagonal, the diagonal entry `A i i` lies in the spectrum of `A`: `A i i • 1 - A` sends the `i`-th
standard basis vector to zero, so it is not invertible. -/
theorem diag_mem_spectrum_of_forall_ne_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix n n R} {i : n} (h : ∀ p, p ≠ i → A p i = 0) : A i i ∈ spectrum R A := by
  refine spectrum.mem_iff.mpr fun hu ↦ ?_
  have hv : (algebraMap R (Matrix n n R) (A i i) - A) *ᵥ Pi.single i 1 = 0 := by
    ext p
    simp only [mulVec_single_one, col_apply, Matrix.sub_apply, algebraMap_matrix_apply,
      Pi.zero_apply]
    by_cases hp : p = i
    · subst hp
      simp
    · simp [hp, h p hp]
  simpa using congrFun (mulVec_injective_of_isUnit hu (hv.trans (mulVec_zero _).symm)) i

/-- If `A - μ • 1` is invertible, the eigenspace of the square matrix `A` at `μ` is trivial. -/
theorem finrank_eigenspace_toLin'_eq_zero {A : Matrix n n K} {μ : K} (h : IsUnit (A - μ • 1)) :
    Module.finrank K (Module.End.eigenspace (toLin' A) μ) = 0 := by
  refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun v hv ↦ ?_)
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', mulVecLin_apply] at hv
  refine mulVec_injective_iff_isUnit.2 h ?_
  rw [sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self, mulVec_zero]

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, `μ` is a root of the characteristic polynomial of `A` exactly when `A` has a
nonzero eigenvector for `μ`. -/
theorem isRoot_charpoly_iff_exists_mulVec_eq_smul {A : Matrix n n R} {μ : R} :
    A.charpoly.IsRoot μ ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp [sub_mulVec, sub_eq_zero, eq_comm]

/-- Over a domain, `μ` is a root of the characteristic polynomial of `A` exactly when `A` has a
nonzero left eigenvector for `μ`. -/
theorem isRoot_charpoly_iff_exists_vecMul_eq_smul {A : Matrix n n R} {μ : R} :
    A.charpoly.IsRoot μ ↔ ∃ v ≠ 0, v ᵥ* A = μ • v := by
  rw [← charpoly_transpose, isRoot_charpoly_iff_exists_mulVec_eq_smul]
  simp only [mulVec_transpose]

end IsDomain

/-- Over a field only finitely many shifts of a square matrix are singular. -/
theorem eventually_isUnit_det_smul_one_sub (A : Matrix n n K) :
    ∀ᶠ s : K in Filter.cofinite, IsUnit (s • (1 : Matrix n n K) - A).det := by
  filter_upwards [A.finite_spectrum.compl_mem_cofinite] with s hs
  have h : s ∉ spectrum K A := hs
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at h
  exact (isUnit_iff_isUnit_det _).mp h

/-- **Left and right eigenvectors of a simple eigenvalue are not orthogonal.** If `μ` is a simple
eigenvalue of a square matrix `A` over a field, a root of multiplicity one of its characteristic
polynomial, then `w ⬝ᵥ x ≠ 0` for every nonzero right eigenvector `x`, `A *ᵥ x = μ • x`, and
every nonzero left eigenvector `w`, `w ᵥ* A = μ • w`.

See Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., §3.3.1, where this is
recalled for complex matrices with `w = yᴴ`. -/
theorem dotProduct_ne_zero_of_rootMultiplicity_eq_one {A : Matrix n n K} {μ : K}
    (hμ : A.charpoly.rootMultiplicity μ = 1) {x w : n → K} (hx : A *ᵥ x = μ • x) (hx0 : x ≠ 0)
    (hw : w ᵥ* A = μ • w) (hw0 : w ≠ 0) : w ⬝ᵥ x ≠ 0 := by
  -- For the dot product, `Aᵀ` is the adjoint of `A`, and `w` is an eigenvector of `Aᵀ`.
  have hadj : LinearMap.IsAdjointPair (dotProductBilin K K) (dotProductBilin K K) Aᵀ.mulVecLin
      A.mulVecLin := fun u v ↦ by
    simp [dotProduct_mulVec]
  have hsep : (dotProductBilin K K : (n → K) →ₗ[K] (n → K) →ₗ[K] K).SeparatingLeft :=
    fun u hu ↦ funext fun i ↦ by simpa using hu (Pi.single i 1)
  refine hadj.apply_ne_zero_of_rootMultiplicity_eq_one hsep (by rwa [charpoly_mulVecLin])
    (Module.End.eigenspace_le_maxGenEigenspace ?_) hw0
    (Module.End.eigenspace_le_maxGenEigenspace ?_) hx0
  · simpa [Module.End.mem_eigenspace_iff, mulVec_transpose] using hw
  · simpa [Module.End.mem_eigenspace_iff] using hx

/-- A scalar `r` lies in the spectrum of a square matrix `A` over a field `K` exactly when its
image lies in the spectrum of `A.map (algebraMap K L)` over a field extension `L`: both say that `r`
is a root of the characteristic polynomial of `A`. -/
theorem algebraMap_mem_spectrum_map_iff {L : Type*} [Field L] [Algebra K L] {A : Matrix n n K}
    {r : K} : algebraMap K L r ∈ spectrum L (A.map (algebraMap K L)) ↔ r ∈ spectrum K A := by
  rw [mem_spectrum_iff_exists_mulVec_eq_smul, mem_spectrum_iff_exists_mulVec_eq_smul,
    ← isRoot_charpoly_iff_exists_mulVec_eq_smul, ← isRoot_charpoly_iff_exists_mulVec_eq_smul,
    charpoly_map, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map_apply,
    map_eq_zero]

section Conj

variable {R : Type*} [CommRing R]

/-- **Conjugate matrices have generalized eigenspaces of the same dimension**: `P` maps each
generalized eigenspace of `X` onto the corresponding one of `P X P⁻¹`. -/
theorem finrank_genEigenspace_toLin'_conj (P : GL n R) (X : Matrix n n R) (μ : R) (k : ℕ∞) :
    Module.finrank R (Module.End.genEigenspace
        (toLin' ((P : Matrix n n R) * X * ((P⁻¹ : GL n R) : Matrix n n R))) μ k) =
      Module.finrank R (Module.End.genEigenspace (toLin' X) μ k) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin P)
  -- `P` intertwines `X` with `P X P⁻¹`, so it carries each generalized eigenspace onto the other.
  have h := TauCeti.map_genEigenspace_eq_of_intertwine (e := e.toLinearMap) e.injective
    (f := toLin' X) (g := toLin' ((P : Matrix n n R) * X * ((P⁻¹ : GL n R) : Matrix n n R)))
    (fun x ↦ by simp [e, mulVec_mulVec, Matrix.mul_assoc]) μ k
  rw [LinearEquiv.range, top_inf_eq] at h
  rw [← h, LinearEquiv.finrank_map_eq]

end Conj

section Map

variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R] {M : Matrix n n A}
  {μ : R}

/-- An eigenvalue of the image of a matrix `M` over `A` in a domain `R` that is an `A`-algebra is
a root of the characteristic polynomial of `M`. -/
theorem aeval_charpoly_eq_zero_of_hasEigenvalue_map
    (hμ : Module.End.HasEigenvalue (M.map (algebraMap A R)).mulVecLin μ) :
    aeval μ M.charpoly = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, charpoly_map] at hμ
  rwa [aeval_def, ← eval_map]

omit [DecidableEq n] in
/-- An eigenvalue of the image of a matrix `M` over `A` in a domain `R` that is an `A`-algebra is
integral over `A`: it is a root of the monic polynomial `M.charpoly`. -/
theorem isIntegral_of_hasEigenvalue_map
    (hμ : Module.End.HasEigenvalue (M.map (algebraMap A R)).mulVecLin μ) : IsIntegral A μ := by
  classical
  exact ⟨_, M.charpoly_monic, by
    rw [← aeval_def]; exact aeval_charpoly_eq_zero_of_hasEigenvalue_map hμ⟩

end Map

section GenEigenspace

open Module.End

variable {m R : Type*} [Fintype m] [CommSemiring R] [Algebra K R]

omit [DecidableEq n] in
/-- An intertwiner `P * A = B * P` maps generalized `μ`-eigenvectors of `A` to generalized
`μ`-eigenvectors of `B`. -/
theorem mulVec_mem_maxGenEigenspace_of_mul_eq {A : Matrix n n K} {B : Matrix m m K}
    {P : Matrix m n K} (hP : P * A = B * P) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
    P *ᵥ v ∈ maxGenEigenspace B.mulVecLin μ :=
  mapsTo_genEigenspace_of_comp P.mulVecLin
    (LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, hP])
    μ ⊤ hv

omit [Fintype m] [DecidableEq n] in
/-- If the generalized eigenspaces of `A : Matrix n n K` span `n → K`, two matrices over a
`K`-algebra `R` agreeing on the images of all generalized eigenvectors of `A` are equal. -/
theorem eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top
    {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {M N : Matrix m n R}
    (h : ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
      M *ᵥ (algebraMap K R ∘ v) = N *ᵥ (algebraMap K R ∘ v)) : M = N := by
  classical
  let lift := (Algebra.linearMap K R).compLeft n
  let f := M.mulVecLin.restrictScalars K ∘ₗ lift
  let g := N.mulVecLin.restrictScalars K ∘ₗ lift
  have heq : f = g := LinearMap.eqLocus_eq_top.mp
    (eq_top_iff.mpr (hA ▸ iSup_le fun μ v hv ↦ h μ v hv))
  ext i j
  have hj : M *ᵥ (algebraMap K R ∘ Pi.single j (1 : K)) =
      N *ᵥ (algebraMap K R ∘ Pi.single j (1 : K)) :=
    LinearMap.congr_fun heq _
  have hsingle : algebraMap K R ∘ Pi.single j (1 : K) = Pi.single j (1 : R) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  have hcol := congrFun hj i
  simp only [hsingle, mulVec_single_one, col_apply] at hcol
  exact hcol

omit [DecidableEq n] in
/-- A generalized `μ`-eigenvector of `A` and a generalized `ν`-eigenvector of `Aᵀ` are orthogonal
for the dot product when `μ ≠ ν`. -/
theorem dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose
    {A : Matrix n n K} {μ ν : K} (hμν : μ ≠ ν) {v w : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) (hw : w ∈ maxGenEigenspace Aᵀ.mulVecLin ν) :
    v ⬝ᵥ w = 0 := by
  have hadj : LinearMap.IsAdjointPair (dotProductBilin K K) (dotProductBilin K K)
      A.mulVecLin Aᵀ.mulVecLin := fun u v ↦ by
    simp only [dotProductBilin_apply_apply, mulVecLin_apply, mulVec_transpose]
    rw [dotProduct_comm (A *ᵥ u), dotProduct_mulVec, dotProduct_comm (v ᵥ* A)]
  exact hadj.apply_eq_zero_of_mem_genEigenspace (sub_ne_zero.mpr hμν).isUnit hv hw

omit [DecidableEq n] in
/-- If the generalized eigenspaces of `A` and `B` span, then those of `fromBlocks A 0 0 B` span. -/
theorem iSup_maxGenEigenspace_fromBlocks_eq_top
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ = ⊤ := by
  classical
  let inlM := (fromRows (1 : Matrix m m K) (0 : Matrix n m K)).mulVecLin
  let inrM := (fromRows (0 : Matrix m n K) (1 : Matrix n n K)).mulVecLin
  have h1 : ∀ μ, (maxGenEigenspace A.mulVecLin μ).map inlM ≤
      maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := fun μ ↦
    Module.End.map_genEigenspace_le inlM
      (LinearMap.ext fun x ↦ by simp [inlM, fromBlocks_mulVec]) μ ⊤
  have h2 : ∀ μ, (maxGenEigenspace B.mulVecLin μ).map inrM ≤
      maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := fun μ ↦
    Module.End.map_genEigenspace_le inrM
      (LinearMap.ext fun x ↦ by simp [inrM, fromBlocks_mulVec]) μ ⊤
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
    simpa [inlM] using (iSup_le fun μ ↦ (h1 μ).trans
      (le_iSup (fun ν ↦ maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin ν) μ)) him
  have hx2 : Sum.elim (0 : m → K) (fun j ↦ x (Sum.inr j)) ∈
      ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ := by
    have hm : (fun j ↦ x (Sum.inr j)) ∈ ⨆ μ, maxGenEigenspace B.mulVecLin μ :=
      hB ▸ Submodule.mem_top
    have him := Submodule.mem_map_of_mem (f := inrM) hm
    rw [Submodule.map_iSup] at him
    simpa [inrM] using (iSup_le fun μ ↦ (h2 μ).trans
      (le_iSup (fun ν ↦ maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin ν) μ)) him
  exact hx ▸ Submodule.add_mem _ hx1 hx2

namespace GeneralLinearGroup

/-- A generalized `μ`-eigenvector of an invertible matrix `A` is a generalized `μ⁻¹`-eigenvector
of `A⁻¹`. -/
theorem mem_maxGenEigenspace_inv_of_mem (A : GL n K) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace (A : Matrix n n K).mulVecLin μ) :
    v ∈ maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    have h := maxGenEigenspace_zero_eq_bot_of_injective
      (GeneralLinearGroup.toLin A).toLinearEquiv.injective
    have hlin : (↑(GeneralLinearGroup.toLin A).toLinearEquiv : Module.End K (n → K)) =
        (A : Matrix n n K).mulVecLin := GeneralLinearGroup.coe_toLin A
    rw [hlin] at h
    exact hv₀ ((Submodule.mem_bot K).mp (h ▸ hv))
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace (A : Matrix n n K).mulVecLin μ v).mp hv
  refine (mem_maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ⁻¹ v).mpr ⟨k, ?_⟩
  set fA : Module.End K (n → K) := (A : Matrix n n K).mulVecLin
  set fAinv : Module.End K (n → K) := ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin
  have hmul (B C : GL n K) (hBC : B * C = 1) :
      (B : Matrix n n K).mulVecLin * (C : Matrix n n K).mulVecLin = 1 := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, one_apply_eq_self, mulVecLin_apply, mulVecLin_apply,
      mulVec_mulVec, ← Units.val_mul, hBC, Units.val_one, one_mulVec]
  have h1 : fAinv * (fA - μ • 1) = 1 - μ • fAinv := by
    rw [mul_sub, hmul _ _ (inv_mul_cancel A), mul_smul_comm, mul_one]
  have h2 : (fA - μ • 1) * fAinv = 1 - μ • fAinv := by
    rw [sub_mul, hmul _ _ (mul_inv_cancel A), smul_mul_assoc, one_mul]
  have hcomm : Commute ((-(μ⁻¹)) • fAinv) (fA - μ • 1) := by
    rw [commute_iff_eq, smul_mul_assoc, mul_smul_comm, h1, h2]
  have hfac : fAinv - μ⁻¹ • (1 : Module.End K (n → K)) = ((-(μ⁻¹)) • fAinv) * (fA - μ • 1) := by
    rw [smul_mul_assoc, h1, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ₀, neg_smul,
      neg_one_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
  rw [hfac, hcomm.mul_pow, mul_apply_eq_comp, hk, map_zero]

/-- If the generalized eigenspaces of `A : GL n K` span, then those of `A⁻¹` span as well. -/
theorem iSup_maxGenEigenspace_inv_eq_top (A : GL n K)
    (hA : ⨆ μ, maxGenEigenspace (A : Matrix n n K).mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ = ⊤ := by
  rw [eq_top_iff, ← hA, iSup_le_iff]
  intro μ v hv
  exact le_iSup (fun ν ↦ maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin ν) μ⁻¹
    (A.mem_maxGenEigenspace_inv_of_mem hv)

end GeneralLinearGroup

end GenEigenspace

end Matrix

namespace LinearMap

variable {n R M : Type*} [Fintype n] [DecidableEq n] [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism and its matrix in a basis have eigenspaces of the same dimension: the
coordinates of the basis intertwine the two. -/
theorem finrank_eigenspace_toLin'_toMatrix (b : Module.Basis n R M) (f : Module.End R M) (μ : R) :
    Module.finrank R (Module.End.eigenspace (Matrix.toLin' (LinearMap.toMatrix b b f)) μ) =
      Module.finrank R (Module.End.eigenspace f μ) := by
  rw [TauCeti.eigenspace_eq_comap_of_intertwine (e := b.equivFun)
    (g := Matrix.toLin' (LinearMap.toMatrix b b f)) (fun x ↦ by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Module.Basis.equivFun_apply,
          Module.Basis.equivFun_apply,
        LinearMap.toMatrix_mulVec_repr]) μ,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end LinearMap

namespace Module.Basis

variable {n R M : Type*} [Fintype n] [DecidableEq n] [CommRing R] [AddCommGroup M] [Module R M]

/-- The coordinates of a basis `b` carry the eigenspace of an endomorphism `f` at `μ` onto the
kernel of `[f]_b - μ • 1`, the eigenvectors of the matrix of `f` in `b`. -/
noncomputable def eigenspaceEquivKer (b : Basis n R M) (f : Module.End R M) (μ : R) :
    Module.End.eigenspace f μ ≃ₗ[R]
      LinearMap.ker (LinearMap.toMatrix b b f - μ • 1).mulVecLin :=
  b.equivFun.ofSubmodules _ _ <| by
    rw [TauCeti.eigenspace_eq_comap_of_intertwine (e := b.equivFun)
      (g := Matrix.toLin' (LinearMap.toMatrix b b f))
      (fun x ↦ by simp [LinearMap.toMatrix_mulVec_repr]) μ,
      Submodule.map_comap_eq_of_surjective b.equivFun.surjective]
    ext x
    simp [sub_eq_zero]

/-- `Module.Basis.eigenspaceEquivKer` takes an eigenvector to its coordinates. -/
@[simp]
theorem coe_eigenspaceEquivKer_apply (b : Basis n R M) (f : Module.End R M) (μ : R)
    (v : Module.End.eigenspace f μ) : (b.eigenspaceEquivKer f μ v : n → R) = b.repr v :=
  (rfl)

/-- The inverse of `Module.Basis.eigenspaceEquivKer` takes coordinates to the corresponding linear
combination of the basis vectors. -/
@[simp]
theorem coe_eigenspaceEquivKer_symm_apply (b : Basis n R M) (f : Module.End R M) (μ : R)
    (x : LinearMap.ker (LinearMap.toMatrix b b f - μ • 1).mulVecLin) :
    ((b.eigenspaceEquivKer f μ).symm x : M) = ∑ i, (x : n → R) i • b i :=
  b.equivFun_symm_apply x

end Module.Basis
