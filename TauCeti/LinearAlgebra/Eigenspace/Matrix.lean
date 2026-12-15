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
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.FieldTheory.Minpoly.PowDvd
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
integral over `A`. Over a perfect field `K`, an eigenvalue in an extension field `L` of
`A.map (algebraMap K L)` whose eigenspace has dimension more than half the size of `A` lies in
`K`: its multiplicity as a root of the characteristic polynomial is at least that dimension.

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
* `Matrix.mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace`: over a perfect field, an
  eigenvalue whose eigenspace has dimension more than half the size of the matrix is rational over
  the base field.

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

omit [DecidableEq n] in
/-- Over a perfect field `K`, an eigenvalue `μ` in a field extension `L` of the image of a square
matrix `A` over `K`, whose eigenspace has dimension more than half the size of `A`, lies in `K`:
the dimension of the eigenspace is at most the multiplicity of `μ` as a root of the characteristic
polynomial of `A`, whose degree is the size of `A`. -/
theorem mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace {L : Type*} [PerfectField K]
    [Field L] [Algebra K L] (A : Matrix n n K) {μ : L}
    (h : Fintype.card n <
      2 * Module.finrank L (Module.End.eigenspace (A.map (algebraMap K L)).mulVecLin μ)) :
    μ ∈ (algebraMap K L).range := by
  classical
  have h1 := LinearMap.finrank_eigenspace_le (A.map (algebraMap K L)).mulVecLin μ
  rw [charpoly_mulVecLin, charpoly_map] at h1
  apply mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity (f := A.charpoly)
  rw [charpoly_natDegree_eq_dim]
  omega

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
