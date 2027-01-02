/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Eigenspace.Decomposition
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Eigenvectors of matrices, the spectrum and conjugation

Mathlib identifies the spectrum of a square matrix with that of the endomorphism `Matrix.toLin'`
it defines (`Matrix.spectrum_mulVecLin`), and the spectrum of an endomorphism of a
finite-dimensional vector space with its eigenvalues
(`Module.End.hasEigenvalue_iff_mem_spectrum`). This file records
the composite in matrix language: a scalar lies in the spectrum of a matrix over a field exactly
when the matrix has a nonzero eigenvector for it, and exactly when it is a root of the minimal
polynomial of the matrix. Over any nontrivial commutative ring a
diagonal entry whose column vanishes off the diagonal lies in the spectrum. Over a domain, the
roots of the characteristic polynomial are exactly the scalars with a nonzero eigenvector, and
exactly those with a nonzero left eigenvector. A left and a right eigenvector of a simple
eigenvalue, a root of multiplicity one of the characteristic polynomial, are never orthogonal for
the dot product. Since the characteristic polynomial commutes with
`algebraMap`, a scalar `r` lies in the spectrum of a matrix `A` over a field `K` exactly when
`algebraMap K L r` lies in the spectrum of `A.map (algebraMap K L)` over any field extension `L`.
The eigenspace at `μ` is the kernel of `A - μ • 1`, so its dimension is the size of `A` minus
the rank of `A - μ • 1`, and it is trivial when `A - μ • 1` is invertible. It also records that
conjugate matrices have generalized eigenspaces of the same dimension, and that an endomorphism and
its matrix in a basis have eigenspaces of the same dimension; the coordinates of the basis identify
the eigenspace of the endomorphism at `μ` with the kernel of its matrix minus `μ • 1`. Finally, an
eigenvalue of the image of a matrix `M` over `A` in an `A`-algebra that is a domain is a root of
the characteristic polynomial of `M`, and so is
integral over `A`. For generalized eigenspaces, it records transport along intertwiners and to
the inverse of an invertible matrix, the orthogonality of generalized eigenvectors of `A` and `Aᵀ`
for distinct eigenvalues, and an extensionality principle when the generalized eigenspaces span.
The generalized eigenspaces of a block-diagonal matrix `fromBlocks A 0 0 B` span when those of `A`
and of `B` do, and spanning is preserved by conjugation by an invertible matrix and by passing to
the inverse of an invertible matrix. A nonzero vector `v` is an eigenvector of `M` exactly when
`M *ᵥ v` lies on the line `R ∙ v`; the file records how such lines move under matrices, and that
a `2 × 2` matrix over a field which is not scalar has at most two eigenlines (compare
`Module.End.encard_eigenlines_le_two`).

## Main results

* `Matrix.mem_spectrum_iff_exists_mulVec_eq_smul`: `μ ∈ spectrum K A` if and only if
  `A *ᵥ v = μ • v` for some nonzero vector `v`.
* `Matrix.mem_roots_minpoly_iff_hasEigenvalue`: the roots of the minimal polynomial of `A` are
  exactly the eigenvalues of `A.mulVecLin`.
* `Matrix.exists_common_eigenvector`: a nonzero eigenspace invariant under a second matrix
  contains a common eigenvector over an algebraically closed field.
* `Matrix.diag_mem_spectrum_of_forall_ne_eq_zero`: a diagonal entry whose column vanishes off the
  diagonal lies in the spectrum.
* `Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul`,
  `Matrix.isRoot_charpoly_iff_exists_vecMul_eq_smul`: over a domain, `μ` is a root of the
  characteristic polynomial of `A` if and only if `A *ᵥ v = μ • v`, respectively
  `v ᵥ* A = μ • v`, for some nonzero vector `v`.
* `Matrix.exists_mulVec_eq_smul_iff_fin_two`: over a domain, a `2 × 2` matrix `A` has a nonzero
  eigenvector for `μ` if and only if `μ ^ 2 - (trace A) μ + det A = 0`.
* `Matrix.exists_vecMul_eq_smul_of_rootMultiplicity_eq_one`: a simple root of the characteristic
  polynomial has a left eigenvector that is an eigenvector of every matrix in the commutant.
* `Matrix.dotProduct_ne_zero_of_rootMultiplicity_eq_one`: if `μ` is a simple eigenvalue of `A`,
  `A *ᵥ x = μ • x` and `w ᵥ* A = μ • w` with `x` and `w` nonzero, then `w ⬝ᵥ x ≠ 0`.
* `Matrix.eventually_isUnit_det_smul_one_sub`: the pencil `s • 1 - A` is invertible outside
  a finite set of scalars.
* `Matrix.algebraMap_mem_spectrum_map_iff`: `r` lies in the spectrum of `A` over `K` exactly when
  its image lies in the spectrum of `A.map (algebraMap K L)` over a field extension `L`.
* `Matrix.finrank_eigenspace_toLin'_eq_zero`: if `A - μ • 1` is invertible, the eigenspace of `A`
  at `μ` is zero-dimensional.
* `Matrix.finrank_eigenspace_toLin'`: over a domain, the eigenspace of `A` at `μ` has dimension
  the size of `A` minus the rank of `A - μ • 1`.
* `Matrix.finrank_genEigenspace_toLin'_conj`: the generalized eigenspaces of `P X P⁻¹` and of `X`
  have the same dimension.
* `LinearMap.finrank_eigenspace_toLin'_toMatrix`: the eigenspaces of an endomorphism and of its
  matrix in a basis have the same dimension.
* `Matrix.aeval_charpoly_eq_zero_of_hasEigenvalue_map`: an eigenvalue of `M.map (algebraMap A K)`
  is a root of `M.charpoly`.
* `Matrix.isIntegral_of_hasEigenvalue_map`: such an eigenvalue is integral over `A`.
* `Matrix.mulVec_mem_maxGenEigenspace_of_mul_eq`: an intertwiner `P * A = B * P` maps generalized
  eigenvectors of `A` to generalized eigenvectors of `B` for the same eigenvalue.
* `Matrix.eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top`,
  `Matrix.eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top`,
  `Matrix.eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top`: when the generalized
  eigenspaces of `A` (and `B`) span, vectors and matrices over a `K`-algebra are determined by
  their dot-product or multiplication action on them.
* `Matrix.dotProduct_eq_zero_of_mem_maxGenEigenspace_transpose`: generalized eigenvectors of `A`
  and of `Aᵀ` for distinct eigenvalues are orthogonal.
* `Matrix.iSup_maxGenEigenspace_transpose_eq_top_iff`: the generalized eigenspaces of `Aᵀ` span
  if and only if those of `A` span.
* `Matrix.iSup_maxGenEigenspace_fromBlocks_eq_top`: if the generalized eigenspaces of `A` and
  of `B` span, so do those of `fromBlocks A 0 0 B`.
* `Matrix.GeneralLinearGroup.mulVecLin_scalar_mul` and
  `Matrix.GeneralLinearGroup.maxGenEigenspace_scalar_mul`: a unit scalar scales the matrix
  endomorphism and relabels its maximal generalized eigenspaces.
* `Matrix.GeneralLinearGroup.mem_maxGenEigenspace_inv_of_mem`: a generalized `μ`-eigenvector of
  `A : GL n K` is a generalized `μ⁻¹`-eigenvector of `A⁻¹`.
* `Matrix.GeneralLinearGroup.iSup_maxGenEigenspace_eq_top_of_mul_eq`: if `Q * X = Y * Q` for
  `Q : GL n K` and the generalized eigenspaces of `X` span, so do those of `Y`.
* `Matrix.GeneralLinearGroup.iSup_maxGenEigenspace_inv_eq_top`: if the generalized eigenspaces of
  `A : GL n K` span, so do those of `A⁻¹`.
* `Matrix.eq_smul_one_of_sub_smul_one_mul_eq_zero`: over a field of characteristic zero with a
  subfield `F`, if `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` with `ρ₁ ∉ F`, `ρ₂ ∈ F`, and `M.trace ∈ F`,
  then `M = ρ₂ • 1`.
* `Matrix.mulVec_mem_span_singleton_of_span_singleton_eq`: being an eigenvector depends only on
  the line spanned.
* `Matrix.GeneralLinearGroup.mulVec_mem_span_singleton_mulVec_iff`: an invertible matrix `g`
  sends `x` onto the line of `g w` exactly when `x` lies on the line of `w`.
* `Matrix.mem_span_singleton_of_mulVec_eq_smul_fin_two`: the eigenvectors of a non-scalar
  `2 × 2` matrix for one eigenvalue are proportional.
* `Matrix.mem_span_singleton_or_mem_span_singleton_of_mulVec_mem_fin_two`: a non-scalar `2 × 2`
  matrix has at most two eigenlines.

## Main definitions

* `Module.Basis.eigenspaceEquivKer`: the coordinates of a basis `b` identify the eigenspace of an
  endomorphism `f` at `μ` with the kernel of `[f]_b - μ • 1`.

## Provenance

`Matrix.exists_vecMul_eq_smul_of_rootMultiplicity_eq_one` is adapted from
`New.Space.row_mul_eq_smul_of_commute` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The action of `(A - r I)(A - s I)` on an eigenvector of `A` with eigenvalue `θ`. -/
theorem sub_mul_sub_mulVec {R : Type*} [CommRing R] {A : Matrix n n R} {u : n → R}
    {θ r s : R} (h : A *ᵥ u = θ • u) :
    ((A - r • 1) * (A - s • 1)) *ᵥ u = ((θ - r) * (θ - s)) • u := by
  have shift (x : R) : (A - x • 1) *ᵥ u = (θ - x) • u := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]
  rw [← mulVec_mulVec, shift, mulVec_smul, shift, smul_smul, mul_comm]

/-- A scalar `μ` lies in the spectrum of a square matrix `A` over a field exactly when `A` has a
nonzero eigenvector for `μ`. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul {A : Matrix n n K} {μ : K} :
    μ ∈ spectrum K A ↔ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, mulVecLin_apply, and_comm]

/-- A scalar `μ` is a root of the minimal polynomial of a square matrix `A` over a field exactly
when it is an eigenvalue of `A.mulVecLin`. -/
theorem mem_roots_minpoly_iff_hasEigenvalue {A : Matrix n n K} {μ : K} :
    μ ∈ (minpoly K A).roots ↔ Module.End.HasEigenvalue A.mulVecLin μ := by
  rw [mem_roots (minpoly.ne_zero (Matrix.isIntegral A)), ← minpoly_mulVecLin,
    Module.End.hasEigenvalue_iff_isRoot]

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

/-- An eigenspace has rank at most one if a weighted sum of coordinates detects zero on it. -/
theorem finrank_eigenspace_le_one_of_sum_eq_zero {ι K : Type*} [Fintype ι] [CommRing K]
    (M : Matrix ι ι K) (η : K) (w : ι → K)
    (h : ∀ v, M *ᵥ v = η • v → ∑ i, v i * w i = 0 → v = 0) :
    Module.finrank K (Module.End.eigenspace M.mulVecLin η) ≤ 1 := by
  nontriviality K
  let f := (∑ i, LinearMap.lsmul K K (w i) ∘ₗ
    LinearMap.proj (R := K) (φ := fun _ : ι ↦ K) i).comp
    (Module.End.eigenspace M.mulVecLin η).subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv ↦
    Subtype.ext <| h _ (by simpa using Module.End.mem_eigenspace_iff.1 v.property)
      (by simpa [f, mul_comm] using hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- Distinct diagonal entries give eigenspaces of rank at most one. -/
theorem finrank_eigenspace_diagonal_le_one {R : Type*} [CommRing R] [IsDomain R]
    {d : n → R} (hd : Function.Injective d) (μ : R) :
    Module.finrank R (Module.End.eigenspace (diagonal d).mulVecLin μ) ≤ 1 := by
  apply finrank_eigenspace_le_one_of_sum_eq_zero _ _ (fun _ ↦ 1)
  intro v hv hs
  have he (i : n) (hi : v i ≠ 0) : d i = μ := by
    apply mul_right_cancel₀ hi
    simpa only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun hv i
  funext i
  by_contra hi
  rw [Finset.sum_eq_single i] at hs
  · exact hi (by simpa using hs)
  · intro j _ hji
    suffices v j = 0 by simp [this]
    exact Classical.byContradiction fun hj ↦ hji (hd ((he j hj).trans (he i hi).symm))
  · simp

/-- If `r` is a simple root of the characteristic polynomial of `A`, then `r` has a left
eigenvector `v`, and every matrix that commutes with `A` multiplies `v` by a scalar. -/
theorem exists_vecMul_eq_smul_of_rootMultiplicity_eq_one {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι F} {r : F} (hr : A.charpoly.rootMultiplicity r = 1) :
    ∃ v : ι → F, v ≠ 0 ∧ v ᵥ* A = r • v ∧ ∀ t, Commute t A → ∃ a : F, v ᵥ* t = a • v := by
  let f : Module.End F (ι → F) := Aᵀ.mulVecLin
  have hf (v : ι → F) : f v = v ᵥ* A := by simp [f]
  have hf_char : f.charpoly = A.charpoly := by rw [charpoly_mulVecLin, charpoly_transpose]
  have hev : f.HasEigenvalue r := (Module.End.hasEigenvalue_iff_isRoot_charpoly f r).2
    (hf_char ▸ (Polynomial.rootMultiplicity_pos'.1 (hr ▸ one_pos)).2)
  -- the eigenspace is a line, as `r` is a simple root
  have h_rank : Module.finrank F (f.eigenspace r) = 1 := by
    refine le_antisymm ((LinearMap.finrank_eigenspace_le f r).trans ?_)
      (Submodule.one_le_finrank_iff.2 hev)
    rw [hf_char, hr]
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hvA : v ᵥ* A = r • v := by rw [← hf, hv.apply_eq_smul]
  refine ⟨v, hv.2, hvA, fun t ht ↦ ?_⟩
  have h_mem : v ᵥ* t ∈ f.eigenspace r := by
    rw [Module.End.mem_eigenspace_iff, hf, vecMul_vecMul, ht.eq, ← vecMul_vecMul, hvA, smul_vecMul]
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h_rank (x := ⟨v, hv.1⟩)
    (fun h ↦ hv.2 (congrArg Subtype.val h)) ⟨_, h_mem⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, the geometric multiplicity of `μ` as an eigenvalue of a square matrix `A`, the
dimension of its eigenspace, is the size of `A` minus the rank of `A - μ • 1`. -/
theorem finrank_eigenspace_toLin' (A : Matrix n n R) (μ : R) :
    Module.finrank R (Module.End.eigenspace (toLin' A) μ) =
      Fintype.card n - (A - μ • 1).rank := by
  have h : Module.End.eigenspace (toLin' A) μ = LinearMap.ker (A - μ • 1).mulVecLin := by
    ext v
    simp [sub_eq_zero]
  have hrk := (LinearMap.ker (A - μ • 1).mulVecLin).finrank_quotient_add_finrank
  rw [(A - μ • 1).mulVecLin.quotKerEquivRange.finrank_eq, finrank_range_mulVecLin,
    Module.finrank_fintype_fun_eq_card] at hrk
  rw [h]
  omega

/-- Over a domain, `μ` is a root of the characteristic polynomial of `A` exactly when `A` has a
nonzero eigenvector for `μ`. -/
theorem isRoot_charpoly_iff_exists_mulVec_eq_smul {A : Matrix n n R} {μ : R} :
    A.charpoly.IsRoot μ ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp [sub_mulVec, sub_eq_zero, eq_comm]

/-- Over a domain, `μ` is an eigenvalue of a `2 × 2` matrix `A`, with a nonzero eigenvector,
exactly when `μ ^ 2 - (trace A) μ + det A = 0`. -/
theorem exists_mulVec_eq_smul_iff_fin_two {A : Matrix (Fin 2) (Fin 2) R} {μ : R} :
    (∃ v ≠ 0, A *ᵥ v = μ • v) ↔ μ ^ 2 - A.trace * μ + A.det = 0 := by
  rw [← isRoot_charpoly_iff_exists_mulVec_eq_smul, Polynomial.IsRoot.def, charpoly_fin_two]
  simp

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
  refine hadj.apply_ne_zero_of_rootMultiplicity_eq_one separatingLeft_dotProductBilin
    (by rwa [charpoly_mulVecLin])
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
/-- If the generalized eigenspaces of `A : Matrix n n K` span `n → K`, two vectors over a
`K`-algebra `R` having the same dot product with the image of every generalized eigenvector of `A`
are equal. -/
theorem eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top
    {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {x y : n → R}
    (h : ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
      x ⬝ᵥ (algebraMap K R ∘ v) = y ⬝ᵥ (algebraMap K R ∘ v)) : x = y := by
  classical
  let lift := (Algebra.linearMap K R).compLeft n
  let f := (dotProductBilin R R x).restrictScalars K ∘ₗ lift
  let g := (dotProductBilin R R y).restrictScalars K ∘ₗ lift
  have heq : f = g := Submodule.hom_ext_of_iSup_eq_top hA h
  ext j
  have hj : x ⬝ᵥ (algebraMap K R ∘ Pi.single j (1 : K)) =
      y ⬝ᵥ (algebraMap K R ∘ Pi.single j (1 : K)) := LinearMap.congr_fun heq _
  have hsingle : algebraMap K R ∘ Pi.single j (1 : K) = Pi.single j (1 : R) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  simpa only [hsingle, dotProduct_single, mul_one] using hj

omit [Fintype m] [DecidableEq n] in
/-- If the generalized eigenspaces of `A : Matrix n n K` span `n → K`, two matrices over a
`K`-algebra `R` agreeing on the images of all generalized eigenvectors of `A` are equal. -/
theorem eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top
    {A : Matrix n n K} (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {M N : Matrix m n R}
    (h : ∀ μ : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ,
      M *ᵥ (algebraMap K R ∘ v) = N *ᵥ (algebraMap K R ∘ v)) : M = N := by
  classical
  exact Matrix.ext fun i j ↦
    congrFun (eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦
      congrFun (h μ v hv) i) j

omit [DecidableEq n] in
/-- If the generalized eigenspaces of `A : Matrix m m K` and of `B : Matrix n n K` span,
two matrices over a `K`-algebra `R` agreeing on the tensor products of generalized eigenvectors
of `A` and `B` are equal. -/
theorem eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top
    {p : Type*} {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ ν, maxGenEigenspace B.mulVecLin ν = ⊤)
    {M N : Matrix p (m × n) R}
    (h : ∀ μ ν : K, ∀ v ∈ maxGenEigenspace A.mulVecLin μ, ∀ w ∈ maxGenEigenspace B.mulVecLin ν,
      M *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2)) =
        N *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2))) : M = N := by
  ext i ⟨a, b⟩
  have h1 (μ : K) (v : m → K) (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
      (fun b' ↦ ∑ a', M i (a', b') * algebraMap K R (v a')) =
        (fun b' ↦ ∑ a', N i (a', b') * algebraMap K R (v a')) := by
    refine eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top hB fun ν w hw ↦ ?_
    have hi := congrFun (h μ ν v hv w hw) i
    simpa [mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc,
      map_mul] using hi
  exact congrFun (eq_of_dotProduct_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦
    congrFun (h1 μ v hv) b) a

/-- An invertible matrix has trivial generalized zero eigenspace. -/
theorem eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit {A : Matrix n n K}
    (hA : IsUnit A) {v : n → K} (hv : v ∈ maxGenEigenspace A.mulVecLin 0) : v = 0 := by
  rwa [maxGenEigenspace_zero_eq_bot_of_injective (Matrix.mulVec_injective_of_isUnit hA),
    Submodule.mem_bot] at hv

omit [Fintype m] in
/-- For an invertible matrix it suffices to test equality on the generalized eigenvectors
with unit eigenvalues, provided the generalized eigenspaces span. -/
theorem eq_of_mulVec_comp_eq_of_isUnit {A : Matrix n n K} (ha : IsUnit A)
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) {M N : Matrix m n R}
    (h : ∀ μ : Kˣ, ∀ v ∈ maxGenEigenspace A.mulVecLin (μ : K),
      M *ᵥ (algebraMap K R ∘ v) = N *ᵥ (algebraMap K R ∘ v)) : M = N := by
  refine eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun μ v hv ↦ ?_
  by_cases hμ : μ = 0
  · subst hμ
    rw [eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit ha hv]
    ext i
    simp [mulVec, dotProduct]
  exact h (Units.mk0 μ hμ) v hv

/-- Tensor products of generalized eigenvectors with unit eigenvalues test equality
when the two matrices are invertible and their generalized eigenspaces span. -/
theorem eq_of_mulVec_kronecker_eq_of_isUnit [DecidableEq m] {p : Type*}
    {A : Matrix m m K} {B : Matrix n n K} (ha : IsUnit A) (hb : IsUnit B)
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ ν, maxGenEigenspace B.mulVecLin ν = ⊤)
    {M N : Matrix p (m × n) R}
    (h : ∀ μ ν : Kˣ, ∀ v ∈ maxGenEigenspace A.mulVecLin (μ : K),
      ∀ w ∈ maxGenEigenspace B.mulVecLin (ν : K),
      M *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2)) =
        N *ᵥ (fun q : m × n ↦ algebraMap K R (v q.1 * w q.2))) : M = N := by
  refine eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top hA hB fun μ ν v hv w hw ↦ ?_
  by_cases hμ : μ = 0
  · subst hμ
    rw [eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit ha hv]
    ext i
    simp [mulVec, dotProduct]
  by_cases hν : ν = 0
  · subst hν
    rw [eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit hb hw]
    ext i
    simp [mulVec, dotProduct]
  exact h (Units.mk0 μ hμ) (Units.mk0 ν hν) v hv w hw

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
  exact hadj.apply_eq_zero_of_mem_genEigenspace (.of_ne_zero (sub_ne_zero.mpr hμν)) hv hw

omit [Fintype m] [DecidableEq n] in
/-- The generalized eigenspaces of `Aᵀ` span if and only if those of `A` span. -/
theorem iSup_maxGenEigenspace_transpose_eq_top_iff {A : Matrix n n K} :
    (⨆ μ, maxGenEigenspace Aᵀ.mulVecLin μ = ⊤) ↔
      ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤ := by
  classical
  rw [iSup_maxGenEigenspace_eq_top_iff_splits_minpoly,
    iSup_maxGenEigenspace_eq_top_iff_splits_minpoly,
    minpoly_mulVecLin, minpoly_mulVecLin, minpoly_transpose]

omit [DecidableEq n] in
/-- If the generalized eigenspaces of `A` and `B` span, then those of `fromBlocks A 0 0 B` span. -/
theorem iSup_maxGenEigenspace_fromBlocks_eq_top
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤)
    (hB : ⨆ μ, maxGenEigenspace B.mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ = ⊤ := by
  classical
  let e := LinearEquiv.sumArrowLequivProdArrow m n K K
  have he (x : m ⊕ n → K) :
      e ((fromBlocks A 0 0 B).mulVecLin x) = (A.mulVecLin.prodMap B.mulVecLin) (e x) := by
    have hfst : (e x).1 = x ∘ Sum.inl := funext (LinearEquiv.sumArrowLequivProdArrow_apply_fst x)
    have hsnd : (e x).2 = x ∘ Sum.inr := funext (LinearEquiv.sumArrowLequivProdArrow_apply_snd x)
    ext i <;> simp [hfst, hsnd, e, fromBlocks_mulVec]
  have hgen (μ : K) :
      maxGenEigenspace (fromBlocks A 0 0 B).mulVecLin μ =
        (maxGenEigenspace (A.mulVecLin.prodMap B.mulVecLin) μ).map e.symm.toLinearMap := by
    rw [maxGenEigenspace, maxGenEigenspace,
      TauCeti.genEigenspace_eq_comap_of_intertwine e.injective he μ ⊤,
      Submodule.comap_equiv_eq_map_symm]
  simp_rw [hgen, ← Submodule.map_iSup, Module.End.iSup_maxGenEigenspace_prodMap, hA, hB,
    Submodule.prod_top, Submodule.map_top, LinearEquiv.range]

namespace GeneralLinearGroup

/-- Multiplication by a scalar matrix scales the associated linear endomorphism. -/
theorem mulVecLin_scalar_mul {R : Type*} [CommRing R] (c : Rˣ) (C : GL n R) :
    ((scalar n c * C : GL n R) : Matrix n n R).mulVecLin =
      (c : R) • (C : Matrix n n R).mulVecLin := by
  ext x i
  simp

/-- After multiplication by a unit scalar, the maximal generalized eigenspace at `μ` is the
original maximal generalized eigenspace at `μ / c`. -/
theorem maxGenEigenspace_scalar_mul (c : Kˣ) (C : GL n K) (μ : K) :
    maxGenEigenspace ((scalar n c * C : GL n K) : Matrix n n K).mulVecLin μ =
      maxGenEigenspace (C : Matrix n n K).mulVecLin (μ / (c : K)) := by
  simp only [mulVecLin_scalar_mul, maxGenEigenspace,
    Module.End.genEigenspace_smul_eq_div _ c.ne_zero]

/-- A generalized `μ`-eigenvector of an invertible matrix `A` is a generalized `μ⁻¹`-eigenvector
of `A⁻¹`. -/
theorem mem_maxGenEigenspace_inv_of_mem (A : GL n K) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace (A : Matrix n n K).mulVecLin μ) :
    v ∈ maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ⁻¹ := by
  rw [← GeneralLinearGroup.coe_toLin A⁻¹, map_inv, maxGenEigenspace,
    LinearMap.GeneralLinearGroup.genEigenspace_inv]
  simpa [GeneralLinearGroup.coe_toLin] using hv

/-- If `Q * X = Y * Q` for an invertible matrix `Q` and the generalized eigenspaces of `X` span,
then those of `Y` span as well. -/
theorem iSup_maxGenEigenspace_eq_top_of_mul_eq (Q : GL n K) {X Y : Matrix n n K}
    (hXY : (Q : Matrix n n K) * X = Y * Q) (hX : ⨆ μ, maxGenEigenspace X.mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace Y.mulVecLin μ = ⊤ := by
  have hsurj : Function.Surjective (Q : Matrix n n K).mulVecLin :=
    (GeneralLinearGroup.toLin Q).toLinearEquiv.surjective
  have hmap (μ : K) : (maxGenEigenspace X.mulVecLin μ).map (Q : Matrix n n K).mulVecLin =
      maxGenEigenspace Y.mulVecLin μ :=
    TauCeti.map_maxGenEigenspace_eq_of_intertwine hsurj
      (fun x ↦ by simp only [mulVecLin_apply, mulVec_mulVec, hXY]) hX μ
  simp_rw [← hmap, ← Submodule.map_iSup, hX, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hsurj

/-- If the generalized eigenspaces of `A : GL n K` span, then those of `A⁻¹` span as well. -/
theorem iSup_maxGenEigenspace_inv_eq_top (A : GL n K)
    (hA : ⨆ μ, maxGenEigenspace (A : Matrix n n K).mulVecLin μ = ⊤) :
    ⨆ μ, maxGenEigenspace ((A⁻¹ : GL n K) : Matrix n n K).mulVecLin μ = ⊤ := by
  simp_rw [← GeneralLinearGroup.coe_toLin A⁻¹, map_inv,
    LinearMap.GeneralLinearGroup.iSup_maxGenEigenspace_inv, GeneralLinearGroup.coe_toLin]
  exact hA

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

namespace Matrix

/-- Over a field, if a square matrix `M` satisfies `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` with
`ρ₁ ≠ ρ₂`, then the dimensions of the `ρ₁`- and `ρ₂`-eigenspaces of `M.mulVecLin` add up to
`Fintype.card n`. -/
theorem finrank_eigenspace_mulVecLin_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {M : Matrix n n K} {ρ₁ ρ₂ : K}
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₁) +
      Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₂) =
      Fintype.card n := by
  rw [Module.End.finrank_eigenspace_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
      (mulVecLin_sub_smul_one_mul_eq_zero h) hρ,
    Module.finrank_fintype_fun_eq_card]

/-- Over a field, if a square matrix `M` satisfies `(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` with
`ρ₁ ≠ ρ₂`, then its trace is `m₁ * ρ₁ + m₂ * ρ₂`, where `m₁` and `m₂` are the dimensions of the
`ρ₁`- and `ρ₂`-eigenspaces of `M.mulVecLin`. -/
theorem trace_eq_of_sub_smul_one_mul_eq_zero
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {M : Matrix n n K} {ρ₁ ρ₂ : K}
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    M.trace =
      (Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₁) : K) * ρ₁ +
        (Module.finrank K (Module.End.eigenspace M.mulVecLin ρ₂) : K) * ρ₂ := by
  rw [← trace_mulVecLin_eq]
  exact Module.End.trace_eq_of_sub_smul_one_mul_eq_zero
    (mulVecLin_sub_smul_one_mul_eq_zero h) hρ

/-- Over a field `K` of characteristic zero with a subfield `F`, if a square matrix `M` satisfies
`(M - ρ₁ • 1) * (M - ρ₂ • 1) = 0` with `ρ₁ ∉ F`, `ρ₂ ∈ F`, and `M.trace ∈ F`, then `M = ρ₂ • 1`.
This is the matrix form of `Module.End.eq_smul_one_of_sub_smul_one_mul_eq_zero`. -/
theorem eq_smul_one_of_sub_smul_one_mul_eq_zero
    {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] (F : Subfield K)
    {M : Matrix n n K} {ρ₁ ρ₂ : K} (hρ₁ : ρ₁ ∉ F) (hρ₂ : ρ₂ ∈ F) (htr : M.trace ∈ F)
    (h : (M - ρ₁ • 1) * (M - ρ₂ • 1) = 0) : M = ρ₂ • 1 := by
  have heq := Module.End.eq_smul_one_of_sub_smul_one_mul_eq_zero F hρ₁ hρ₂
    (by rwa [trace_mulVecLin_eq]) (mulVecLin_sub_smul_one_mul_eq_zero h)
  exact mulVecLin_injective (by simpa [mulVecLin_one, Module.End.one_eq_id] using heq)

section Eigenline

open Submodule

section CommSemiring

variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- A matrix maps the line of a vector `q` into the line of `M *ᵥ q`. -/
theorem mulVec_mem_span_singleton_mulVec (M : Matrix n n R) {p q : n → R} (h : p ∈ R ∙ q) :
    M *ᵥ p ∈ R ∙ (M *ᵥ q) := by
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 h
  rw [mulVec_smul]
  exact smul_mem _ t (mem_span_singleton_self _)

/-- Being an eigenvector depends only on the line spanned: if `M *ᵥ x` lies on the line of `x`
and `y` spans the same line as `x`, then `M *ᵥ y` lies on the line of `y`. -/
theorem mulVec_mem_span_singleton_of_span_singleton_eq {M : Matrix n n R} {x y : n → R}
    (hMx : M *ᵥ x ∈ R ∙ x) (hxy : R ∙ x = R ∙ y) : M *ᵥ y ∈ R ∙ y := by
  obtain ⟨c, hc⟩ := mem_span_singleton.1 hMx
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 (hxy ▸ mem_span_singleton_self y : y ∈ R ∙ x)
  exact mem_span_singleton.2 ⟨c, by rw [mulVec_smul, ← hc, smul_comm]⟩

variable [DecidableEq n]

/-- An invertible matrix `g` sends `x` onto the line of `g *ᵥ w` exactly when `x` lies on the
line of `w`. -/
theorem GeneralLinearGroup.mulVec_mem_span_singleton_mulVec_iff (g : GL n R) {x w : n → R} :
    (g : Matrix n n R) *ᵥ x ∈ R ∙ ((g : Matrix n n R) *ᵥ w) ↔ x ∈ R ∙ w := by
  refine ⟨fun h ↦ ?_, mulVec_mem_span_singleton_mulVec _⟩
  have := mulVec_mem_span_singleton_mulVec ((g⁻¹ : GL n R) : Matrix n n R) h
  rwa [inv_mulVec_mulVec, inv_mulVec_mulVec] at this

end CommSemiring

variable {K : Type*} [Field K]

/-- The eigenvectors of a `2 × 2` matrix `M` for one eigenvalue are proportional, provided `M`
moves the line of some vector `d`, that is, `M` is not scalar. -/
theorem mem_span_singleton_of_mulVec_eq_smul_fin_two {M : Matrix (Fin 2) (Fin 2) K}
    {d : Fin 2 → K} (hd : M *ᵥ d ∉ K ∙ d) {x y : Fin 2 → K} {c : K} (hx : x ≠ 0)
    (hMx : M *ᵥ x = c • x) (hMy : M *ᵥ y = c • y) : y ∈ K ∙ x := by
  refine mem_span_singleton_of_mulVec_eq_zero_fin_two (N := M - c • 1) (fun h ↦ hd ?_) hx
    (by simp [sub_mulVec, smul_mulVec, hMx]) (by simp [sub_mulVec, smul_mulVec, hMy])
  rw [sub_eq_zero.1 h, smul_mulVec, one_mulVec]
  exact smul_mem _ c (mem_span_singleton_self d)

/-- A `2 × 2` matrix `M` that moves the line of some vector `d` has at most two eigenlines: if
`u` and `v` are eigenvectors of `M` on different lines, every eigenvector `w` of `M` lies on the
line of `u` or on that of `v`. -/
theorem mem_span_singleton_or_mem_span_singleton_of_mulVec_mem_fin_two
    {M : Matrix (Fin 2) (Fin 2) K} {d : Fin 2 → K} (hd : M *ᵥ d ∉ K ∙ d) {u v w : Fin 2 → K}
    (hu : u ≠ 0) (hvu : v ∉ K ∙ u) (hMu : M *ᵥ u ∈ K ∙ u) (hMv : M *ᵥ v ∈ K ∙ v) (hw : w ≠ 0)
    (hMw : M *ᵥ w ∈ K ∙ w) : w ∈ K ∙ u ∨ w ∈ K ∙ v := by
  have hv : v ≠ 0 := by rintro rfl; exact hvu (zero_mem _)
  obtain ⟨α, hα⟩ := mem_span_singleton.1 hMu
  obtain ⟨β, hβ⟩ := mem_span_singleton.1 hMv
  obtain ⟨γ, hγ⟩ := mem_span_singleton.1 hMw
  by_cases hαγ : γ = α
  · exact Or.inl (mem_span_singleton_of_mulVec_eq_smul_fin_two hd hu hα.symm (hαγ ▸ hγ.symm))
  by_cases hβγ : γ = β
  · exact Or.inr (mem_span_singleton_of_mulVec_eq_smul_fin_two hd hv hβ.symm (hβγ ▸ hγ.symm))
  -- Three distinct eigenvalues are impossible: `α + γ` and `β + γ` both equal the trace.
  have hroot {c : K} {x : Fin 2 → K} (hx : x ≠ 0) (hc : c • x = M *ᵥ x) :
      c ^ 2 - M.trace * c + M.det = 0 :=
    exists_mulVec_eq_smul_iff_fin_two.1 ⟨x, hx, hc.symm⟩
  have hsum {c : K} (hc : c ^ 2 - M.trace * c + M.det = 0) (hcγ : γ ≠ c) : c + γ = M.trace :=
    mul_left_cancel₀ (sub_ne_zero.2 hcγ.symm) (by linear_combination hc - hroot hw hγ)
  have hαβ : α = β := by
    linear_combination hsum (hroot hu hα) hαγ - hsum (hroot hv hβ) hβγ
  exact absurd (mem_span_singleton_of_mulVec_eq_smul_fin_two hd hu hα.symm (hαβ ▸ hβ.symm)) hvu

end Eigenline

end Matrix
