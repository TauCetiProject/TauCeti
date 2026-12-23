/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.PrModule
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.SpectralProjection.Eigensystem
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Eigensystems on Riesz–Coleman summands

Let `E` be a Riesz–Coleman projection of an operator `u` for a polynomial `Q`
(`ContinuousLinearMap.IsRieszColemanProjection u Q E`), so that `range E = ker Q*(u)` is a
`u`-stable summand with a `u`-stable complement, `Q*` being the reversed polynomial. This file
describes the eigenvectors and the systems of eigenvalues carried by this summand.

* An eigenvector of `u` in `range E` with eigenvalue `μ` is annihilated by `Q*(μ)`, and `μ ≠ 0`
  when the leading coefficient of `Q` is a unit. Over a field this says that `μ⁻¹` is a root of
  `Q`. When `Q` is a polynomial factor of the Fredholm determinant `det (1 - T u)`, for instance
  the finite-slope factor at a cutoff, the eigenvalues of `u` on the summand are therefore inverses
  of zeros of this factor.
* Over a complete ultrametric field, the Riesz–Coleman summand of a `(Pr)`-compact operator is
  finite-dimensional when `Q ≠ 0`. A pairwise commuting family of linear maps commuting with `u`
  therefore has a common eigenvector in every nonzero such summand on which it is
  triangularizable, and a commutative algebra acting by such maps has a system of eigenvalues
  there, given by an algebra homomorphism. Over an algebraically closed field the
  triangularizability hypothesis is automatic. The commuting maps need not be continuous.

These are the systems of eigenvalues of a commutative algebra of operators commuting with a
compact operator, on its finite-slope summands, in Coleman's theory of families of eigenforms.

## Main results

* `ContinuousLinearMap.IsRieszColemanProjection.eval_reverse_smul_eq_zero`,
  `ContinuousLinearMap.IsRieszColemanProjection.ne_zero_of_apply_eq_smul`,
  `ContinuousLinearMap.IsRieszColemanProjection.eval_reverse_eq_zero`,
  `ContinuousLinearMap.IsRieszColemanProjection.eval_inv_eq_zero`: eigenvalues of `u` on
  the Riesz–Coleman summand are inverses of roots of `Q`.
* `ContinuousLinearMap.IsRieszColemanProjection.exists_jointEigenvector`,
  `ContinuousLinearMap.IsRieszColemanProjection.exists_jointEigenvector_of_isAlgClosed`: a common
  eigenvector of a commuting family in a nonzero Riesz–Coleman summand of a `(Pr)`-compact
  operator.
* `ContinuousLinearMap.IsRieszColemanProjection.exists_eigenvalueHom`,
  `ContinuousLinearMap.IsRieszColemanProjection.exists_eigenvalueHom_of_isAlgClosed`: a system of
  eigenvalues of a commutative algebra action there.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A4.
-/

public section

open Polynomial

namespace ContinuousLinearMap.IsRieszColemanProjection

section Ring

variable {R M : Type*} [SeminormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]
  {u E : M →L[R] M} {Q : R[X]} {v : M} {μ : R}

/-- A vector of the Riesz–Coleman summand on which `u` acts by the scalar `μ` is annihilated by
`Q*(μ)`, the value at `μ` of the reversed polynomial. -/
theorem eval_reverse_smul_eq_zero (hE : IsRieszColemanProjection u Q E) (hv : v ∈ E.range)
    (huv : u v = μ • v) : Q.reverse.eval μ • v = 0 := by
  have hker : v ∈ LinearMap.ker (aeval u Q.reverse : M →L[R] M).toLinearMap :=
    hE.toIsSpectralProjection.range_eq_ker_spectral ▸ hv
  rw [LinearMap.mem_ker, toLinearMap_aeval,
    Module.End.aeval_apply_of_mem_apply_eq_smul (f := (u : Module.End R M)) huv] at hker
  exact hker

/-- When the leading coefficient of `Q` is a unit, every eigenvalue of `u` at a nonzero vector of
the Riesz–Coleman summand is nonzero: `Q*(0)` is the leading coefficient of `Q`. -/
theorem ne_zero_of_apply_eq_smul (hE : IsRieszColemanProjection u Q E)
    (hQ : IsUnit Q.leadingCoeff) (hv : v ∈ E.range) (hv0 : v ≠ 0) (huv : u v = μ • v) :
    μ ≠ 0 := by
  rintro rfl
  have h := hE.eval_reverse_smul_eq_zero hv huv
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.smul_eq_zero] at h
  exact hv0 h

/-- Over a domain, acting on a torsion-free module, an eigenvalue `μ` of `u` at a nonzero vector
of the Riesz–Coleman summand is a root of the reversed polynomial `Q*`. -/
theorem eval_reverse_eq_zero [IsDomain R] [Module.IsTorsionFree R M]
    (hE : IsRieszColemanProjection u Q E) (hv : v ∈ E.range) (hv0 : v ≠ 0)
    (huv : u v = μ • v) : Q.reverse.eval μ = 0 :=
  (smul_eq_zero.mp (hE.eval_reverse_smul_eq_zero hv huv)).resolve_right hv0

end Ring

section Field

variable {K M : Type*} [NontriviallyNormedField K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  {u E : M →L[K] M} {Q : K[X]} {v : M} {μ : K}

/-- Over a field, the inverse of an eigenvalue `μ` of `u` at a nonzero vector of the
Riesz–Coleman summand is a root of `Q`. For `Q ≠ 0` the eigenvalue is nonzero
(`ContinuousLinearMap.IsRieszColemanProjection.ne_zero_of_apply_eq_smul`); for `Q = 0` the
statement holds because every point is a root of `Q`. -/
theorem eval_inv_eq_zero (hE : IsRieszColemanProjection u Q E) (hv : v ∈ E.range)
    (hv0 : v ≠ 0) (huv : u v = μ • v) : Q.eval μ⁻¹ = 0 := by
  have h := hE.eval_reverse_eq_zero hv hv0 huv
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, leadingCoeff_eq_zero] at h
    simp [h]
  · simpa only [inv_inv, eval₂_id] using
      (eval₂_inv_reverse_eq_zero_iff Q (RingHom.id K) (inv_ne_zero hμ)).mp
        (by simpa only [inv_inv, eval₂_id] using h)

end Field

section PrCompact

variable {K M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  {u E : M →L[K] M} {Q : K[X]}

/-- A pairwise commuting family of linear maps commuting with a `(Pr)`-compact operator `u` has
a common eigenvector in every nonzero Riesz–Coleman summand of `u` for a polynomial `Q ≠ 0`,
whenever its restrictions to that summand are triangularizable. Continuity of the maps is not
needed, and the family may be infinite. -/
theorem exists_jointEigenvector (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : Q ≠ 0) (hE0 : E ≠ 0) {ι : Type*} (f : ι → Module.End K M)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hfu : ∀ i, Function.Semiconj (f i) u u)
    (htri : ∀ i, ⨆ μ, Module.End.maxGenEigenspace (R := K) (M := E.range) ((f i).restrict
      (hE.toIsSpectralProjection.mapsTo_range_of_semiconj hE.toIsSpectralProjection
        (f i) ((hfu i).aeval Q.reverse))) μ = ⊤) :
    ∃ (χ : ι → K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ i, f i v = χ i • v :=
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  hE.toIsSpectralProjection.exists_jointEigenvector hE0 f hcomm
    (fun i ↦ (hfu i).aeval Q.reverse) htri

/-- Over an algebraically closed complete ultrametric field, a pairwise commuting family of linear
maps commuting with a `(Pr)`-compact operator `u` has a common eigenvector in every nonzero
Riesz–Coleman summand of `u` for a polynomial `Q ≠ 0`. -/
theorem exists_jointEigenvector_of_isAlgClosed [IsAlgClosed K]
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0) (hE0 : E ≠ 0)
    {ι : Type*} (f : ι → Module.End K M) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hfu : ∀ i, Function.Semiconj (f i) u u) :
    ∃ (χ : ι → K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ i, f i v = χ i • v :=
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  hE.toIsSpectralProjection.exists_jointEigenvector_of_isAlgClosed hE0 f hcomm
    fun i ↦ (hfu i).aeval Q.reverse

/-- A commutative algebra acting by linear maps commuting with a `(Pr)`-compact operator `u` has a
system of eigenvalues, given by an algebra homomorphism, in every nonzero Riesz–Coleman summand of
`u` for a polynomial `Q ≠ 0` on which its action is triangularizable. -/
theorem exists_eigenvalueHom (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : Q ≠ 0) (hE0 : E ≠ 0) {A : Type*} [CommSemiring A] [Algebra K A]
    (ρ : A →ₐ[K] Module.End K M) (hρu : ∀ b, Function.Semiconj (ρ b) u u)
    (htri : ∀ b, ⨆ μ, Module.End.maxGenEigenspace (R := K) (M := E.range) ((ρ b).restrict
      (hE.toIsSpectralProjection.mapsTo_range_of_semiconj hE.toIsSpectralProjection
        (ρ b) ((hρu b).aeval Q.reverse))) μ = ⊤) :
    ∃ (χ : A →ₐ[K] K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ b, ρ b v = χ b • v :=
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  hE.toIsSpectralProjection.exists_eigenvalueHom hE0 ρ (fun b ↦ (hρu b).aeval Q.reverse) htri

/-- Over an algebraically closed complete ultrametric field, a commutative algebra acting by
linear maps commuting with a `(Pr)`-compact operator `u` has a system of eigenvalues, given by an
algebra homomorphism, in every nonzero Riesz–Coleman summand of `u` for a polynomial `Q ≠ 0`. -/
theorem exists_eigenvalueHom_of_isAlgClosed [IsAlgClosed K]
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0) (hE0 : E ≠ 0)
    {A : Type*} [CommSemiring A] [Algebra K A] (ρ : A →ₐ[K] Module.End K M)
    (hρu : ∀ b, Function.Semiconj (ρ b) u u) :
    ∃ (χ : A →ₐ[K] K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ b, ρ b v = χ b • v :=
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  hE.toIsSpectralProjection.exists_eigenvalueHom_of_isAlgClosed hE0 ρ
    fun b ↦ (hρu b).aeval Q.reverse

end PrCompact

end ContinuousLinearMap.IsRieszColemanProjection
