/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszProjection.Intertwining
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.SpectralProjection.Eigensystem

/-!
# Eigensystems on finite Riesz summands

A pairwise commuting family of linear endomorphisms commuting with a row-compact operator
has a common eigenvector in every nonzero Riesz summand on which the family splits. Only
the restrictions to this finite-dimensional summand need be triangularizable. The ambient
space and the family may be infinite.
The commuting endomorphisms need not be continuous.

For an action of a commutative algebra, the eigenvalues form an algebra homomorphism.
Over an algebraically closed coefficient field the splitting hypothesis is automatic.
The results apply to any nonzero Riesz projection, without choosing the order of a
Fredholm zero, a basis, or generators for the commuting algebra.

These are the eigensystems of finite-dimensional spectral summands
(`ContinuousLinearMap.IsSpectralProjection.exists_jointEigenvector`,
`ContinuousLinearMap.IsSpectralProjection.exists_eigenvalueHom`), applied to a Riesz summand,
which is finite-dimensional because the Riesz projection of a row-compact operator is row compact.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A4.
-/

public section

open scoped ZeroAtInfty

namespace ContinuousLinearMap.IsRieszProjection

variable {I K : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {u E : C₀(I, K) →L[K] C₀(I, K)} {a : K} {h : ℕ}

/-- A commuting family has a common eigenvector in a nonzero Riesz summand whenever its
restrictions to that summand are triangularizable. The index type may be infinite or empty,
and continuity of the commuting maps is unnecessary. -/
theorem exists_jointEigenvector (hE : IsRieszProjection u a h E) (hu : u.IsRowCompact)
    (hE0 : E ≠ 0) {ι : Type*} (f : ι → Module.End K C₀(I, K))
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hfu : ∀ i, Function.Semiconj (f i) u u)
    (htri : ∀ i, ⨆ μ, Module.End.maxGenEigenspace (R := K) (M := E.range) ((f i).restrict
      (hE.toIsSpectralProjection.mapsTo_range_of_semiconj hE.toIsSpectralProjection
        (f i) ((hfu i).one_sub_smul a))) μ = ⊤) :
    ∃ (χ : ι → K) (v : C₀(I, K)), v ≠ 0 ∧ v ∈ E.range ∧
      ∀ i, f i v = χ i • v :=
  have := (hE.isRowCompact hu).finite_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem
  hE.toIsSpectralProjection.exists_jointEigenvector hE0 f hcomm
    (fun i ↦ (hfu i).one_sub_smul a) htri

/-- Over an algebraically closed field, a commuting family has a common eigenvector in
every nonzero Riesz summand of a row-compact operator. -/
theorem exists_jointEigenvector_of_isAlgClosed [IsAlgClosed K]
    (hE : IsRieszProjection u a h E) (hu : u.IsRowCompact) (hE0 : E ≠ 0)
    {ι : Type*} (f : ι → Module.End K C₀(I, K))
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hfu : ∀ i, Function.Semiconj (f i) u u) :
    ∃ (χ : ι → K) (v : C₀(I, K)), v ≠ 0 ∧ v ∈ E.range ∧
      ∀ i, f i v = χ i • v :=
  have := (hE.isRowCompact hu).finite_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem
  hE.toIsSpectralProjection.exists_jointEigenvector_of_isAlgClosed hE0 f hcomm
    fun i ↦ (hfu i).one_sub_smul a

/-- A commutative algebra acting by endomorphisms commuting with `u` has an eigensystem
in every nonzero Riesz summand on which its action splits. The eigensystem is an algebra
homomorphism, so it preserves all algebra relations, not just a chosen list of generators. -/
theorem exists_eigenvalueHom (hE : IsRieszProjection u a h E) (hu : u.IsRowCompact)
    (hE0 : E ≠ 0) {A : Type*} [CommSemiring A] [Algebra K A]
    (ρ : A →ₐ[K] Module.End K C₀(I, K))
    (hρu : ∀ b, Function.Semiconj (ρ b) u u)
    (htri : ∀ b, ⨆ μ, Module.End.maxGenEigenspace (R := K) (M := E.range) ((ρ b).restrict
      (hE.toIsSpectralProjection.mapsTo_range_of_semiconj hE.toIsSpectralProjection
        (ρ b) ((hρu b).one_sub_smul a))) μ = ⊤) :
    ∃ (χ : A →ₐ[K] K) (v : C₀(I, K)), v ≠ 0 ∧ v ∈ E.range ∧
      ∀ b, ρ b v = χ b • v :=
  have := (hE.isRowCompact hu).finite_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem
  hE.toIsSpectralProjection.exists_eigenvalueHom hE0 ρ (fun b ↦ (hρu b).one_sub_smul a) htri

/-- Over an algebraically closed coefficient field, every commutative algebra action
commuting with a row-compact operator has a scalar eigensystem in each nonzero
Riesz summand. -/
theorem exists_eigenvalueHom_of_isAlgClosed [IsAlgClosed K]
    (hE : IsRieszProjection u a h E) (hu : u.IsRowCompact) (hE0 : E ≠ 0)
    {A : Type*} [CommSemiring A] [Algebra K A] (ρ : A →ₐ[K] Module.End K C₀(I, K))
    (hρu : ∀ b, Function.Semiconj (ρ b) u u) :
    ∃ (χ : A →ₐ[K] K) (v : C₀(I, K)), v ≠ 0 ∧ v ∈ E.range ∧
      ∀ b, ρ b v = χ b • v :=
  have := (hE.isRowCompact hu).finite_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem
  hE.toIsSpectralProjection.exists_eigenvalueHom_of_isAlgClosed hE0 ρ
    fun b ↦ (hρu b).one_sub_smul a

end ContinuousLinearMap.IsRieszProjection
