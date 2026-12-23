/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RingOpNorm.SpectralProjection
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Eigensystems on finite-dimensional spectral summands

Let `E` be a spectral projection of an operator `u` for a spectral operator `C`
(`ContinuousLinearMap.IsSpectralProjection u C h E`) on a seminormed space over a nontrivially
normed field `K`, and suppose that the spectral summand `range E` is finite-dimensional and
nonzero. Every linear map intertwining `C` with itself preserves `range E`, so a pairwise
commuting family of such maps has a common eigenvector in `range E` as soon as its restrictions
to this summand are triangularizable, which is automatic over an algebraically closed field.
For the action of a commutative `K`-algebra the eigenvalues form a `K`-algebra homomorphism,
the system of eigenvalues of the summand.

The commuting maps need not be continuous, and the ambient space and the family may be infinite:
only the restrictions to the finite-dimensional summand enter. This is the common source of
eigensystems on Riesz summands at a zero of a Fredholm determinant and on Riesz–Coleman summands
for a polynomial factor of it, such as finite-slope summands.

## Main results

* `ContinuousLinearMap.IsSpectralProjection.exists_jointEigenvector`,
  `ContinuousLinearMap.IsSpectralProjection.exists_jointEigenvector_of_isAlgClosed`: a common
  eigenvector of a commuting family in the spectral summand.
* `ContinuousLinearMap.IsSpectralProjection.exists_eigenvalueHom`,
  `ContinuousLinearMap.IsSpectralProjection.exists_eigenvalueHom_of_isAlgClosed`: a system of
  eigenvalues, as a `K`-algebra homomorphism, for a commutative algebra action.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A4.
-/

public section

namespace ContinuousLinearMap.IsSpectralProjection

variable {K M : Type*} [NontriviallyNormedField K] [SeminormedAddCommGroup M] [Module K M]
  [IsBoundedSMul K M] {u C E : M →L[K] M} {h : ℕ}

/-- A pairwise commuting family of linear maps intertwining `C` with itself has a common
eigenvector in every nonzero finite-dimensional spectral summand for `C`, whenever its
restrictions to that summand are triangularizable. Continuity of the maps is not needed. -/
theorem exists_jointEigenvector (hE : IsSpectralProjection u C h E)
    [FiniteDimensional K E.range] (hE0 : E ≠ 0) {ι : Type*} (f : ι → Module.End K M)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hfC : ∀ i, Function.Semiconj (f i) C C)
    (htri : ∀ i, ⨆ μ, Module.End.maxGenEigenspace (R := K) (M := E.range)
      ((f i).restrict (hE.mapsTo_range_of_semiconj hE (f i) (hfC i))) μ = ⊤) :
    ∃ (χ : ι → K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ i, f i v = χ i • v := by
  have : Nontrivial E.range := Submodule.nontrivial_iff_ne_bot.mpr fun hz ↦
    hE0 (ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp hz))
  obtain ⟨χ, v, hv, heigen⟩ := TauCeti.exists_jointEigenvector_of_pairwise_commute
    (fun i ↦ (f i).restrict (hE.mapsTo_range_of_semiconj hE (f i) (hfC i)))
    (fun i j hij ↦ LinearMap.restrict_commute (hcomm hij) _ _) htri
  exact ⟨χ, v, Submodule.coe_eq_zero.not.mpr hv, v.property,
    fun i ↦ congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (heigen i))⟩

/-- Over an algebraically closed field, a pairwise commuting family of linear maps intertwining
`C` with itself has a common eigenvector in every nonzero finite-dimensional spectral summand
for `C`. -/
theorem exists_jointEigenvector_of_isAlgClosed [IsAlgClosed K]
    (hE : IsSpectralProjection u C h E) [FiniteDimensional K E.range] (hE0 : E ≠ 0)
    {ι : Type*} (f : ι → Module.End K M) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hfC : ∀ i, Function.Semiconj (f i) C C) :
    ∃ (χ : ι → K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ i, f i v = χ i • v :=
  hE.exists_jointEigenvector hE0 f hcomm hfC fun _ ↦ Module.End.iSup_maxGenEigenspace_eq_top _

/-- A commutative algebra acting by linear maps that intertwine `C` with itself has a system of
eigenvalues in every nonzero finite-dimensional spectral summand for `C` on which its action is
triangularizable. The system of eigenvalues is an algebra homomorphism, so it respects every
relation of the algebra, not only those of a chosen family of generators. -/
theorem exists_eigenvalueHom (hE : IsSpectralProjection u C h E) [FiniteDimensional K E.range]
    (hE0 : E ≠ 0) {A : Type*} [CommSemiring A] [Algebra K A]
    (ρ : A →ₐ[K] Module.End K M) (hρC : ∀ b, Function.Semiconj (ρ b) C C)
    (htri : ∀ b, ⨆ μ, Module.End.maxGenEigenspace (R := K) (M := E.range)
      ((ρ b).restrict (hE.mapsTo_range_of_semiconj hE (ρ b) (hρC b))) μ = ⊤) :
    ∃ (χ : A →ₐ[K] K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ b, ρ b v = χ b • v := by
  obtain ⟨χ, v, hv, hvr, heigen⟩ := hE.exists_jointEigenvector hE0 ρ
    (fun b c _ ↦ (Commute.all b c).map ρ) hρC htri
  refine ⟨ρ.eigenvalueHomOfJointEigenvector χ v hv
    (fun b ↦ Module.End.mem_eigenspace_iff.mpr (heigen b)), v, hv, hvr, fun b ↦ ?_⟩
  simpa only [AlgHom.eigenvalueHomOfJointEigenvector_apply] using heigen b

/-- Over an algebraically closed field, a commutative algebra acting by linear maps that
intertwine `C` with itself has a system of eigenvalues in every nonzero finite-dimensional
spectral summand for `C`. -/
theorem exists_eigenvalueHom_of_isAlgClosed [IsAlgClosed K]
    (hE : IsSpectralProjection u C h E) [FiniteDimensional K E.range] (hE0 : E ≠ 0)
    {A : Type*} [CommSemiring A] [Algebra K A] (ρ : A →ₐ[K] Module.End K M)
    (hρC : ∀ b, Function.Semiconj (ρ b) C C) :
    ∃ (χ : A →ₐ[K] K) (v : M), v ≠ 0 ∧ v ∈ E.range ∧ ∀ b, ρ b v = χ b • v :=
  hE.exists_eigenvalueHom hE0 ρ hρC fun _ ↦ Module.End.iSup_maxGenEigenspace_eq_top _

end ContinuousLinearMap.IsSpectralProjection
