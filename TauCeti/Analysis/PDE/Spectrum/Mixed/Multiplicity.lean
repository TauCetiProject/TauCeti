/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace

/-!
# The multiplicities of the mixed eigenvalues

Let `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` have a symmetric energy form `a(u, v)` that is coercive on
`H¹_Γ(Ω)` after the shift by `ω`, on a nonempty domain `Ω` with the Rellich property, for `Γ`
missing `Ω`. The min–max values `λ₀(Γ) ≤ λ₁(Γ) ≤ ⋯` (`TauCeti.PDE.mixedEigenvalue`) are the mixed
eigenvalues **counted with multiplicity**: the multiplicity of a mixed eigenvalue `κ`, the dimension
of the eigenspace of the solution operator `S = (A + ω)⁻¹` of the shifted problem for its eigenvalue
`(κ + ω)⁻¹`, is the number of indices `k` with `λₖ(Γ) = κ`
(`TauCeti.PDE.finrank_eigenspace_mixedSolutionOperator`). It is finite: only finitely many `λₖ(Γ)`
equal `κ`, since `λₖ(Γ) → ∞` (`TauCeti.PDE.finite_setOf_mixedEigenvalue_eq`), and the eigenspace is
finite-dimensional because `S` is compact (`TauCeti.PDE.isCompactOperator_mixedSolutionOperator`
and `IsCompactOperator.finiteDimensional_eigenspace`). A real `κ` that is not a mixed eigenvalue
has multiplicity `0` and occurs in no `λₖ(Γ)`.

The eigenvalues of `S` are the `(κ + ω)⁻¹`, so this counts every eigenvalue of `S`. For `-Δ` on a
nonempty bounded Lipschitz domain, where the Rellich property holds, the solution operator is
`(-Δ_Γ + 1)⁻¹`
(`TauCeti.PDE.finrank_eigenspace_mixedSolutionOperator_laplacian_of_isLipschitzDomain`).
For `κ = 0` and `Γ = ∅` its eigenspace for `1` is the kernel of the Neumann Laplacian
(`TauCeti.PDE.eigenspace_mixedSolutionOperator_laplacian_one`), whose dimension is the number of
components of `Ω`, matching the count of the zero Neumann eigenvalues of
`TauCeti.PDE.mixedEigenvalue_laplacian_empty_eq_zero_iff`.

## The argument

In the eigenbasis `(eₖ)` of `TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue`, `S` is diagonal,
`S eₖ = (λₖ(Γ) + ω)⁻¹ eₖ`. The eigenspace of an operator diagonal in a Hilbert basis is spanned by
the basis vectors of that eigenvalue, and its dimension is their number
(`HilbertBasis.finrank_eigenspace_eq_ncard`), and `(λₖ(Γ) + ω)⁻¹ = (κ + ω)⁻¹` exactly when
`λₖ(Γ) = κ`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 9.31 and its proof (the Dirichlet eigenvalues counted with multiplicity, each of finite
  multiplicity; the proof carries over to `H¹_Γ(Ω)`).
-/

public section

namespace TauCeti

namespace PDE

open Filter MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

section Rellich

variable [Nonempty ι] {omega : ℝ}
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hB : IsCoercive (mixedForm hcoeff Γ omega)) (hΓ : Disjoint Γ Omega)
  (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
  (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
  (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
include hB hΓ hsymm hK hOmega

/-- **Each value occurs finitely often among the mixed eigenvalues**: under the Rellich property,
for a symmetric energy form coercive on `H¹_Γ(Ω)` after a shift and `Γ` missing `Ω`, only finitely
many `λₖ(Γ)` equal a given `κ`, since `λₖ(Γ) → ∞`. -/
theorem finite_setOf_mixedEigenvalue_eq (kappa : ℝ) :
    {k | mixedEigenvalue mu Omega Γ a b c k = kappa}.Finite := by
  have h := (tendsto_mixedEigenvalue_atTop hcoeff hB hΓ hsymm hK hOmega).eventually_ne_atTop kappa
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  simpa only [not_not] using h

/-- The mixed solution operator is diagonal in the eigenbasis of the mixed eigenvalues, with the
entries `(λₖ(Γ) + ω)⁻¹`. -/
private theorem exists_hilbertBasis_mixedSolutionOperator_apply_eq_smul :
    ∃ basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega)), ∀ k,
      mixedSolutionOperator hcoeff Γ hB (basis k) =
        (mixedEigenvalue mu Omega Γ a b c k + omega)⁻¹ • basis k := by
  obtain ⟨basis, -, -, -, hS⟩ := exists_hilbertBasis_mixedEigenvalue hcoeff hB hΓ hsymm hK hOmega
  refine ⟨basis, fun k ↦ (hS (basis k)).unique (hasSum_single k fun j hj ↦ ?_) |>.trans ?_⟩
  · rw [basis.repr_apply_apply, basis.orthonormal.inner_eq_zero hj, zero_smul, smul_zero]
  · rw [basis.repr_apply_apply, real_inner_self_eq_norm_sq, basis.orthonormal.norm_eq_one,
      one_pow, one_smul]

/-- **The multiplicity of a mixed eigenvalue is the number of times it occurs in the min–max
sequence.** Under the Rellich property, for a symmetric energy form coercive on `H¹_Γ(Ω)` after
the shift by `ω` and `Γ` missing `Ω`, the eigenspace of the mixed solution operator `(A + ω)⁻¹`
for the eigenvalue `(κ + ω)⁻¹` has dimension the number of `k` with `λₖ(Γ) = κ`. So
`λ₀(Γ) ≤ λ₁(Γ) ≤ ⋯` lists every mixed eigenvalue exactly as often as its multiplicity. -/
theorem finrank_eigenspace_mixedSolutionOperator (kappa : ℝ) :
    finrank ℝ (End.eigenspace (mixedSolutionOperator hcoeff Γ hB :
        Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) (kappa + omega)⁻¹) =
      {k | mixedEigenvalue mu Omega Γ a b c k = kappa}.ncard := by
  obtain ⟨basis, hS⟩ :=
    exists_hilbertBasis_mixedSolutionOperator_apply_eq_smul hcoeff hB hΓ hsymm hK hOmega
  simp only [basis.finrank_eigenspace_eq_ncard hS, inv_inj, add_left_inj]

end Rellich

/-! ### The mixed Laplacian on a bounded Lipschitz domain -/

variable [DecidableEq ι] [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The multiplicities of the mixed eigenvalues of `-Δ` on a bounded Lipschitz domain.** On a
nonempty bounded Lipschitz domain and for `Γ` missing `Ω`, the eigenspace of `(-Δ_Γ + 1)⁻¹` for the
eigenvalue `(κ + 1)⁻¹` has dimension the number of `k` with `λₖ(Γ) = κ`. -/
theorem finrank_eigenspace_mixedSolutionOperator_laplacian_of_isLipschitzDomain
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (hΓ : Disjoint Γ Omega) (kappa : ℝ) :
    finrank ℝ (End.eigenspace (mixedSolutionOperator
        (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ
        isCoercive_mixedForm_laplacian_one :
          Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) (kappa + 1)⁻¹) =
      {k | mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = kappa}.ncard :=
  finrank_eigenspace_mixedSolutionOperator _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _)
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb) hOmega kappa

end PDE

end TauCeti
