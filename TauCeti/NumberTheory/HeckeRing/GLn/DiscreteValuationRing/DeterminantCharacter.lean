/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.LinearCharacter
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.GaussianBinomial

/-!
# The Hecke polynomial of `μ ∘ det` on `GL_n`

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `π` and residue field with
`q` elements, and let `μ : Kˣ →* Aˣ` be a character such that `μ ∘ det` is trivial on `GL_n(R)`. For
`n ≥ 1` this says that `μ` is trivial on `Rˣ` (`HeckeRing.GLn.integralGL_le_ker_comp_det_iff`). The
spherical Hecke algebra acts on the line of `μ ∘ det` by a character `θ`, and the double coset of
`η_j = diag(π^{(j)}, 1^{(n - j)})` consists of `[n, j]_q` left cosets, on each of which `μ ∘ det` is
`μ(π)^j`. So `θ (1_{K η_j K}) = μ(π)^j [n, j]_q`, and the Hecke polynomial of `θ` is

  `∏_{i < n} (X - μ(π) q^i)`

by the `q`-binomial theorem. For `μ = 1` these are the parameters of the trivial representation.

## Main results

* `Representation.HasSphericalCharacter.apply_indicatorDoubleCoset_minusculeDiag_det`: the
  eigenvalues of the operators `[K η_j K]`.
* `Representation.HasSphericalCharacter.glnHeckePolynomial_det`: the Hecke polynomial.

The same computation for a vector on which the unitary group of a CM field acts at a split place
through a determinant character is
`Representation.hasSplitHeckePolynomialAt_of_det_character`.
-/

public section

open HeckeRing.GLn IsLocalRing Matrix Polynomial TauCeti Subgroup.HeckeFunctionAlgebra

namespace Representation.HasSphericalCharacter

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ} {n : ℕ}

section CommSemiring

variable {A : Type*} [CommSemiring A] {μ : Kˣ →* Aˣ}
  {θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra A →ₐ[A] A}

/-- **The eigenvalues of the minuscule Hecke operators on `μ ∘ det`.** The double coset of
`diag(π^{(j)}, 1^{(n - j)})` acts by `μ(π)^j [n, j]_q`. -/
theorem apply_indicatorDoubleCoset_minusculeDiag_det
    (hμ : integralGL R K (Fin n) ≤ (μ.comp GeneralLinearGroup.det).ker)
    (h : (ofLinearCharacter (μ.comp GeneralLinearGroup.det)).HasSphericalCharacter _ θ)
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) :
    θ (indicatorDoubleCoset _ A (minusculeDiag π n j)) =
      μ π ^ j * gaussianBinomial (Nat.card (ResidueField R) : A) n j := by
  have hdet : GeneralLinearGroup.det (minusculeDiag π n j) = π ^ j :=
    Units.ext (by simp [hj])
  have hdeg := degree_minusculeCoset (n := n) hϖ hπ hj
  rw [minusculeCoset_def, HeckeCoset.degree_mk] at hdeg
  rw [h.apply_indicatorDoubleCoset_ofLinearCharacter hμ, hdeg, MonoidHom.comp_apply, hdet, map_pow,
    Units.val_pow_eq_pow_val, mul_comm]
  exact congrArg _ (map_gaussianBinomial (Nat.castRingHom A) _ _ _)

end CommSemiring

section CommRing

variable {A : Type*} [CommRing A] {μ : Kˣ →* Aˣ}
  {θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra A →ₐ[A] A}

/-- **The Hecke polynomial of `μ ∘ det`** is `∏_{i < n} (X - μ(π) q^i)`. -/
theorem glnHeckePolynomial_det
    (hμ : integralGL R K (Fin n) ≤ (μ.comp GeneralLinearGroup.det).ker)
    (h : (ofLinearCharacter (μ.comp GeneralLinearGroup.det)).HasSphericalCharacter _ θ)
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    glnHeckePolynomial n (Nat.card (ResidueField R) : A)
        (fun j ↦ θ (indicatorDoubleCoset _ A (minusculeDiag π n j))) =
      ∏ i ∈ Finset.range n, (X - C (μ π * (Nat.card (ResidueField R) : A) ^ i)) := by
  rw [← glnHeckePolynomial_gaussianBinomial]
  congr 1
  exact funext fun j ↦ h.apply_indicatorDoubleCoset_minusculeDiag_det hμ hϖ hπ j.is_le

end CommRing

end Representation.HasSphericalCharacter
