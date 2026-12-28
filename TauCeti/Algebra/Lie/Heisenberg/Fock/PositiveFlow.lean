/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation

/-!
# Exponential actions of finite positive Fock currents

A finitely supported positive current acts on the Fock space by translating each
creation generator by its scalar contraction with the current. These algebra automorphisms
compose under current addition and parameter addition. Over a rational algebra the action
is the finite Taylor exponential of the combined annihilation derivation. No basis, finite
rank, symmetry or nondegeneracy is assumed.

This is the finite-current algebraic action underlying the positive exponential in the
lattice charge field of E. Frenkel, arXiv:math/0007054v4, §3.3, printed page 875-13.
The action is exp(+rD), where D is the sum of c(j) acting by positive mode j+1.
The factor j+1 comes from the positive mode acting on a creation generator. For a
finite set S of positive modes and an invertible parameter z, Frenkel's positive
factor has coefficients −λ z⁻ⁿ/n. If each n in S is invertible in R, choose
c(n−1) = −(λ z⁻ⁿ/n) • h for n in S and zero otherwise. Then
`positiveCurrentFlow B c 1` translates the mode-n generator by −λ z⁻ⁿ B(h, ·);
at z=1 the shift is −λ B(h, ·). This describes each finite truncation of the
rank-one source factor; its coefficients are supplied by the caller.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The contraction form of a finite positive current: on a generator `v` it has value
`Σ j, (j+1) B(c j, v j)`. Its directional derivative is the combined annihilation derivation. -/
def positiveCurrentContraction (B : LinearMap.BilinForm R H) :
    (ℕ →₀ H) →ₗ[R] (ℕ →₀ H) →ₗ[R] R :=
  Finsupp.lsum R fun j => ((j : R) + 1) •
    (LinearMap.lcomp R R (FunLike.evalLinearMap R (ℕ →₀ H) j)).comp B

/-- The contraction form evaluates by summing the positive-mode scalar contractions. -/
@[simp]
theorem positiveCurrentContraction_apply (B : LinearMap.BilinForm R H)
    (c v : ℕ →₀ H) :
    positiveCurrentContraction B c v = c.sum (fun j h => ((j : R) + 1) * B h (v j)) := by
  simp [positiveCurrentContraction, Finsupp.sum]

/-- The combined annihilation derivation is the directional derivative of the contraction form. -/
theorem pderiv_positiveCurrentContraction (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) :
    SymmetricAlgebra.pderiv (positiveCurrentContraction B c) =
      c.sum (fun j h => annihilation B j h) := by
  apply SymmetricAlgebra.derivation_ext
  intro v
  simp [Finsupp.sum, annihilation_ι]

/-- Translate each creation generator by
`ι v ↦ ι v + r · Σ j, (j+1) B(c j, v j)`.
Over a rational algebra this is `exp(r D)`, where `D` is the sum of the positive modes
`c(j)(j+1)`; see `positiveCurrentFlow_apply_eq_sum` for the finite Taylor formula. -/
def positiveCurrentFlow (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) (r : R) :
    HeisenbergFockSpace R H ≃ₐ[R] HeisenbergFockSpace R H :=
  SymmetricAlgebra.translation (r • positiveCurrentContraction B c)

/-- The positive-current action is translation by its scaled contraction form. -/
theorem positiveCurrentFlow_eq_translation (B : LinearMap.BilinForm R H)
    (c : ℕ →₀ H) (r : R) :
    positiveCurrentFlow B c r = SymmetricAlgebra.translation (r • positiveCurrentContraction B c) :=
  (rfl)

/-- A finite positive-current action translates a creation generator by its contraction. -/
@[simp]
theorem positiveCurrentFlow_ι (B : LinearMap.BilinForm R H) (c : ℕ →₀ H)
    (r : R) (v : ℕ →₀ H) :
    positiveCurrentFlow B c r (SymmetricAlgebra.ι R (ℕ →₀ H) v) =
      SymmetricAlgebra.ι R (ℕ →₀ H) v +
        algebraMap R (HeisenbergFockSpace R H)
          (r * c.sum (fun j h => ((j : R) + 1) * B h (v j))) := by
  simp [positiveCurrentFlow]

/-- Adding finite positive currents composes their actions on all Fock states. -/
theorem positiveCurrentFlow_add_left (B : LinearMap.BilinForm R H) (c d : ℕ →₀ H) (r : R) :
    positiveCurrentFlow B (c + d) r =
      (positiveCurrentFlow B c r).trans (positiveCurrentFlow B d r) := by
  simp [positiveCurrentFlow, smul_add]

/-- The inverse current action has the negative parameter. -/
@[simp]
theorem positiveCurrentFlow_symm (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) (r : R) :
    (positiveCurrentFlow B c r).symm = positiveCurrentFlow B c (-r) := by
  exact (SymmetricAlgebra.translation_symm (r • positiveCurrentContraction B c)).trans
    (congrArg SymmetricAlgebra.translation (neg_smul r (positiveCurrentContraction B c)).symm)

/-- The zero current acts as the identity. -/
@[simp]
theorem positiveCurrentFlow_zero_left (B : LinearMap.BilinForm R H) (r : R) :
    positiveCurrentFlow B 0 r = AlgEquiv.refl := by
  simp [positiveCurrentFlow]

/-- The zero parameter acts as the identity. -/
@[simp]
theorem positiveCurrentFlow_zero_right (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) :
    positiveCurrentFlow B c 0 = AlgEquiv.refl := by
  simp [positiveCurrentFlow]

/-- Adding parameters composes the actions of a fixed current. -/
theorem positiveCurrentFlow_add_right (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) (r s : R) :
    positiveCurrentFlow B c (r + s) =
      (positiveCurrentFlow B c r).trans (positiveCurrentFlow B c s) := by
  simp [positiveCurrentFlow, add_smul]

/-- The parameter can be absorbed into the current. -/
theorem positiveCurrentFlow_smul (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) (r : R) :
    positiveCurrentFlow B (r • c) 1 = positiveCurrentFlow B c r := by
  simp [positiveCurrentFlow]

/-- Over a rational algebra, any killing iterate gives the finite Taylor formula for the
positive-current action. Its coefficients lie in `R`, so the statement needs no rational
scalar-action instance on the Fock space. -/
theorem positiveCurrentFlow_apply_eq_sum [Algebra ℚ R]
    (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) (r : R)
    {p : HeisenbergFockSpace R H} {n : ℕ}
    (hn : (c.sum (fun j h => annihilation B j h) :
      Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H))^[n] p = 0) :
    positiveCurrentFlow B c r p =
      ∑ i ∈ Finset.range n, (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * r ^ i) •
        (c.sum (fun j h => annihilation B j h) :
          Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H))^[i] p := by
  simpa only [positiveCurrentFlow, pderiv_positiveCurrentContraction] using
    SymmetricAlgebra.translation_apply_eq_sum (positiveCurrentContraction B c) r
      (by simpa only [pderiv_positiveCurrentContraction] using hn)

end TauCeti.HeisenbergFockSpace
