/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CHTGroup
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.CharP.OrderOf
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Eigenspace.RootProjection
import TauCeti.LinearAlgebra.Matrix.Charpoly.RootLifting
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CHTGroup.Charpoly
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Image elements for pairs of polarized Galois representations

Let `F` be a CM field with totally real subfield `F⁺`, and let `r₀` and `r₁` be polarized
representations of `G_{F⁺}` of even and odd rank, that is, continuous homomorphisms to the groups
`𝒢_{n₀}(A)` and `𝒢_{n₁}(A)` of Clozel, Harris and Taylor (`TauCeti.CHTGroup`) whose composites with
the projection to the component group `ℤ/2` are both the quadratic character of `F/F⁺`. In their
work on the Beilinson–Bloch–Kato conjecture for Rankin–Selberg motives, Liu, Tian, Xiao, Zhang and
Zhu use auxiliary inert places of `F⁺` at which the Frobenius of `F` fixes a line in each of `r₀`,
`r₁` and `r₀ ⊗ r₁`. For representations unramified outside finitely many places over a finite
coefficient ring `A`, whose images are finite, the Chebotarev density theorem provides such places
as soon as the image of `(r₀, r₁, ε)`, with `ε` the cyclotomic character with values in `Aˣ`,
contains a suitable element `(γ₀, γ₁, ξ)`: an element whose components in `ℤ/2` are nontrivial is
the image of Frobenius elements at places inert in `F`. This file defines the condition on that
element and lifts it from the residue field to all infinitesimal thickenings. It treats only the
algebra: no continuity or condition on the component characters is assumed below, and the Chebotarev
step is not part of this file.

For `γ` in `𝒢_n(A)` let `h_γ` be the component of `γ²` in `GL_n(A)`
(`TauCeti.CHTGroup.squareGL`). The triple `(γ₀, γ₁, ξ)` is a *Rankin–Selberg witness* for `ℓ`
(`TauCeti.IsRankinSelbergWitness`) if

* `ξ² - 1` is a unit;
* `γ₀` and `γ₁` lie outside the identity component and have order prime to `ℓ`;
* `1` is a simple root of the characteristic polynomials of `h_{γ₀}`, `h_{γ₁}` and
  `h_{γ₀} ⊗ h_{γ₁}`;
* the characteristic polynomial of `h_{γ₀}` takes a unit value at `-1`, and that of `h_{γ₁}` takes
  a unit value at `-ξ`.

Here a simple root `a` of `P` over a commutative ring is a root at which `P'` is a unit. Over a
field the last two conditions say that `1` is an eigenvalue of algebraic multiplicity one of the
three matrices, that `-1` is not an eigenvalue of `h_{γ₀}`, and that `-ξ` is not one of `h_{γ₁}`
(`TauCeti.isRankinSelbergWitness_iff_of_field`).

The predicate does not depend on the choice of bases, of the scaling of the lattices or of the
polarizations, which change `γ₀` and `γ₁` by conjugation
(`TauCeti.isRankinSelbergWitness_conj_iff`), and it is stable under change of coefficients
(`TauCeti.IsRankinSelbergWitness.map`). Over a local ring, the fixed spaces of `h_{γ₀}`, `h_{γ₁}`
and `h_{γ₀} ⊗ h_{γ₁}` are free of rank one.

The main result is that a witness modulo the maximal ideal lifts. Let `ℓ` be nilpotent in `A`, and
let `A → B` be a homomorphism that reflects units and whose kernel consists of nilpotent elements,
such as the reduction of an Artinian local ring to its residue field. If the image of `(γ₀, γ₁, ξ)`
over `B` is a witness and the image of `ξ` has order prime to `ℓ`, then some power of `(γ₀, γ₁, ξ)`
is a witness over `A` with the same image over `B`
(`TauCeti.IsRankinSelbergWitness.exists_pow_of_map_of_coprime_orderOf`). Indeed the kernel of
reduction is an `ℓ`-group, so a suitable power removes the part of `ℓ`-power order; and a root `1`
of the characteristic polynomial of a matrix of order prime to `ℓ` does not move. When `B` is a
field of characteristic `ℓ` all of whose units have finite order, such as a finite field, the
conditions on units and on the order of `ξ` are automatic
(`TauCeti.IsRankinSelbergWitness.exists_pow_of_map`). Applied to the values of `(r₀, r₁, χ)` for
representations over a local ring `𝒪`, this produces a witness in the image modulo every power of
the maximal ideal (`TauCeti.IsRankinSelbergWitness.exists_pow_quotient_pow`).

## Main definitions

* `TauCeti.IsRankinSelbergWitness ℓ γ₀ γ₁ ξ`: the condition on `(γ₀, γ₁, ξ)` above.

## Main results

* `TauCeti.isRankinSelbergWitness_iff_of_field`: the condition over a field, through eigenvalues.
* `TauCeti.isRankinSelbergWitness_conj_iff`: invariance under conjugation.
* `TauCeti.IsRankinSelbergWitness.map`: stability under change of coefficients.
* `TauCeti.IsRankinSelbergWitness.nonempty_eigenspace_linearEquiv_left`,
  `TauCeti.IsRankinSelbergWitness.nonempty_eigenspace_linearEquiv_right`,
  `TauCeti.IsRankinSelbergWitness.nonempty_eigenspace_linearEquiv_kronecker`: over a local ring the
  three fixed spaces are free of rank one.
* `TauCeti.IsRankinSelbergWitness.of_map`: over a ring with `ℓ` in its Jacobson radical, a triple
  with `γ₀` and `γ₁` of order prime to `ℓ` is a witness if its image along a unit-reflecting
  homomorphism is one.
* `TauCeti.IsRankinSelbergWitness.exists_pow_of_map_of_coprime_orderOf`: lifting along a
  unit-reflecting homomorphism with nilpotent kernel, when the image of `ξ` has order prime to `ℓ`.
* `TauCeti.IsRankinSelbergWitness.exists_pow_of_map`: lifting along a homomorphism with nilpotent
  kernel to a field of characteristic `ℓ` with torsion unit group.
* `TauCeti.IsRankinSelbergWitness.exists_pow_quotient_pow`: lifting to `𝒪 / 𝔪 ^ m`.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), 107–375, Lemma 2.7.1 and Definition 8.1.1.
-/

public section

open Matrix Polynomial Module.End
open scoped Kronecker

namespace TauCeti

open CHTGroup

variable {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
  {A B : Type*} [CommRing A] [CommRing B] {ℓ : ℕ}

/-- The triple `(γ₀, γ₁, ξ)` in `𝒢_{n₀}(A) × 𝒢_{n₁}(A) × Aˣ` is a **Rankin–Selberg witness** for
`ℓ`: `ξ² - 1` is a unit; `γ₀` and `γ₁` lie outside the identity component and have order prime to
`ℓ`; `1` is a simple root of the characteristic polynomials of `h_{γ₀}`, `h_{γ₁}` and
`h_{γ₀} ⊗ h_{γ₁}`, where `h_γ` is the component of `γ²` in `GL_n`; and the characteristic
polynomials of `h_{γ₀}` at `-1` and of `h_{γ₁}` at `-ξ` are units. -/
structure IsRankinSelbergWitness (ℓ : ℕ) (γ₀ : CHTGroup n₀ A) (γ₁ : CHTGroup n₁ A) (ξ : Aˣ) :
    Prop where
  /-- `ξ² - 1` is a unit. -/
  isUnit_sq_sub_one : IsUnit ((ξ : A) ^ 2 - 1)
  /-- `γ₀` lies outside the identity component. -/
  right_ne_one_left : γ₀.right ≠ 1
  /-- `γ₁` lies outside the identity component. -/
  right_ne_one_right : γ₁.right ≠ 1
  /-- The order of `γ₀` is prime to `ℓ`. -/
  coprime_orderOf_left : (orderOf γ₀).Coprime ℓ
  /-- The order of `γ₁` is prime to `ℓ`. -/
  coprime_orderOf_right : (orderOf γ₁).Coprime ℓ
  /-- `1` is a root of the characteristic polynomial of `h_{γ₀}`. -/
  isRoot_left : (squareGL γ₀ : Matrix n₀ n₀ A).charpoly.IsRoot 1
  /-- `1` is a simple root of the characteristic polynomial of `h_{γ₀}`. -/
  isUnit_derivative_left :
    IsUnit ((derivative (squareGL γ₀ : Matrix n₀ n₀ A).charpoly).eval 1)
  /-- `1` is a root of the characteristic polynomial of `h_{γ₁}`. -/
  isRoot_right : (squareGL γ₁ : Matrix n₁ n₁ A).charpoly.IsRoot 1
  /-- `1` is a simple root of the characteristic polynomial of `h_{γ₁}`. -/
  isUnit_derivative_right :
    IsUnit ((derivative (squareGL γ₁ : Matrix n₁ n₁ A).charpoly).eval 1)
  /-- `1` is a root of the characteristic polynomial of `h_{γ₀} ⊗ h_{γ₁}`. -/
  isRoot_kronecker :
    ((squareGL γ₀ : Matrix n₀ n₀ A) ⊗ₖ (squareGL γ₁ : Matrix n₁ n₁ A)).charpoly.IsRoot 1
  /-- `1` is a simple root of the characteristic polynomial of `h_{γ₀} ⊗ h_{γ₁}`. -/
  isUnit_derivative_kronecker :
    IsUnit ((derivative
      ((squareGL γ₀ : Matrix n₀ n₀ A) ⊗ₖ (squareGL γ₁ : Matrix n₁ n₁ A)).charpoly).eval 1)
  /-- The characteristic polynomial of `h_{γ₀}` is a unit at `-1`. -/
  isUnit_eval_neg_one : IsUnit ((squareGL γ₀ : Matrix n₀ n₀ A).charpoly.eval (-1))
  /-- The characteristic polynomial of `h_{γ₁}` is a unit at `-ξ`. -/
  isUnit_eval_neg_unit : IsUnit ((squareGL γ₁ : Matrix n₁ n₁ A).charpoly.eval (-(ξ : A)))

variable {γ₀ : CHTGroup n₀ A} {γ₁ : CHTGroup n₁ A} {ξ : Aˣ}

/-- Over a field, `(γ₀, γ₁, ξ)` is a Rankin–Selberg witness exactly when `ξ² ≠ 1`, both `γ₀` and
`γ₁` lie outside the identity component and have order prime to `ℓ`, `1` is an eigenvalue of
algebraic multiplicity one of `h_{γ₀}`, `h_{γ₁}` and `h_{γ₀} ⊗ h_{γ₁}`, `-1` is not an eigenvalue
of `h_{γ₀}`, and `-ξ` is not an eigenvalue of `h_{γ₁}`. -/
theorem isRankinSelbergWitness_iff_of_field {k : Type*} [Field k] {γ₀ : CHTGroup n₀ k}
    {γ₁ : CHTGroup n₁ k} {ξ : kˣ} :
    IsRankinSelbergWitness ℓ γ₀ γ₁ ξ ↔
      ξ ^ 2 ≠ 1 ∧ (γ₀.right ≠ 1 ∧ (orderOf γ₀).Coprime ℓ) ∧
      (γ₁.right ≠ 1 ∧ (orderOf γ₁).Coprime ℓ) ∧
      (squareGL γ₀ : Matrix n₀ n₀ k).charpoly.rootMultiplicity 1 = 1 ∧
      (squareGL γ₁ : Matrix n₁ n₁ k).charpoly.rootMultiplicity 1 = 1 ∧
      ((squareGL γ₀ : Matrix n₀ n₀ k) ⊗ₖ
        (squareGL γ₁ : Matrix n₁ n₁ k)).charpoly.rootMultiplicity 1 = 1 ∧
      ¬ HasEigenvalue (squareGL γ₀ : Matrix n₀ n₀ k).mulVecLin (-1) ∧
      ¬ HasEigenvalue (squareGL γ₁ : Matrix n₁ n₁ k).mulVecLin (-(ξ : k)) := by
  have hξ : ξ ^ 2 ≠ 1 ↔ IsUnit ((ξ : k) ^ 2 - 1) := by
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    exact Units.val_pow_eq_one.not.symm
  simp only [rootMultiplicity_eq_one_iff, hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin,
    hξ, IsRoot.def, ← Ne.eq_def, ← isUnit_iff_ne_zero]
  constructor
  · rintro ⟨h, a₀, a₁, o₀, o₁, r₀, d₀, r₁, d₁, r, d, e₀, e₁⟩
    exact ⟨h, ⟨a₀, o₀⟩, ⟨a₁, o₁⟩, ⟨r₀, d₀⟩, ⟨r₁, d₁⟩, ⟨r, d⟩, e₀, e₁⟩
  · rintro ⟨h, ⟨a₀, o₀⟩, ⟨a₁, o₁⟩, ⟨r₀, d₀⟩, ⟨r₁, d₁⟩, ⟨r, d⟩, e₀, e₁⟩
    exact ⟨h, a₀, a₁, o₀, o₁, r₀, d₀, r₁, d₁, r, d, e₀, e₁⟩

namespace IsRankinSelbergWitness

/-- In a witness over a nonzero ring, `ξ ≠ 1`. -/
theorem unit_ne_one [Nontrivial A] (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) : ξ ≠ 1 := by
  rintro rfl
  simpa using h.isUnit_sq_sub_one

/-- In a witness over a nonzero ring, `ξ ≠ -1`. -/
theorem unit_ne_neg_one [Nontrivial A] (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) : ξ ≠ -1 := by
  rintro rfl
  simpa using h.isUnit_sq_sub_one

private theorem conj (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) (z₀ : CHTGroup n₀ A)
    (z₁ : CHTGroup n₁ A) : IsRankinSelbergWitness ℓ (z₀ * γ₀ * z₀⁻¹) (z₁ * γ₁ * z₁⁻¹) ξ := by
  obtain ⟨g₀, hg₀⟩ := exists_squareGL_conj_eq h.right_ne_one_left z₀
  obtain ⟨g₁, hg₁⟩ := exists_squareGL_conj_eq h.right_ne_one_right z₁
  have h₀ : (squareGL (z₀ * γ₀ * z₀⁻¹) : Matrix n₀ n₀ A).charpoly =
      (squareGL γ₀ : Matrix n₀ n₀ A).charpoly := by
    rw [hg₀, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]
  have h₁ : (squareGL (z₁ * γ₁ * z₁⁻¹) : Matrix n₁ n₁ A).charpoly =
      (squareGL γ₁ : Matrix n₁ n₁ A).charpoly := by
    rw [hg₁, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]
  have h₂ : ((squareGL (z₀ * γ₀ * z₀⁻¹) : Matrix n₀ n₀ A) ⊗ₖ
      (squareGL (z₁ * γ₁ * z₁⁻¹) : Matrix n₁ n₁ A)).charpoly =
        ((squareGL γ₀ : Matrix n₀ n₀ A) ⊗ₖ (squareGL γ₁ : Matrix n₁ n₁ A)).charpoly := by
    rw [charpoly_kronecker_eq_companion, h₀, h₁, ← charpoly_kronecker_eq_companion]
  refine ⟨h.isUnit_sq_sub_one, ?_, ?_, ?_, ?_, h₀ ▸ h.isRoot_left, h₀ ▸ h.isUnit_derivative_left,
    h₁ ▸ h.isRoot_right, h₁ ▸ h.isUnit_derivative_right, h₂ ▸ h.isRoot_kronecker,
    h₂ ▸ h.isUnit_derivative_kronecker, h₀ ▸ h.isUnit_eval_neg_one, h₁ ▸ h.isUnit_eval_neg_unit⟩
  · simpa using h.right_ne_one_left
  · simpa using h.right_ne_one_right
  · rw [← SemiconjBy.orderOf_eq z₀ (x := γ₀) (by simp [SemiconjBy])]
    exact h.coprime_orderOf_left
  · rw [← SemiconjBy.orderOf_eq z₁ (x := γ₁) (by simp [SemiconjBy])]
    exact h.coprime_orderOf_right

end IsRankinSelbergWitness

/-- **Independence of bases and polarizations.** Being a Rankin–Selberg witness is invariant under
conjugation of `γ₀` and `γ₁` by arbitrary elements of `𝒢_{n₀}(A)` and `𝒢_{n₁}(A)`. Conjugation by
`(g, 1)` is a change of basis, and conjugation by `(1, a)` multiplies the polarization by a unit. -/
@[simp]
theorem isRankinSelbergWitness_conj_iff (z₀ : CHTGroup n₀ A) (z₁ : CHTGroup n₁ A) :
    IsRankinSelbergWitness ℓ (z₀ * γ₀ * z₀⁻¹) (z₁ * γ₁ * z₁⁻¹) ξ ↔
      IsRankinSelbergWitness ℓ γ₀ γ₁ ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj z₀ z₁⟩
  simpa [mul_assoc] using h.conj z₀⁻¹ z₁⁻¹

namespace IsRankinSelbergWitness

/-- **Change of coefficients** preserves Rankin–Selberg witnesses. -/
theorem map (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) (f : A →+* B) :
    IsRankinSelbergWitness ℓ (CHTGroup.map f γ₀) (CHTGroup.map f γ₁)
      (Units.map (f : A →* B) ξ) := by
  have hroot {P : A[X]} (hP : P.IsRoot 1) : (P.map f).IsRoot 1 := by simpa using hP.map (f := f)
  have hder {P : A[X]} (hP : IsUnit ((derivative P).eval 1)) :
      IsUnit ((derivative (P.map f)).eval 1) := by
    simpa [derivative_map, eval_one_map] using hP.map f
  have heval {P : A[X]} {a : A} (hP : IsUnit (P.eval a)) : IsUnit ((P.map f).eval (f a)) := by
    simpa [eval_map_apply] using hP.map f
  have h₀ := charpoly_squareGL_map f γ₀
  have h₁ := charpoly_squareGL_map f γ₁
  have h₂ := charpoly_squareGL_kronecker_map f γ₀ γ₁
  refine ⟨by simpa using h.isUnit_sq_sub_one.map f, by simpa using h.right_ne_one_left,
    by simpa using h.right_ne_one_right,
    h.coprime_orderOf_left.coprime_dvd_left (orderOf_map_dvd _ _),
    h.coprime_orderOf_right.coprime_dvd_left (orderOf_map_dvd _ _),
    h₀ ▸ hroot h.isRoot_left, h₀ ▸ hder h.isUnit_derivative_left,
    h₁ ▸ hroot h.isRoot_right, h₁ ▸ hder h.isUnit_derivative_right,
    h₂ ▸ hroot h.isRoot_kronecker, h₂ ▸ hder h.isUnit_derivative_kronecker, ?_, ?_⟩
  · simpa only [h₀, map_neg, map_one] using heval h.isUnit_eval_neg_one
  · rw [h₁, Units.coe_map, MonoidHom.coe_ofClass, ← map_neg]
    exact heval h.isUnit_eval_neg_unit

section IsLocalRing

variable [IsLocalRing A]

/-- Over a local ring, the fixed space of `h_{γ₀}` for a witness `(γ₀, γ₁, ξ)` is free of rank
one. -/
theorem nonempty_eigenspace_linearEquiv_left (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) :
    Nonempty (eigenspace (squareGL γ₀ : Matrix n₀ n₀ A).mulVecLin 1 ≃ₗ[A] A) :=
  nonempty_eigenspace_linearEquiv_of_isRoot_charpoly
    (by rw [charpoly_mulVecLin]; exact h.isRoot_left)
    (by rw [charpoly_mulVecLin]; exact h.isUnit_derivative_left)

/-- Over a local ring, the fixed space of `h_{γ₁}` for a witness `(γ₀, γ₁, ξ)` is free of rank
one. -/
theorem nonempty_eigenspace_linearEquiv_right (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) :
    Nonempty (eigenspace (squareGL γ₁ : Matrix n₁ n₁ A).mulVecLin 1 ≃ₗ[A] A) :=
  nonempty_eigenspace_linearEquiv_of_isRoot_charpoly
    (by rw [charpoly_mulVecLin]; exact h.isRoot_right)
    (by rw [charpoly_mulVecLin]; exact h.isUnit_derivative_right)

/-- Over a local ring, the fixed space of `h_{γ₀} ⊗ h_{γ₁}` for a witness `(γ₀, γ₁, ξ)` is free of
rank one. -/
theorem nonempty_eigenspace_linearEquiv_kronecker (h : IsRankinSelbergWitness ℓ γ₀ γ₁ ξ) :
    Nonempty (eigenspace ((squareGL γ₀ : Matrix n₀ n₀ A) ⊗ₖ
      (squareGL γ₁ : Matrix n₁ n₁ A)).mulVecLin 1 ≃ₗ[A] A) :=
  nonempty_eigenspace_linearEquiv_of_isRoot_charpoly
    (by rw [charpoly_mulVecLin]; exact h.isRoot_kronecker)
    (by rw [charpoly_mulVecLin]; exact h.isUnit_derivative_kronecker)

end IsLocalRing

section Lifting

/-- Let `ℓ` lie in the Jacobson radical of `A`, for instance let it be nilpotent. Along a
homomorphism `f` that reflects units, such as the reduction of a local ring to its residue field, a
triple is a witness as soon as its image is one and `γ₀` and `γ₁` have order prime to `ℓ`. -/
theorem of_map (f : A →+* B) [IsLocalHom f] (hℓ : (ℓ : A) ∈ Ring.jacobson A)
    (h : IsRankinSelbergWitness ℓ (CHTGroup.map f γ₀) (CHTGroup.map f γ₁)
      (Units.map (f : A →* B) ξ))
    (o₀ : (orderOf γ₀).Coprime ℓ) (o₁ : (orderOf γ₁).Coprime ℓ) :
    IsRankinSelbergWitness ℓ γ₀ γ₁ ξ := by
  have hunit {m : ℕ} (hm : m.Coprime ℓ) : IsUnit (m : A) :=
    TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson hℓ hm.symm
  have p₀ : (squareGL γ₀ : Matrix n₀ n₀ A) ^ orderOf γ₀ = 1 :=
    Units.val_pow_eq_one.2 (squareGL_pow_orderOf γ₀)
  have p₁ : (squareGL γ₁ : Matrix n₁ n₁ A) ^ orderOf γ₁ = 1 :=
    Units.val_pow_eq_one.2 (squareGL_pow_orderOf γ₁)
  have p₂ : ((squareGL γ₀ : Matrix n₀ n₀ A) ⊗ₖ (squareGL γ₁ : Matrix n₁ n₁ A)) ^
      (orderOf γ₀ * orderOf γ₁) = 1 := by
    have h₀ : (squareGL γ₀ : Matrix n₀ n₀ A) ^ (orderOf γ₀ * orderOf γ₁) = 1 := by
      rw [pow_mul, p₀, one_pow]
    have h₁ : (squareGL γ₁ : Matrix n₁ n₁ A) ^ (orderOf γ₀ * orderOf γ₁) = 1 := by
      rw [pow_mul', p₁, one_pow]
    rw [kronecker_pow, h₀, h₁, one_kronecker_one]
  have c₀ := charpoly_squareGL_map f γ₀
  have c₁ := charpoly_squareGL_map f γ₁
  have c₂ := charpoly_squareGL_kronecker_map f γ₀ γ₁
  -- The simple root `1` of each characteristic polynomial over `B` comes from one over `A`.
  have q₀ := isRoot_charpoly_and_isUnit_eval_derivative_of_map f (hunit o₀)
    p₀ (one_pow _)
    (by rw [charpoly_map, map_one, ← c₀]; exact h.isRoot_left)
    (by rw [charpoly_map, map_one, ← c₀]; exact h.isUnit_derivative_left)
  have q₁ := isRoot_charpoly_and_isUnit_eval_derivative_of_map f (hunit o₁)
    p₁ (one_pow _)
    (by rw [charpoly_map, map_one, ← c₁]; exact h.isRoot_right)
    (by rw [charpoly_map, map_one, ← c₁]; exact h.isUnit_derivative_right)
  have q₂ := isRoot_charpoly_and_isUnit_eval_derivative_of_map f (hunit (o₀.mul_left o₁))
    p₂ (one_pow _)
    (by rw [charpoly_map, map_one, ← c₂]; exact h.isRoot_kronecker)
    (by rw [charpoly_map, map_one, ← c₂]; exact h.isUnit_derivative_kronecker)
  refine ⟨isUnit_of_map_unit f _ (by simpa using h.isUnit_sq_sub_one),
    right_map f γ₀ ▸ h.right_ne_one_left, right_map f γ₁ ▸ h.right_ne_one_right,
    o₀, o₁, q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2,
    isUnit_of_map_unit f _ ?_, isUnit_of_map_unit f _ ?_⟩
  · rw [← eval_map_apply, ← c₀, map_neg, map_one]
    exact h.isUnit_eval_neg_one
  · rw [← eval_map_apply, ← c₁, map_neg]
    simpa only [Units.coe_map, MonoidHom.coe_ofClass] using h.isUnit_eval_neg_unit

/-- **Lifting a witness.** Let `ℓ` be nilpotent in `A`, and let `f : A →+* B` be a homomorphism that
reflects units and whose kernel consists of nilpotent elements, for instance the reduction of an
Artinian local ring to its residue field of characteristic `ℓ`. If the image of `(γ₀, γ₁, ξ)` over
`B` is a Rankin–Selberg witness and the image of `ξ` has order prime to `ℓ`, then some power of
`(γ₀, γ₁, ξ)` is a Rankin–Selberg witness over `A` and has the same image over `B`. -/
theorem exists_pow_of_map_of_coprime_orderOf (f : A →+* B) [IsLocalHom f]
    (hf : RingHom.ker f ≤ nilradical A) (hℓ : IsNilpotent (ℓ : A))
    (h : IsRankinSelbergWitness ℓ (CHTGroup.map f γ₀) (CHTGroup.map f γ₁)
      (Units.map (f : A →* B) ξ))
    (hξ : (orderOf (Units.map (f : A →* B) ξ)).Coprime ℓ) :
    ∃ N : ℕ, IsRankinSelbergWitness ℓ (γ₀ ^ N) (γ₁ ^ N) (ξ ^ N) ∧
      CHTGroup.map f (γ₀ ^ N) = CHTGroup.map f γ₀ ∧
      CHTGroup.map f (γ₁ ^ N) = CHTGroup.map f γ₁ ∧
      Units.map (f : A →* B) (ξ ^ N) = Units.map (f : A →* B) ξ := by
  have hnil (x : A) (hx : f x = 0) : IsNilpotent x :=
    mem_nilradical.1 (hf (RingHom.mem_ker.2 hx))
  obtain ⟨N, ⟨e₀, e₁, eξ⟩, o₀, o₁, -⟩ := IsPGroup.exists_pow_map_eq_and_coprime_orderOf
    (isPGroup_ker_map f hf hℓ) (isPGroup_ker_map f hf hℓ) (f.isPGroup_ker_unitsMap hnil hℓ)
    h.coprime_orderOf_left h.coprime_orderOf_right hξ
  refine ⟨N, ?_, e₀, e₁, eξ⟩
  rw [← e₀, ← e₁, ← eξ] at h
  exact of_map f (nilradical_le_jacobson A (mem_nilradical.2 hℓ)) h o₀ o₁

/-- **Lifting a witness from a field with torsion unit group.** Let `k` be a field of
characteristic `ℓ` all of whose units have finite order, such as a finite field or an algebraic
extension of one, and let `f : A →+* k` be a homomorphism whose kernel consists of nilpotent
elements, for instance the reduction of an Artinian local ring to its residue field. If the image of
`(γ₀, γ₁, ξ)` over `k` is a Rankin–Selberg witness, then some power of `(γ₀, γ₁, ξ)` is a
Rankin–Selberg witness over `A` and has the same image over `k`. -/
theorem exists_pow_of_map {k : Type*} [Field k] [CharP k ℓ] (ht : IsMulTorsion kˣ) (f : A →+* k)
    (hf : RingHom.ker f ≤ nilradical A)
    (h : IsRankinSelbergWitness ℓ (CHTGroup.map f γ₀) (CHTGroup.map f γ₁)
      (Units.map (f : A →* k) ξ)) :
    ∃ N : ℕ, IsRankinSelbergWitness ℓ (γ₀ ^ N) (γ₁ ^ N) (ξ ^ N) ∧
      CHTGroup.map f (γ₀ ^ N) = CHTGroup.map f γ₀ ∧
      CHTGroup.map f (γ₁ ^ N) = CHTGroup.map f γ₁ ∧
      Units.map (f : A →* k) (ξ ^ N) = Units.map (f : A →* k) ξ := by
  have := f.isLocalHom_of_isMulTorsion_units_of_ker_le_jacobson ht
    (hf.trans (nilradical_le_jacobson A))
  refine h.exists_pow_of_map_of_coprime_orderOf f hf
    (mem_nilradical.1 (hf (by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]))) ?_
  rw [← orderOf_units]
  exact (Units.isOfFinOrder_val.2 (ht _)).coprime_orderOf_of_charP
    (CharP.prime_of_isMulTorsion_units ht)

end Lifting

/-- **Lifting a residual image element modulo powers of the maximal ideal.** Let `r₀`, `r₁` and `χ`
be homomorphisms from a monoid `Γ`, such as the absolute Galois group of an extension of `F⁺`, to
`𝒢_{n₀}(𝒪)`, `𝒢_{n₁}(𝒪)` and `𝒪ˣ`, where `𝒪` is a local ring whose residue field has
characteristic `ℓ`. If the values at `σ` form a Rankin–Selberg witness over the residue field and
the residual value of `χ` at `σ` has order prime to `ℓ`, then for every `m ≠ 0` the values at some
power of `σ` form a Rankin–Selberg witness over `𝒪 / 𝔪 ^ m`, with the same images over the residue
field. The condition on `χ` holds whenever `ℓ` is prime and the residual value has finite order
(`IsOfFinOrder.coprime_orderOf_of_charP`), so always when the residue field is finite, and for the
cyclotomic character over any residue field. In these cases, if the residual image of
`(r₀, r₁, χ)` contains a witness, so does its image modulo `𝔪 ^ m`. The ring `𝒪 / 𝔪 ^ m` is local
(`Ideal.isLocalRing_quotient_pow`), so the three fixed spaces of the lifted witness are free of rank
one over it. -/
theorem exists_pow_quotient_pow {Γ 𝒪 : Type*} [Monoid Γ] [CommRing 𝒪] [IsLocalRing 𝒪]
    [CharP (IsLocalRing.ResidueField 𝒪) ℓ]
    (r₀ : Γ →* CHTGroup n₀ 𝒪) (r₁ : Γ →* CHTGroup n₁ 𝒪) (χ : Γ →* 𝒪ˣ) {σ : Γ}
    (h : IsRankinSelbergWitness ℓ (CHTGroup.map (IsLocalRing.residue 𝒪) (r₀ σ))
      (CHTGroup.map (IsLocalRing.residue 𝒪) (r₁ σ))
      (Units.map (IsLocalRing.residue 𝒪 : 𝒪 →* IsLocalRing.ResidueField 𝒪) (χ σ)))
    (hχ : (orderOf (Units.map
      (IsLocalRing.residue 𝒪 : 𝒪 →* IsLocalRing.ResidueField 𝒪) (χ σ))).Coprime ℓ)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ N : ℕ,
      IsRankinSelbergWitness ℓ
        (CHTGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪 ^ m)) (r₀ (σ ^ N)))
        (CHTGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪 ^ m)) (r₁ (σ ^ N)))
        (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪 ^ m) :
          𝒪 →* 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ m) (χ (σ ^ N))) ∧
      CHTGroup.map (IsLocalRing.residue 𝒪) (r₀ (σ ^ N)) =
        CHTGroup.map (IsLocalRing.residue 𝒪) (r₀ σ) ∧
      CHTGroup.map (IsLocalRing.residue 𝒪) (r₁ (σ ^ N)) =
        CHTGroup.map (IsLocalRing.residue 𝒪) (r₁ σ) ∧
      Units.map (IsLocalRing.residue 𝒪 : 𝒪 →* IsLocalRing.ResidueField 𝒪) (χ (σ ^ N)) =
        Units.map (IsLocalRing.residue 𝒪 : 𝒪 →* IsLocalRing.ResidueField 𝒪) (χ σ) := by
  set q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪 ^ m)
  -- Reduction to the residue field factors through `𝒪 / 𝔪 ^ m`, with nilpotent kernel.
  let f : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ m →+* IsLocalRing.ResidueField 𝒪 :=
    Ideal.Quotient.factor (Ideal.pow_le_self hm)
  have hfq : f.comp q = IsLocalRing.residue 𝒪 := Ideal.Quotient.factor_comp_mk _
  have hf : RingHom.ker f ≤ nilradical (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ m) :=
    (Ideal.Quotient.factor_ker (Ideal.pow_le_self hm)).trans_le (Ideal.map_mk_pow_le_nilradical _ m)
  have hG₀ (x : CHTGroup n₀ 𝒪) :
      CHTGroup.map (IsLocalRing.residue 𝒪) x = CHTGroup.map f (CHTGroup.map q x) := by
    rw [← hfq, CHTGroup.map_comp, MonoidHom.comp_apply]
  have hG₁ (x : CHTGroup n₁ 𝒪) :
      CHTGroup.map (IsLocalRing.residue 𝒪) x = CHTGroup.map f (CHTGroup.map q x) := by
    rw [← hfq, CHTGroup.map_comp, MonoidHom.comp_apply]
  have hU (u : 𝒪ˣ) : Units.map (IsLocalRing.residue 𝒪 : 𝒪 →* IsLocalRing.ResidueField 𝒪) u =
      Units.map (f : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ m →* IsLocalRing.ResidueField 𝒪)
        (Units.map (q : 𝒪 →* 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ m) u) := by
    ext
    simp [← hfq]
  rw [hG₀, hG₁, hU] at h
  rw [hU] at hχ
  have : IsLocalHom f := (RingHom.isLocalHom_iff_ker_le_jacobson
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self hm))).2
      (hf.trans (nilradical_le_jacobson _))
  have hℓ : IsNilpotent (ℓ : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ m) :=
    mem_nilradical.1 (hf (by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]))
  obtain ⟨N, hN, e₀, e₁, eχ⟩ := h.exists_pow_of_map_of_coprime_orderOf f hf hℓ hχ
  exact ⟨N, by simpa only [map_pow] using hN, by simpa only [hG₀, map_pow] using e₀,
    by simpa only [hG₁, map_pow] using e₁, by simpa only [hU, map_pow] using eχ⟩

end IsRankinSelbergWitness

end TauCeti
