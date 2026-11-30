/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Closure properties of finite conjugacy orbits

A pair of homomorphisms with finite conjugacy orbits under a subgroup of source automorphisms
gives a homomorphism into the product with finite conjugacy orbit: the stabilizer of the pair
contains the intersection of the two stabilizers. Postcomposing with a homomorphism of target
groups preserves finite orbits, so finite orbits of matrix representations pass to direct sums,
tensor products, duals, determinants and exterior powers. This file records the homomorphisms of
general linear groups that realize these constructions.

## Main declarations

* `TauCeti.HasFiniteConjugacyOrbitUnder.prod`: finiteness for the pair `ρ.prod σ`.
* `TauCeti.glFromBlocksHom`, `TauCeti.glKroneckerHom`, `TauCeti.glDualHom`: the block-diagonal
  sum, the Kronecker product and the contragredient `A ↦ (A⁻¹)ᵀ` of invertible matrices.
* `TauCeti.exteriorPowerGLHom`: the action of linear automorphisms on exterior powers.
* `TauCeti.HasFiniteConjugacyOrbitUnder.directSum`, `.tensor`, `.dual`, `.det` and
  `.exteriorPower`: finiteness for the associated representations.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Definition 1.1.1 and Proposition 2.1.1 (closure properties of MCG-finite
  representations).
-/

public section

namespace TauCeti

open Matrix

section Prod

variable {G K K' : Type*} [Monoid G] [Group K] [Group K'] {H : Subgroup (MulAut G)}
  {ρ : G →* K} {σ : G →* K'}

/-- **Pairs of finite orbits.** If `ρ` and `σ` have finite conjugacy orbits under `H`, so does
the homomorphism `ρ.prod σ` into the product. -/
theorem HasFiniteConjugacyOrbitUnder.prod (hρ : HasFiniteConjugacyOrbitUnder H ρ)
    (hσ : HasFiniteConjugacyOrbitUnder H σ) : HasFiniteConjugacyOrbitUnder H (ρ.prod σ) := by
  obtain ⟨S, hS, hcS⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp hρ
  obtain ⟨T, hT, hcT⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp hσ
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨(fun st ↦ st.1.prod st.2) '' S ×ˢ T, (hS.prod hT).image _, fun φ hφ ↦ ?_⟩
  obtain ⟨s, hs, k, hk⟩ := hcS φ hφ
  obtain ⟨t, ht, k', hk'⟩ := hcT φ hφ
  refine ⟨s.prod t, ⟨(s, t), ⟨hs, ht⟩, rfl⟩, (k, k'), ?_⟩
  ext x
  · simpa using DFunLike.congr_fun hk x
  · simpa using DFunLike.congr_fun hk' x

end Prod

section GeneralLinear

variable (R : Type*) (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Semiring

variable [Semiring R]

/-- The block-diagonal matrix `fromBlocks A 0 0 B`, as a multiplicative map of square
matrices. -/
private def fromBlocksMonoidHom :
    Matrix m m R × Matrix n n R →* Matrix (m ⊕ n) (m ⊕ n) R where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by simp [fromBlocks_multiply]

/-- **Direct sums of invertible matrices**: `(A, B) ↦ fromBlocks A 0 0 B`. -/
noncomputable def glFromBlocksHom : GL m R × GL n R →* GL (m ⊕ n) R :=
  (Units.map (fromBlocksMonoidHom R m n)).comp MulEquiv.prodUnits.symm.toMonoidHom

@[simp]
theorem coe_glFromBlocksHom (p : GL m R × GL n R) :
    (glFromBlocksHom R m n p : Matrix (m ⊕ n) (m ⊕ n) R) =
      fromBlocks (p.1 : Matrix m m R) 0 0 (p.2 : Matrix n n R) :=
  (rfl)

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- The Kronecker product, as a multiplicative map of pairs of square matrices. -/
private def kroneckerMonoidHom :
    Matrix m m R × Matrix n n R →* Matrix (m × n) (m × n) R where
  toFun p := kroneckerMap (· * ·) p.1 p.2
  map_one' := one_kronecker_one
  map_mul' p q := mul_kronecker_mul p.1 q.1 p.2 q.2

/-- **Tensor products of invertible matrices**: `(A, B) ↦ A ⊗ₖ B`. -/
noncomputable def glKroneckerHom : GL m R × GL n R →* GL (m × n) R :=
  (Units.map (kroneckerMonoidHom R m n)).comp MulEquiv.prodUnits.symm.toMonoidHom

@[simp]
theorem coe_glKroneckerHom (p : GL m R × GL n R) :
    (glKroneckerHom R m n p : Matrix (m × n) (m × n) R) =
      kroneckerMap (· * ·) (p.1 : Matrix m m R) (p.2 : Matrix n n R) :=
  by
  rfl

/-- **The contragredient of invertible matrices**: `A ↦ (A⁻¹)ᵀ`. -/
def glDualHom : GL n R →* GL n R where
  toFun A :=
    { val := (↑A⁻¹ : Matrix n n R)ᵀ
      inv := (A : Matrix n n R)ᵀ
      val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
      inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one] }
  map_one' := Units.ext (by simp)
  map_mul' A B := Units.ext (by simp [_root_.mul_inv_rev, transpose_mul])

@[simp]
theorem coe_glDualHom (A : GL n R) :
    (glDualHom R n A : Matrix n n R) = (↑A⁻¹ : Matrix n n R)ᵀ :=
  (rfl)

end CommSemiring

end GeneralLinear

section ExteriorPower

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ)

/-- The induced map `exteriorPower.map k`, as a multiplicative map of linear endomorphisms. -/
private noncomputable def exteriorPowerMonoidHom :
    Module.End R M →* Module.End R (⋀[R]^k M) where
  toFun f := exteriorPower.map k f
  map_one' := exteriorPower.map_id
  map_mul' f g := exteriorPower.map_comp g f

/-- **Exterior powers of linear automorphisms**: `f ↦ ⋀ᵏ f`. -/
noncomputable def exteriorPowerGLHom :
    LinearMap.GeneralLinearGroup R M →* LinearMap.GeneralLinearGroup R (⋀[R]^k M) :=
  Units.map (exteriorPowerMonoidHom R M k)

@[simp]
theorem coe_exteriorPowerGLHom (f : LinearMap.GeneralLinearGroup R M) :
    (exteriorPowerGLHom R M k f : Module.End R (⋀[R]^k M)) =
      exteriorPower.map k (f : Module.End R M) :=
  (rfl)

end ExteriorPower

namespace HasFiniteConjugacyOrbitUnder

variable {G : Type*} [Monoid G] {H : Subgroup (MulAut G)} {R : Type*}
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Direct sums of representations with finite conjugacy orbits have finite conjugacy orbits. -/
theorem directSum [Semiring R] {ρ : G →* GL m R} {σ : G →* GL n R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ)
    (hσ : HasFiniteConjugacyOrbitUnder H σ) :
    HasFiniteConjugacyOrbitUnder H ((glFromBlocksHom R m n).comp (ρ.prod σ)) :=
  (hρ.prod hσ).comp _

/-- Tensor products of representations with finite conjugacy orbits have finite conjugacy
orbits. -/
theorem tensor [CommSemiring R] {ρ : G →* GL m R} {σ : G →* GL n R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ)
    (hσ : HasFiniteConjugacyOrbitUnder H σ) :
    HasFiniteConjugacyOrbitUnder H ((glKroneckerHom R m n).comp (ρ.prod σ)) :=
  (hρ.prod hσ).comp _

/-- The dual of a representation with finite conjugacy orbit has finite conjugacy orbit. -/
theorem dual [CommSemiring R] {ρ : G →* GL m R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ) :
    HasFiniteConjugacyOrbitUnder H ((glDualHom R m).comp ρ) :=
  hρ.comp _

/-- The determinant of a representation with finite conjugacy orbit has finite orbit. -/
theorem det [CommRing R] {ρ : G →* GL m R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ) :
    HasFiniteConjugacyOrbitUnder H (GeneralLinearGroup.det.comp ρ) :=
  hρ.comp _

/-- Every exterior power of a representation with finite conjugacy orbit has finite conjugacy
orbit. -/
theorem exteriorPower [CommRing R] {ρ : G →* GL m R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ) (k : ℕ) :
    HasFiniteConjugacyOrbitUnder H
      (((exteriorPowerGLHom R (m → R) k).comp GeneralLinearGroup.toLin.toMonoidHom).comp ρ) :=
  hρ.comp _

end HasFiniteConjugacyOrbitUnder

end TauCeti
