/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Basic

/-!
# Hecke rings over a commutative ring of coefficients are algebras

Over a commutative semiring `R` of coefficients the convolution product of Hecke coset modules is
`R`-bilinear: scalars pass through the left factor (`HeckeCosetModule.smul_mul`) and, by
commutativity of `R`, through the right one (`HeckeCosetModule.mul_smul_right`). So the Hecke ring
`𝕋 Δ H R` is an `R`-algebra, whose structure map sends `a` to `a` times the identity double coset
(`HeckeCosetModule.algebraMap_eq_single`). This is the structure in which Hecke rings are compared
with other algebras over `R`, such as the endomorphism algebras of permutation modules.

## Main results

* `HeckeCosetModule.mul_smul_right`: the convolution product is homogeneous in its right factor.
* `HeckeCosetModule.instAlgebraHeckeRing`: the `R`-algebra structure of `𝕋 Δ H R`.
* `HeckeCosetModule.algebraMap_eq_single`: its structure map.
* `HeckeCosetModule.mapSubmonoidRingHom_algebraMap`: enlarging the submonoid respects the algebra
  structures.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G}
  {R : Type*} [CommSemiring R]

/-- The convolution product commutes with scalar multiplication on the right factor, over a
commutative semiring of coefficients. -/
lemma mul_smul_right [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃] (a : R)
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) :
    mul R f (a • g) = a • mul R f g := by
  rw [mul_eq_sum, mul_eq_sum]
  refine Eq.trans ?_ Finsupp.smul_sum.symm
  refine Finsupp.sum_congr fun D₁ _ ↦ ?_
  rw [sum_smul_index a g _ fun D₂ ↦ by simp]
  refine Eq.trans ?_ Finsupp.smul_sum.symm
  exact Finsupp.sum_congr fun D₂ _ ↦ by rw [mul_smul, smul_comm _ a]

/-- The Hecke ring over a commutative semiring `R` is an `R`-algebra. -/
noncomputable instance instAlgebraHeckeRing {H : Subgroup G} [IsHeckeTriple Δ H H] :
    Algebra R (𝕋 Δ H R) :=
  Algebra.ofModule (fun a f g ↦ smul_mul R a f g) (fun a f g ↦ mul_smul_right a f g)

/-- The structure map of the Hecke ring sends a scalar to that multiple of the identity double
coset. -/
theorem algebraMap_eq_single {H : Subgroup G} [IsHeckeTriple Δ H H] (a : R) :
    algebraMap R (𝕋 Δ H R) a = single R 1 a := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single_one]

variable (R) in
/-- The homomorphism `mapSubmonoidRingHom` between the Hecke rings of `H` in submonoids `Δ₁ ≤ Δ₂`
respects the algebra structures. -/
@[simp]
theorem mapSubmonoidRingHom_algebraMap {Δ₁ Δ₂ : Submonoid G} {H : Subgroup G}
    [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H] (hΔ : Δ₁ ≤ Δ₂) (a : R) :
    mapSubmonoidRingHom R hΔ (algebraMap R (𝕋 Δ₁ H R) a) = algebraMap R (𝕋 Δ₂ H R) a := by
  simp only [algebraMap_eq_single, mapSubmonoidRingHom_single, HeckeCoset.map_one]

end HeckeCosetModule
