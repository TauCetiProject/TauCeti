/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# The kernel of the exterior-square action

An endomorphism of a free module with at least three basis vectors acts trivially on its exterior
square exactly when it is scalar multiplication by a scalar whose square is one; in particular it
is then an automorphism. This holds over any commutative ring, including in characteristic two.
Without zero divisors the scalars are `±1`. The rank restriction is essential: in rank two the
exterior square detects only the determinant.

This criterion identifies the kernel of the exterior-square realization of the six-dimensional
orthogonal representation of the four-dimensional special linear group.
-/

public section

open exteriorPower

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace TauCeti

/-- If an automorphism acts trivially on the exterior square, applying it to one factor of
an exterior product is equivalent to applying its inverse to the other factor. -/
theorem exteriorPower_ιMulti_apply_eq_of_map_eq_id {f : M ≃ₗ[R] M}
    (hf : exteriorPower.map 2 f.toLinearMap = LinearMap.id) (x y : M) :
    ιMulti R 2 ![f x, y] = ιMulti R 2 ![x, f.symm y] := by
  have h := LinearMap.congr_fun hf (ιMulti R 2 ![x, f.symm y])
  have hv : f ∘ ![x, f.symm y] = ![f x, y] := by
    ext i
    fin_cases i <;> simp
  simpa only [map_apply_ιMulti, LinearEquiv.coe_toLinearMap, hv, LinearMap.id_apply] using h

/-- If an endomorphism acts trivially on the exterior square, it preserves every `2 × 2` minor
cut out by a pair of linear functionals. -/
theorem exteriorPower_pairing_eq_of_map_eq_id {f : M →ₗ[R] M}
    (hf : exteriorPower.map 2 f = LinearMap.id) (φ ψ : Module.Dual R M) (x y : M) :
    φ (f x) * ψ (f y) - ψ (f x) * φ (f y) = φ x * ψ y - ψ x * φ y := by
  have h := congrArg (pairingDual R M 2 (ιMulti R 2 ![φ, ψ]))
    (LinearMap.congr_fun hf (ιMulti R 2 ![x, y]))
  simpa [pairingDual_ιMulti_ιMulti, Matrix.det_fin_two] using h

end TauCeti

/-- With at least three basis vectors, an endomorphism acts trivially on the exterior square
exactly when it is scalar multiplication by a scalar whose square is one. -/
theorem Module.Basis.exteriorPower_map_eq_id_iff (b : Module.Basis ι R M)
    (hι : 3 ≤ ENat.card ι) (f : M →ₗ[R] M) :
    exteriorPower.map 2 f = LinearMap.id ↔ ∃ c : R, c ^ 2 = 1 ∧ f = c • LinearMap.id := by
  classical
  constructor
  · intro hf
    -- the matrix of `f`: its `2 × 2` minors are those of the identity matrix
    set A : Matrix ι ι R := Matrix.of fun k i ↦ b.repr (f (b i)) k
    have hA (p q : ι × ι) : A.pairMinor p q = 1 * (1 : Matrix ι ι R).pairMinor p q := by
      have h := TauCeti.exteriorPower_pairing_eq_of_map_eq_id hf (b.coord p.1) (b.coord p.2)
        (b q.1) (b q.2)
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
      simp only [one_mul, Matrix.pairMinor_eq, A, Matrix.of_apply, Matrix.one_apply,
        @eq_comm _ p.1, @eq_comm _ p.2]
      linear_combination h
    obtain ⟨c, hc, hAc⟩ := Matrix.exists_eq_smul_one_of_pairMinor_eq_mul hι isUnit_one hA
    refine ⟨c, hc, b.ext fun i ↦ b.repr.injective (Finsupp.ext fun k ↦ ?_)⟩
    simpa [A, Matrix.one_apply, Finsupp.single_apply, eq_comm] using congrFun (congrFun hAc k) i
  · rintro ⟨c, hc, rfl⟩
    ext v
    simp [AlternatingMap.map_smul_univ, hc]

/-- Over a ring without zero divisors, an endomorphism of a free module with at least three basis
vectors acts trivially on the exterior square exactly when it is `±1`. In characteristic two
these coincide. -/
theorem Module.Basis.exteriorPower_map_eq_id_iff_eq_or_eq_neg_id
    [NoZeroDivisors R] (b : Module.Basis ι R M) (hι : 3 ≤ ENat.card ι) (f : M →ₗ[R] M) :
    exteriorPower.map 2 f = LinearMap.id ↔ f = LinearMap.id ∨ f = -LinearMap.id := by
  rw [b.exteriorPower_map_eq_id_iff hι f]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp⟩
