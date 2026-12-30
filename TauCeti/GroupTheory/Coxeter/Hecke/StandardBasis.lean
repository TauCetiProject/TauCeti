/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.GroupTheory.Coxeter.Hecke.Basis
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The standard basis of the Coxeter Hecke algebra

For a Coxeter system `cs` and a unit `v` of a commutative ring `R`, the basis
`standardBasis` gives the presentation at `q = v²` of the algebra at `c = v - v⁻¹`.

* `standardBasis_one`, `standardBasis_mul_standardBasis` and `isUnit_standardBasis`
  give the identity, the product for additive lengths and invertibility.
* `standardBasis_quadratic` and `standardBasis_braid` give the relations on simple reflections.
* `liftStandard` and `liftStandard_simple` extend any family satisfying these relations in
  an associative `R`-algebra. `standardBasis_hom_ext` gives uniqueness.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. IHÉS 25 (1965), §3, pp. 44–47.
* G. Lusztig, *Affine Hecke algebras and their graded version*, J. AMS 2 (1989), §3.
* The construction uses `CoxeterMatrix.HeckeAlgebra.basisTw`, `lift` and `hom_ext`,
  and Mathlib's `Module.Basis.unitsSMul` and `List.smul_prod`.
-/

public section

open CoxeterSystem

namespace CoxeterMatrix.HeckeAlgebra

variable {B W R : Type*} [Group W] [CommRing R] {M : CoxeterMatrix B}
  (v : Rˣ) (cs : CoxeterSystem M W)

/-- The standard basis at `q = v²`, obtained by multiplying each normalized basis vector
by `v` to the power of its Coxeter length. -/
noncomputable def standardBasis : Module.Basis W R (M.HeckeAlgebra ((v : R) - ↑v⁻¹)) :=
  (basisTw ((v : R) - ↑v⁻¹) cs).unitsSMul fun w => v ^ cs.length w

/-- The standard basis is the length rescaling of `basisTw`. -/
theorem standardBasis_def :
    standardBasis v cs =
      (basisTw ((v : R) - ↑v⁻¹) cs).unitsSMul (fun w => v ^ cs.length w) := (rfl)

-- Keep the standard basis as the normal form for products and the defining relations.
/-- The standard basis vector at `w` is the normalized element scaled by `v ^ ℓ(w)`. -/
theorem standardBasis_apply (w : W) :
    standardBasis v cs w = v ^ cs.length w • Tw ((v : R) - ↑v⁻¹) cs w := by
  rw [standardBasis_def, Module.Basis.unitsSMul_apply, coe_basisTw]

-- Keep standard coordinates unless the normalized coordinates are needed explicitly.
/-- The coordinate at `w` scales by the inverse of `v ^ ℓ(w)`. -/
theorem standardBasis_repr_apply (x : M.HeckeAlgebra ((v : R) - ↑v⁻¹)) (w : W) :
    (standardBasis v cs).repr x w =
      (v ^ cs.length w)⁻¹ • (basisTw ((v : R) - ↑v⁻¹) cs).repr x w := by
  rw [standardBasis_def, Module.Basis.repr_unitsSMul]

/-- The standard basis vector at the identity is the algebra unit. -/
@[simp]
theorem standardBasis_one : standardBasis v cs 1 = 1 := by
  rw [standardBasis_apply, length_one, pow_zero, one_smul, Tw_one]

-- Keep the simple vector in standard form for the quadratic and braid relations.
/-- The standard basis vector at a simple reflection is `v` times the normalized generator. -/
theorem standardBasis_simple (i : B) :
    standardBasis v cs (cs.simple i) = v • T M ((v : R) - ↑v⁻¹) i := by
  rw [standardBasis_apply, length_simple, pow_one, Tw_simple]

/-- When lengths add, the product is the standard basis vector at the group product. -/
theorem standardBasis_mul_standardBasis {u w : W}
    (h : cs.length (u * w) = cs.length u + cs.length w) :
    standardBasis v cs u * standardBasis v cs w = standardBasis v cs (u * w) := by
  simp only [standardBasis_apply, Units.smul_def, smul_mul_smul_comm, Tw_mul_Tw h]
  rw [h, pow_add, Units.val_mul]

/-- Every standard basis vector is invertible. -/
theorem isUnit_standardBasis (w : W) : IsUnit (standardBasis v cs w) := by
  rw [standardBasis_apply, Units.smul_def, Algebra.smul_def]
  exact ((v ^ cs.length w).isUnit.map (algebraMap R _)).mul (isUnit_Tw _ cs w)

variable {A : Type*} [Ring A] [Algebra R A]

/-- For a unit `v`, the standard quadratic relation on `v • x` is equivalent to the
normalized Hecke relation on `x`. -/
private theorem smul_quadratic_iff (x : A) :
    (v • x - algebraMap R A ((v : R) ^ 2)) * (v • x + 1) = 0 ↔
      x * x = ((v : R) - ↑v⁻¹) • x + 1 := by
  have h₁ : v • (x - algebraMap R A (v : R)) = v • x - algebraMap R A ((v : R) ^ 2) := by
    rw [smul_sub, Units.smul_def v (algebraMap R A _), Algebra.smul_def _ (algebraMap R A _)]
    rw [pow_two, map_mul]
  have h₂ : v • (x + algebraMap R A (↑v⁻¹ : R)) = v • x + 1 := by
    rw [smul_add, Units.smul_def v (algebraMap R A _), Algebra.smul_def _ (algebraMap R A _)]
    rw [← map_mul, Units.mul_inv, map_one]
  rw [← h₁, ← h₂, Units.smul_def v, Units.smul_def v, smul_mul_smul_comm]
  rw [← Units.val_mul, ← Units.smul_def, smul_eq_zero_iff_eq]
  rw [sub_mul, mul_add, mul_add, ← Algebra.commutes _ x]
  rw [← map_mul, Units.mul_inv, map_one]
  rw [Algebra.smul_def, map_sub, sub_mul, ← sub_eq_zero (a := x * x)]
  abel

/-- If a family satisfies the braid relations of `M`, scaling every member by `v`
preserves the relation at `i` and `j`. -/
private theorem smul_braidWord (f : B → A)
    (h : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    (i j : B) :
    ((braidWord M i j).map (fun k => v • f k)).prod =
      ((braidWord M j i).map (fun k => v • f k)).prod := by
  have heq : (v : R) ^ (M i j) • ((braidWord M i j).map f).prod =
      (v : R) ^ (M j i) • ((braidWord M j i).map f).prod := by
    rw [h i j, M.symmetric i j]
  have hl (a b : B) : ((braidWord M a b).map f).length = M a b := by
    rw [List.length_map]
    exact length_alternatingWord a b _
  rw [← hl i j, ← hl j i, List.smul_prod, List.smul_prod] at heq
  simpa only [List.map_map, Function.comp_def, Units.smul_def] using heq

/-- Each standard generator satisfies the quadratic relation at `q = v²`. -/
theorem standardBasis_quadratic (i : B) :
    (standardBasis v cs (cs.simple i) - algebraMap R _ ((v : R) ^ 2)) *
      (standardBasis v cs (cs.simple i) + 1) = 0 := by
  rw [standardBasis_simple, smul_quadratic_iff, T_mul_self]

/-- The products of the standard generators along the two braid words agree. -/
theorem standardBasis_braid (i j : B) :
    ((braidWord M i j).map (fun k => standardBasis v cs (cs.simple k))).prod =
      ((braidWord M j i).map (fun k => standardBasis v cs (cs.simple k))).prod := by
  simp only [standardBasis_simple]
  exact smul_braidWord v _ (prod_map_T_braidWord M _) i j

/-- A family satisfying the quadratic relation at `v²` and the braid relations of `M`
defines an algebra homomorphism taking the standard generators to that family. -/
noncomputable def liftStandard (f : B → A)
    (hself : ∀ i, (f i - algebraMap R A ((v : R) ^ 2)) * (f i + 1) = 0)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    M.HeckeAlgebra ((v : R) - ↑v⁻¹) →ₐ[R] A :=
  lift (fun i => v⁻¹ • f i) (fun i => (smul_quadratic_iff v _).mp (by
    rw [smul_inv_smul]
    exact hself i)) (smul_braidWord v⁻¹ f hbraid)

/-- The lift for a family satisfying the quadratic and braid relations sends the normalized
generator to the corresponding family member scaled by `v⁻¹`. -/
@[simp]
theorem liftStandard_T (f : B → A) (hself hbraid) (i : B) :
    liftStandard v f hself hbraid (T M ((v : R) - ↑v⁻¹) i) = v⁻¹ • f i :=
  lift_T _ _ _ i

/-- The lift for a family satisfying the quadratic and braid relations sends each standard
generator to the prescribed value. -/
@[simp]
theorem liftStandard_simple (f : B → A) (hself hbraid) (i : B) :
    liftStandard v f hself hbraid (standardBasis v cs (cs.simple i)) = f i := by
  rw [standardBasis_simple, Units.smul_def, map_smul, liftStandard_T]
  rw [← Units.smul_def v, smul_inv_smul]

/-- Two algebra maps agreeing on the standard generators agree everywhere. -/
theorem standardBasis_hom_ext {F G : M.HeckeAlgebra ((v : R) - ↑v⁻¹) →ₐ[R] A}
    (h : ∀ i, F (standardBasis v cs (cs.simple i)) = G (standardBasis v cs (cs.simple i))) :
    F = G := by
  apply hom_ext
  intro i
  specialize h i
  rw [standardBasis_simple, Units.smul_def, map_smul, map_smul] at h
  exact v.isUnit.smul_left_cancel.mp h

end CoxeterMatrix.HeckeAlgebra
