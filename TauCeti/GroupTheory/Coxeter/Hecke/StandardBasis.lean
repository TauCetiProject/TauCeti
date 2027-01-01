/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Hecke.Basis
import TauCeti.Algebra.Algebra.Basic
import TauCeti.GroupTheory.Coxeter.Liftable

/-!
# The standard basis of the Coxeter Hecke algebra

For a Coxeter system `cs` and a unit `v` of a commutative ring `R`, the basis
`standardBasis` gives the presentation at `q = v²` of the algebra at `c = v - v⁻¹`.

* `standardBasis_one` and `standardBasis_repr_one` give the identity vector and its coordinates.
* `standardBasis_mul_standardBasis`, `standardBasis_wordProd` and `isUnit_standardBasis` give the
  product for additive lengths, the product along a reduced expression, and invertibility.
* `standardBasis_quadratic`, `standardBasis_simple_mul_self` and `standardBasis_braid` give
  the relations on simple reflections.
* `liftStandard_simple` evaluates the lift of any family satisfying these relations in
  an associative `R`-algebra. `standardBasis_hom_ext` gives uniqueness even for semiring targets.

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

/-- The identity has coefficient one at the identity and zero elsewhere. -/
@[simp]
theorem standardBasis_repr_one :
    (standardBasis v cs).repr 1 = Finsupp.single 1 1 := by
  rw [← standardBasis_one v cs, Module.Basis.repr_self]

-- Keep the simple vector in standard form for the quadratic and braid relations.
/-- The standard basis vector at a simple reflection is `v` times the normalized generator. -/
theorem standardBasis_simple (i : B) :
    standardBasis v cs (cs.simple i) = v • T M ((v : R) - ↑v⁻¹) i := by
  rw [standardBasis_apply, length_simple, pow_one, Tw_simple]

/-- When lengths add, the product is the standard basis vector at the group product. -/
theorem standardBasis_mul_standardBasis {u w : W}
    (h : cs.length (u * w) = cs.length u + cs.length w) :
    standardBasis v cs u * standardBasis v cs w = standardBasis v cs (u * w) := by
  simp only [standardBasis_apply, smul_mul_smul_comm, Tw_mul_Tw h, h, pow_add]

/-- The standard basis vector at `w` is the product of the standard generators along every
reduced expression of `w`. -/
theorem standardBasis_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    standardBasis v cs (cs.wordProd ω) =
      (ω.map fun i => standardBasis v cs (cs.simple i)).prod := by
  simp only [standardBasis_apply, hω.eq, Tw_wordProd hω, length_simple, pow_one, Tw_simple]
  simpa [Function.comp_def] using List.smul_prod (ω.map (T M ((v : R) - ↑v⁻¹))) v

/-- Every standard basis vector is invertible. -/
theorem isUnit_standardBasis (w : W) : IsUnit (standardBasis v cs w) := by
  rw [standardBasis_apply]
  exact IsUnit.smul _ (isUnit_Tw _ cs w)

/-- Each standard generator satisfies the quadratic relation at `q = v²`. -/
theorem standardBasis_quadratic (i : B) :
    (standardBasis v cs (cs.simple i) - algebraMap R _ ((v : R) ^ 2)) *
      (standardBasis v cs (cs.simple i) + 1) = 0 := by
  rw [standardBasis_simple, smul_quadratic_iff, T_mul_self]

/-- The square of a standard generator is `(q - 1) • Tₛ + q` at `q = v²`. -/
@[simp]
theorem standardBasis_simple_mul_self (i : B) :
    standardBasis v cs (cs.simple i) * standardBasis v cs (cs.simple i) =
      ((v : R) ^ 2 - 1) • standardBasis v cs (cs.simple i) + algebraMap R _ ((v : R) ^ 2) := by
  have h := TauCeti.sub_algebraMap_mul_add_algebraMap_eq_zero_iff ((v : R) ^ 2) 1
    (standardBasis v cs (cs.simple i))
  rw [map_one, mul_one] at h
  exact h.mp (standardBasis_quadratic v cs i)

/-- The products of the standard generators along the two braid words agree. -/
theorem standardBasis_braid (i j : B) :
    ((braidWord M i j).map (fun k => standardBasis v cs (cs.simple k))).prod =
      ((braidWord M j i).map (fun k => standardBasis v cs (cs.simple k))).prod := by
  simp only [standardBasis_simple]
  have h := (TauCeti.ArtinGroup.isLiftable_iff M _).mpr
    (prod_map_T_braidWord M ((v : R) - ↑v⁻¹))
  exact (TauCeti.ArtinGroup.isLiftable_iff M _).mp (h.smul v) i j

variable {A : Type*}

variable [Ring A] [Algebra R A] in
/-- The lift for a family satisfying the quadratic and braid relations sends each standard
generator to the prescribed value. -/
@[simp]
theorem liftStandard_simple (f : B → A) (hself hbraid) (i : B) :
    liftStandard v f hself hbraid (standardBasis v cs (cs.simple i)) = f i := by
  rw [standardBasis_simple, AlgHom.map_smul_of_tower, liftStandard_T, smul_inv_smul]

variable [Semiring A] [Algebra R A] in
/-- Two algebra maps agreeing on the standard generators agree everywhere. -/
theorem standardBasis_hom_ext {F G : M.HeckeAlgebra ((v : R) - ↑v⁻¹) →ₐ[R] A}
    (h : ∀ i, F (standardBasis v cs (cs.simple i)) = G (standardBasis v cs (cs.simple i))) :
    F = G := by
  apply hom_ext
  intro i
  specialize h i
  rw [standardBasis_simple, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower] at h
  exact smul_left_cancel v h

end CoxeterMatrix.HeckeAlgebra
