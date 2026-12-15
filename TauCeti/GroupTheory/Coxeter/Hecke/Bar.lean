/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Hecke.Reverse
import TauCeti.GroupTheory.Coxeter.Length

/-!
# The bar involution of an Iwahori–Hecke algebra

Let `σ : R →+* R` be a ring endomorphism of a commutative ring with `σ c = -c`. Over
`ℤ[v, v⁻¹]` with `c = v - v⁻¹` the motivating example is `σ v = v⁻¹`. The inverses
`T i⁻¹ = T i - c` of the generators of `M.HeckeAlgebra c` satisfy the quadratic relation with
parameter `σ c = -c`, and the braid relations, since the two sides of a braid relation are
inverted to the two sides of the reversed braid relation. Hence there is a ring
endomorphism `CoxeterMatrix.HeckeAlgebra.bar` of the Hecke algebra which is `σ`-semilinear and
sends each `T i` to `T i⁻¹`. It is an involution when `σ` is, and for a Coxeter system `cs` with
Coxeter matrix `M` it sends `T_w` to `T_(w⁻¹)⁻¹`.

Over `ℤ[v, v⁻¹]` this is the bar involution of Kazhdan and Lusztig. Its square being the identity
is the source of the inversion formula for the R-polynomials.

## Main definitions

* `CoxeterMatrix.HeckeAlgebra.bar`: the `σ`-semilinear ring endomorphism with
  `bar (T i) = T i - c`.

## Main results

* `CoxeterMatrix.HeckeAlgebra.bar_T`, `CoxeterMatrix.HeckeAlgebra.bar_algebraMap` and
  `CoxeterMatrix.HeckeAlgebra.bar_smul`: the bar map on generators and scalars.
* `CoxeterMatrix.HeckeAlgebra.bar_bar`: it is an involution when `σ` is.
* `CoxeterMatrix.HeckeAlgebra.bar_Tw`: it sends `T_w` to the inverse of `T_(w⁻¹)`.

## References

* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184, §1.
* The construction through an algebra map into the Hecke algebra with scalars acting through `σ`
  follows `TauCeti.QuantumTorus.barHom`.
-/

public section

open CoxeterSystem

namespace CoxeterMatrix.HeckeAlgebra

variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommRing R] {c : R}

/-- The inverses of the generators along a word multiply to the inverse of the product of the
generators along the reversed word. -/
private theorem prod_map_inv_unitT (l : List B) :
    (l.map fun i ↦ ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val).prod =
      ↑((l.reverse.map (unitT M c)).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map, List.map_reverse, List.reverse_reverse,
    ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

/-- The inverses of the generators satisfy the braid relations. -/
private theorem prod_map_inv_unitT_braidWord (i j : B) :
    ((braidWord M i j).map fun k ↦ ((unitT M c k)⁻¹ : (M.HeckeAlgebra c)ˣ).val).prod =
      ((braidWord M j i).map fun k ↦ ((unitT M c k)⁻¹ : (M.HeckeAlgebra c)ˣ).val).prod := by
  rw [prod_map_inv_unitT, prod_map_inv_unitT]
  congr 2
  -- The two reversed alternating products agree, being the reversals of the two sides of a
  -- braid relation.
  have h (l : List B) : ((l.reverse.map (unitT M c)).prod : M.HeckeAlgebra c) =
      reverse M c (l.map (T M c)).prod := by
    rw [← Units.coeHom_apply, map_list_prod, reverse_list_prod, List.map_map, List.map_map,
      List.map_reverse]
    simp only [Function.comp_def, Units.coeHom_apply, val_unitT, reverse_T]
  exact Units.ext <| by rw [h, h, prod_map_T_braidWord]

/-- The inverse of a generator satisfies the quadratic relation with parameter `-c`. -/
private theorem inv_unitT_mul_self (i : B) :
    ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val * ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val =
      algebraMap R _ (-c) * ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val + 1 := by
  have hT : T M c i * T M c i = algebraMap R _ c * T M c i + 1 := by
    rw [T_mul_self, Algebra.smul_def]
  have hcomm : T M c i * algebraMap R _ c = algebraMap R _ c * T M c i :=
    (Algebra.commutes c _).symm
  simp only [val_inv_unitT, sub_mul, mul_sub, hT, hcomm, map_neg, neg_mul]
  abel

variable (σ : R →+* R)

/-- The algebra structure on the Hecke algebra in which a scalar `r` acts as `σ r`. -/
private noncomputable abbrev barAlgebra : Algebra R (M.HeckeAlgebra c) :=
  ((algebraMap R (M.HeckeAlgebra c)).comp σ).toAlgebra' fun r x ↦ Algebra.commutes (σ r) x

variable {σ} (hc : σ c = -c)

/-- The bar map as an algebra map into the Hecke algebra with scalars acting through `σ`. -/
private noncomputable def barAlgHom :
    @AlgHom R (M.HeckeAlgebra c) (M.HeckeAlgebra c) _ _ _ _ (barAlgebra σ) :=
  @lift B M R _ c (M.HeckeAlgebra c) _ (barAlgebra σ)
    (fun i ↦ ((unitT M c i)⁻¹ : (M.HeckeAlgebra c)ˣ).val)
    (fun i ↦ by
      rw [RingHom.smul_toAlgebra', RingHom.comp_apply, hc]
      exact inv_unitT_mul_self i)
    prod_map_inv_unitT_braidWord

variable (σ) in
/-- **The bar involution** of the Hecke algebra `M.HeckeAlgebra c`, for a ring endomorphism `σ`
of the scalars with `σ c = -c`: the `σ`-semilinear ring endomorphism sending each generator
`T i` to its inverse `T i - c`. Over `ℤ[v, v⁻¹]` with `c = v - v⁻¹` and `σ v = v⁻¹` it is the
bar involution of Kazhdan and Lusztig. -/
noncomputable def bar : M.HeckeAlgebra c →+* M.HeckeAlgebra c :=
  @AlgHom.toRingHom _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom hc)

/-- The bar map sends each generator `T i` to its inverse `T i - c`. -/
@[simp]
theorem bar_T (i : B) : bar σ hc (T M c i) = T M c i - algebraMap R _ c := by
  unfold bar barAlgHom
  exact (@lift_T B M R _ c (M.HeckeAlgebra c) _ (barAlgebra σ) _ _ _ i).trans (val_inv_unitT M c i)

/-- The bar map acts on scalars through `σ`. -/
@[simp]
theorem bar_algebraMap (r : R) :
    bar σ hc (algebraMap R (M.HeckeAlgebra c) r) = algebraMap R _ (σ r) :=
  @AlgHom.commutes _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom hc) r

/-- The bar map is `σ`-semilinear. -/
@[simp]
theorem bar_smul (r : R) (x : M.HeckeAlgebra c) : bar σ hc (r • x) = σ r • bar σ hc x := by
  rw [Algebra.smul_def, map_mul, bar_algebraMap, ← Algebra.smul_def]

/-- The bar map is an involution when `σ` is. -/
@[simp]
theorem bar_bar (hσ : Function.Involutive σ) (x : M.HeckeAlgebra c) :
    bar σ hc (bar σ hc x) = x := by
  let F : M.HeckeAlgebra c →ₐ[R] M.HeckeAlgebra c :=
    { (bar σ hc).comp (bar σ hc) with
      commutes' := fun r ↦ by simp [hσ r] }
  have hF : F = AlgHom.id R _ := hom_ext fun i ↦ by
    simp [F, hc]
  exact AlgHom.congr_fun hF x

/-- The bar map sends `T_w` to the inverse of `T_(w⁻¹)`: along a reduced expression
`w = s i₁ ⋯ s iₖ` it sends `T_w = T i₁ ⋯ T iₖ` to `T i₁⁻¹ ⋯ T iₖ⁻¹`. -/
theorem bar_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    bar σ hc (Tw c cs w) = Ring.inverse (Tw c cs w⁻¹) := by
  induction w using cs.induction_on_rightDescent with
  | one => simp [Tw_one]
  | step w i hi ih =>
    have hws : ¬cs.IsRightDescent (w * cs.simple i) i :=
      cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    rw [inverse_Tw_inv_of_isRightDescent hi, ← ih, ← bar_T hc, ← map_mul,
      Tw_mul_T_of_not_isRightDescent hws, mul_assoc, cs.simple_mul_simple_self, mul_one]

end CoxeterMatrix.HeckeAlgebra
