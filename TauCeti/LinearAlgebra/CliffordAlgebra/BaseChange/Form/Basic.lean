/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# Clifford algebras under base change of coefficients

Let `q` be a quadratic form on `R^n` and `A` a commutative `R`-algebra, and let
`q_A = QuadraticForm.baseChangeForm q A` be the form on `A^n` with the same coefficients; nothing
assumes `2` invertible. The inclusion `R^n → A^n` sends `q` to `q_A`
(`QuadraticForm.baseChangeForm_algebraMap_comp`), so it induces a morphism of `R`-algebras
`CliffordAlgebra.baseChangeHom q A : C(q) → C(q_A)` with `ι(x) ↦ ι(x_A)`. This is the
characteristic-free analogue of Mathlib's `CliffordAlgebra.ofBaseChangeAux`, which is stated for
Mathlib's `QuadraticForm.baseChange` and so needs `2` invertible. It preserves the `ℤ/2`-grading
and commutes with the grade involution and with `reverse`, and `ι(A^n)` is the `A`-span of the
images of the coordinate vectors.

## Main results

* `CliffordAlgebra.baseChangeHom`: the algebra morphism `C(q) → C(q_A)`, with
  `CliffordAlgebra.baseChangeHom_ι`.
* `CliffordAlgebra.ι_eq_sum_smul_baseChangeHom`: every vector of `ι(A^n)` is an `A`-linear
  combination of images of the coordinate vectors.
* `CliffordAlgebra.baseChangeHom_mem_evenOdd`, `CliffordAlgebra.baseChangeHom_mem_even`: it
  preserves the `ℤ/2`-grading and the even part.
* `CliffordAlgebra.baseChangeHom_involute`, `CliffordAlgebra.baseChangeHom_reverse`: it commutes
  with the grade involution and with `reverse`.
* `CliffordAlgebra.involute_baseChangeHom_mul_ι_eq_ι_mul`: the condition
  `involute x * ι v = ι v * x` for all vectors passes to scalar extensions.
* `CliffordAlgebra.baseChangeHom_self`, `CliffordAlgebra.baseChangeHom_baseChangeHom`:
  functoriality in `A`. Over `A = R` it is the identity, and for a tower `R → A → B` the
  composite `C(q) → C(q_A) → C((q_A)_B)` is `C(q) → C(q_B)`, both up to the identification of
  equal forms (`QuadraticMap.IsometryEquiv.ofEq`), since `q_R = q` and `(q_A)_B = q_B` are
  equalities of forms, not of types.
-/

public section

namespace CliffordAlgebra

open QuadraticForm (baseChangeForm baseChangeForm_algebraMap_comp)

variable {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] (q : QuadraticForm R (n → R))
  (A : Type*) [CommRing A] [Algebra R A]

/-- The morphism of `R`-algebras `C(q) → C(q_A)` induced by the inclusion `R^n → A^n`. This is the
analogue of Mathlib's `CliffordAlgebra.ofBaseChangeAux` for `QuadraticForm.baseChangeForm`, which
needs no hypothesis on `2`. -/
noncomputable def baseChangeHom : CliffordAlgebra q →ₐ[R] CliffordAlgebra (baseChangeForm q A) :=
  lift q ⟨(CliffordAlgebra.ι (baseChangeForm q A)).restrictScalars R ∘ₗ
      (Algebra.linearMap R A).compLeft n,
    fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        funext (LinearMap.compLeft_apply _ n x), Algebra.coe_linearMap, ι_sq_scalar,
        baseChangeForm_algebraMap_comp, ← IsScalarTower.algebraMap_apply]⟩

variable {q A}

/-- `baseChangeHom` sends `ι(x)` to `ι(x_A)`. -/
@[simp]
theorem baseChangeHom_ι (x : n → R) :
    baseChangeHom q A (CliffordAlgebra.ι q x) =
      CliffordAlgebra.ι (baseChangeForm q A) (algebraMap R A ∘ x) := by
  rw [baseChangeHom, lift_ι_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    funext (LinearMap.compLeft_apply _ n x), Algebra.coe_linearMap]

/-- Every vector of `ι(A^n)` is an `A`-linear combination of images of vectors of `ι(R^n)`: of the
coordinate vectors. -/
theorem ι_eq_sum_smul_baseChangeHom (m : n → A) :
    CliffordAlgebra.ι (baseChangeForm q A) m =
      ∑ i, m i • baseChangeHom q A (CliffordAlgebra.ι q (Pi.single i 1)) := by
  conv_lhs => rw [pi_eq_sum_univ m]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, baseChangeHom_ι]
  congr 2
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj, Ne.symm hj]

/-- `baseChangeHom` preserves the parity-`i` part. -/
theorem baseChangeHom_mem_evenOdd {i : ZMod 2} {x : CliffordAlgebra q} (hx : x ∈ evenOdd q i) :
    baseChangeHom q A x ∈ evenOdd (baseChangeForm q A) i := by
  induction x, hx using evenOdd_induction with
  | range_ι_pow v hv =>
    obtain rfl | rfl := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) i
    · rw [ZMod.val_zero, pow_zero, Submodule.mem_one] at hv
      obtain ⟨r, rfl⟩ := hv
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R A]
      exact SetLike.algebraMap_mem_graded _ _
    · rw [ZMod.val_one, pow_one] at hv
      obtain ⟨m, rfl⟩ := hv
      rw [baseChangeHom_ι]
      exact ι_mem_evenOdd_one _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, baseChangeHom_ι, baseChangeHom_ι]
    simpa only [zero_add] using SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero _ _ _) hx

/-- `baseChangeHom` preserves the even part. -/
theorem baseChangeHom_mem_even {x : CliffordAlgebra q} (hx : x ∈ even q) :
    baseChangeHom q A x ∈ even (baseChangeForm q A) := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hx ⊢
  exact baseChangeHom_mem_evenOdd hx

/-- `baseChangeHom` commutes with the grade involution. -/
theorem baseChangeHom_involute (x : CliffordAlgebra q) :
    baseChangeHom q A (involute x) = involute (baseChangeHom q A x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, IsScalarTower.algebraMap_apply R A (CliffordAlgebra _)]
  | ι x => rw [involute_ι, map_neg, baseChangeHom_ι, involute_ι]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The twisted commutation of a Clifford element with the vectors passes to scalar extensions**:
if `α(x) ι(v) = ι(v) x` for every vector `v`, where `α` is the grade involution, then the image of
`x` in `C(q_A)` satisfies the same for the vectors with coordinates in `A`. -/
theorem involute_baseChangeHom_mul_ι_eq_ι_mul {x : CliffordAlgebra q}
    (hx : ∀ v, involute x * ι q v = ι q v * x) (v : n → A) :
    involute (baseChangeHom q A x) * ι (baseChangeForm q A) v =
      ι (baseChangeForm q A) v * baseChangeHom q A x := by
  simp only [ι_eq_sum_smul_baseChangeHom v, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, ← baseChangeHom_involute, ← map_mul, hx]

/-- `baseChangeHom` commutes with `reverse`. -/
theorem baseChangeHom_reverse (x : CliffordAlgebra q) :
    baseChangeHom q A (reverse x) = reverse (baseChangeHom q A x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply R A, reverse.commutes]
  | ι x => rw [reverse_ι, baseChangeHom_ι, reverse_ι]
  | mul x y hx hy => rw [reverse.map_mul, map_mul, map_mul, hx, hy, reverse.map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Base change over `R` itself is the identity**, up to the identification of the equal
forms `q` and `q_R`. -/
theorem baseChangeHom_self (x : CliffordAlgebra q) :
    baseChangeHom q R x =
      equivOfIsometry (QuadraticMap.IsometryEquiv.ofEq (QuadraticForm.baseChangeForm_self q).symm)
        x := by
  rw [equivOfIsometry_apply]
  refine AlgHom.congr_fun (CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, baseChangeHom_ι, map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, QuadraticMap.IsometryEquiv.ofEq_apply,
    Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp]

/-- **Base change is transitive**: for a tower `R → A → B`, `C(q) → C(q_A) → C((q_A)_B)` is
`C(q) → C(q_B)` followed by the identification of the equal forms `q_B` and `(q_A)_B`. -/
theorem baseChangeHom_baseChangeHom (B : Type*) [CommRing B] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] (x : CliffordAlgebra q) :
    baseChangeHom (baseChangeForm q A) B (baseChangeHom q A x) =
      equivOfIsometry (QuadraticMap.IsometryEquiv.ofEq
        (QuadraticForm.baseChangeForm_baseChangeForm q A B).symm) (baseChangeHom q B x) := by
  rw [equivOfIsometry_apply]
  refine AlgHom.congr_fun (φ₁ := ((baseChangeHom (baseChangeForm q A) B).restrictScalars R).comp
      (baseChangeHom q A))
    (φ₂ := ((map (QuadraticMap.IsometryEquiv.ofEq
      (QuadraticForm.baseChangeForm_baseChangeForm q A B).symm).toIsometry).restrictScalars R).comp
        (baseChangeHom q B))
    (CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, baseChangeHom_ι, map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, QuadraticMap.IsometryEquiv.ofEq_apply,
    IsScalarTower.algebraMap_eq R A B, RingHom.coe_comp, Function.comp_assoc]

end CliffordAlgebra
