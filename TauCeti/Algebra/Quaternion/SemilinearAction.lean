/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Quaternion.QuadraticSubalgebra

import Mathlib.Tactic.LinearCombination

/-!
# Right quaternionic modules from semilinear operators

Let `E = QuadraticAlgebra R a b`, with `ω² = a + b ω` and conjugation `σ`, and let
`B = ℍ[R,a,b,c] = E ⊕ j E`, with `j² = c` and `j α = σ(α) j` for `α ∈ E`. A `σ`-semilinear
operator `L` on an `E`-module `X` with `L (L x) = c x` makes `X` a right `B`-module extending its
`E`-module structure, in which right multiplication by `j` is `L`:

`x · (p + j q) = p x + q L x`.

Suppose moreover that `s : X → X → E` is `σ`-sesquilinear (conjugate-linear in the first
variable), skew-Hermitian, `s y x = -σ (s x y)`, and satisfies `s (L x) y = s (L y) x`. If `c` is
invertible, the `B`-valued form

`⟨x, y⟩ = s x y - j (c⁻¹ s (L x) y)`

is skew-Hermitian for the right `B`-action: `⟨x β, y γ⟩ = β* ⟨x, y⟩ γ` and
`⟨y, x⟩ = -⟨x, y⟩*`, where `*` is the conjugation of `B`. It vanishes at `(x, y)` exactly when
`s x y` and `s (L x) y` do, so it is nondegenerate when `s` is.

This is the linear algebra that turns the second exterior power of a four-dimensional Hermitian
space, with its conjugate-linear exterior operator, into a skew-Hermitian space of rank three over
a quaternion algebra (Ichino–Prasanna, §5.2).

## Main definitions

* `TauCeti.QuaternionAlgebra.rightAction L hL`: the right action of `ℍ[R,a,b,c]` on `X` in which
  `j` acts by `L`, as a ring homomorphism `ℍ[R,a,b,c]ᵐᵒᵖ →+* AddMonoid.End X`.
* `TauCeti.QuaternionAlgebra.skewHermitianForm c L s`: the form `s x y - j (c⁻¹ s (L x) y)`.

## Main results

* `TauCeti.QuaternionAlgebra.rightAction_op_ofQuadraticAlgebra`,
  `TauCeti.QuaternionAlgebra.rightAction_op_j`: `E` acts through its module structure and `j`
  acts by `L`.
* `TauCeti.QuaternionAlgebra.rightAction_apply`: `x · (p + j q) = p x + q L x`.
* `TauCeti.QuaternionAlgebra.skewHermitianForm_rightAction_right`: `⟨x, y γ⟩ = ⟨x, y⟩ γ`.
* `TauCeti.QuaternionAlgebra.skewHermitianForm_swap`: `⟨y, x⟩ = -⟨x, y⟩*`.
* `TauCeti.QuaternionAlgebra.skewHermitianForm_rightAction_left`: `⟨x β, y⟩ = β* ⟨x, y⟩`.
* `TauCeti.QuaternionAlgebra.skewHermitianForm_eq_zero_iff`: `⟨x, y⟩ = 0` exactly when
  `s x y = 0` and `s (L x) y = 0`.
* `TauCeti.QuaternionAlgebra.forall_skewHermitianForm_eq_zero_iff`: the form is left
  nondegenerate when `s` is.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, §5.2,
  (5.6).
-/

public section

open scoped Quaternion QuadraticAlgebra

namespace TauCeti

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra MulOpposite

variable {R : Type*} [CommRing R] {a b c : R}

local notation "E" => QuadraticAlgebra R a b

/-- The quaternion `j = ⟨0, 0, 1, 0⟩` of `ℍ[R,a,b,c]`. -/
local notation "𝐣" => (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c])

/-! ### The right action -/

variable {X : Type*} [AddCommGroup X] [Module (QuadraticAlgebra R a b) X]

section Aux

variable [Module R X] [IsScalarTower R (QuadraticAlgebra R a b) X]

omit [Module (QuadraticAlgebra R a b) X] in
/-- The conjugation of `E` fixes the scalars of `R`. -/
private theorem starRingEnd_algebraMap (r : R) :
    starRingEnd E (algebraMap R E r) = algebraMap R E r :=
  QuadraticAlgebra.starAlgEquiv.commutes r

/-- The quaternion basis `i = ω`, `j = L` of `(End_R X)ᵐᵒᵖ`. -/
private def basisAux (L : X →ₛₗ[starRingEnd E] X) (hL : ∀ x, L (L x) = algebraMap R E c • x) :
    Basis (Module.End R X)ᵐᵒᵖ a b c where
  i := op (Algebra.lsmul R R X (ω : E))
  j := op (L.toLinearMapOfMapAlgebraMap starRingEnd_algebraMap)
  k := op (L.toLinearMapOfMapAlgebraMap starRingEnd_algebraMap * Algebra.lsmul R R X (ω : E))
  i_mul_i := by
    rw [← op_mul, ← map_mul]
    refine unop_injective (LinearMap.ext fun x ↦ ?_)
    have : (ω : E) * ω = algebraMap R E a + b • ω := by ext <;> simp
    simp [this]
  j_mul_j := by
    rw [← op_mul]
    refine unop_injective (LinearMap.ext fun x ↦ ?_)
    simp [hL]
  i_mul_j := by rw [← op_mul]
  j_mul_i := by
    rw [← op_mul, ← op_smul, ← op_sub]
    congr 1
    refine LinearMap.ext fun x ↦ ?_
    have : (ω : E) = algebraMap R E b - star ω := by ext <;> simp
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply]
    conv_lhs => rw [this]
    simp [L.map_smulₛₗ, starRingEnd_apply]

end Aux

/-- The right action of `ℍ[R,a,b,c]` on an `E`-module `X` in which `j` acts by a
`σ`-semilinear operator `L` with `L (L x) = c x`, and `E ⊆ ℍ[R,a,b,c]` acts through the
`E`-module structure: `x · (p + j q) = p x + q L x`. -/
noncomputable def rightAction (L : X →ₛₗ[starRingEnd E] X)
    (hL : ∀ x, L (L x) = algebraMap R E c • x) : ℍ[R,a,b,c]ᵐᵒᵖ →+* AddMonoid.End X :=
  letI : Module R X := Module.compHom X (algebraMap R E)
  haveI : IsScalarTower R E X := .of_algebraMap_smul fun _ _ ↦ rfl
  { toFun x := ((basisAux L hL).liftHom (unop x)).unop.toAddMonoidHom
    map_one' := by rw [unop_one, map_one, unop_one]; rfl
    map_mul' x y := by rw [unop_mul, map_mul, unop_mul]; rfl
    map_zero' := by rw [unop_zero, map_zero, unop_zero]; rfl
    map_add' x y := by rw [unop_add, map_add, unop_add]; rfl }

variable (L : X →ₛₗ[starRingEnd (QuadraticAlgebra R a b)] X)
  (hL : ∀ x, L (L x) = algebraMap R (QuadraticAlgebra R a b) c • x)

/-- Unfolding `rightAction` through the quaternion basis `i = ω`, `j = L` of `(End_R X)ᵐᵒᵖ`, for
`X` regarded as an `R`-module through `E`. -/
private theorem rightAction_apply_aux (y : ℍ[R,a,b,c]) (x : X) :
    letI : Module R X := Module.compHom X (algebraMap R E)
    haveI : IsScalarTower R E X := .of_algebraMap_smul fun _ _ ↦ rfl
    rightAction L hL (op y) x = ((basisAux L hL).liftHom y).unop x :=
  rfl

/-- The quadratic subalgebra acts through the `E`-module structure. -/
@[simp]
theorem rightAction_op_ofQuadraticAlgebra (z : E) (x : X) :
    rightAction L hL (op (ofQuadraticAlgebra c z)) x = z • x := by
  let : Module R X := Module.compHom X (algebraMap R E)
  have : IsScalarTower R E X := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [rightAction_apply_aux]
  conv_rhs => rw [show z = algebraMap R E z.re + z.im • ω by ext <;> simp]
  simp [Basis.lift, basisAux, ofQuadraticAlgebra_apply, add_smul, smul_assoc]

/-- The quaternion `j` acts by `L`. -/
@[simp]
theorem rightAction_op_j (x : X) : rightAction L hL (op 𝐣) x = L x := by
  let : Module R X := Module.compHom X (algebraMap R E)
  have : IsScalarTower R E X := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [rightAction_apply_aux]
  simp [Basis.lift, basisAux]

/-- **The right action in coordinates**: `x · (p + j q) = p x + q L x`, where `p = re + imI i`
and `q = (imJ + b imK) - imK i`. -/
theorem rightAction_apply (y : ℍ[R,a,b,c]) (x : X) :
    rightAction L hL (op y) x =
      (⟨y.re, y.imI⟩ : E) • x + (⟨y.imJ + b * y.imK, -y.imK⟩ : E) • L x := by
  conv_lhs => rw [eq_ofQuadraticAlgebra_add_j_mul c y]
  rw [op_add, op_mul, map_add, map_mul]
  -- Addition and multiplication in `AddMonoid.End X` are pointwise addition and composition.
  calc _ = rightAction L hL (op (ofQuadraticAlgebra c ⟨y.re, y.imI⟩)) x +
        rightAction L hL (op (ofQuadraticAlgebra c ⟨y.imJ + b * y.imK, -y.imK⟩))
          (rightAction L hL (op 𝐣) x) := rfl
    _ = _ := by
      rw [rightAction_op_ofQuadraticAlgebra, rightAction_op_ofQuadraticAlgebra, rightAction_op_j]

/-! ### The skew-Hermitian form -/

variable [Invertible c]
  (s : X →ₛₗ[starRingEnd (QuadraticAlgebra R a b)] X →ₗ[QuadraticAlgebra R a b]
    QuadraticAlgebra R a b)

variable (c) in
/-- The `ℍ[R,a,b,c]`-valued form `⟨x, y⟩ = s x y - j (c⁻¹ s (L x) y)` attached to a
`σ`-sesquilinear form `s` on `X` and a `σ`-semilinear operator `L`. When `L (L x) = c x`, `s` is
skew-Hermitian and `s (L x) y = s (L y) x`, it is skew-Hermitian for the right action
`TauCeti.QuaternionAlgebra.rightAction L hL`. -/
noncomputable def skewHermitianForm : X →+ X →+ ℍ[R,a,b,c] where
  toFun x :=
    { toFun y := ofQuadraticAlgebra c (s x y) - 𝐣 * ofQuadraticAlgebra c (⅟c • s (L x) y)
      map_zero' := by simp
      map_add' y y' := by simp only [map_add, smul_add, mul_add]; abel }
  map_zero' := AddMonoidHom.ext fun y ↦ by simp
  map_add' x x' := AddMonoidHom.ext fun y ↦ by simp [mul_add]; abel

variable (c) in
/-- The `E`-component of `⟨x, y⟩` is `s x y`, and its `j`-component is `-c⁻¹ s (L x) y`. -/
theorem skewHermitianForm_apply (x y : X) :
    skewHermitianForm c L s x y =
      ofQuadraticAlgebra c (s x y) - 𝐣 * ofQuadraticAlgebra c (⅟c • s (L x) y) :=
  (rfl)

/-- `⟨x, z y⟩ = ⟨x, y⟩ z` for `z ∈ E`. -/
theorem skewHermitianForm_smul_right (x y : X) (z : E) :
    skewHermitianForm c L s x (z • y) = skewHermitianForm c L s x y * ofQuadraticAlgebra c z := by
  simp only [skewHermitianForm_apply, map_smul, smul_eq_mul, sub_mul, mul_assoc, ← map_mul,
    mul_comm z, smul_mul_assoc]

variable {L s}

/-- **Sesquilinearity on the right**: `⟨x, y γ⟩ = ⟨x, y⟩ γ`. -/
theorem skewHermitianForm_rightAction_right (hs : ∀ x y, s y x = -star (s x y))
    (hsL : ∀ x y, s (L x) y = s (L y) x) (x y : X) (γ : ℍ[R,a,b,c]) :
    skewHermitianForm c L s x (rightAction L hL (op γ) y) = skewHermitianForm c L s x y * γ := by
  have hj : skewHermitianForm c L s x (L y) = skewHermitianForm c L s x y * 𝐣 := by
    have h₁ : s x (L y) = -star (s (L x) y) := by rw [hs, hsL]
    have h₂ : s (L x) (L y) = -(c • star (s x y)) := by
      rw [hsL, hL, LinearMap.map_smulₛₗ₂, starRingEnd_algebraMap, smul_eq_mul, hs, mul_neg,
        ← Algebra.smul_def]
    rw [skewHermitianForm_apply, skewHermitianForm_apply, h₁, h₂]
    simp only [map_neg, map_smul, smul_neg, smul_smul, invOf_mul_self, one_smul, sub_mul,
      ofQuadraticAlgebra_mul_j, mul_neg, mul_smul_comm, smul_mul_assoc,
      j_mul_ofQuadraticAlgebra_mul_j]
    abel
  rw [rightAction_apply, map_add, skewHermitianForm_smul_right, skewHermitianForm_smul_right, hj,
    mul_assoc, ← mul_add, ← eq_ofQuadraticAlgebra_add_j_mul c]

/-- **Skew-Hermitian symmetry**: `⟨y, x⟩ = -⟨x, y⟩*`. -/
theorem skewHermitianForm_swap (hs : ∀ x y, s y x = -star (s x y))
    (hsL : ∀ x y, s (L x) y = s (L y) x) (x y : X) :
    skewHermitianForm c L s y x = -star (skewHermitianForm c L s x y) := by
  rw [skewHermitianForm_apply, skewHermitianForm_apply, hs x y, ← hsL x y, star_sub,
    star_ofQuadraticAlgebra, star_j_mul_ofQuadraticAlgebra, map_neg]
  abel

/-- **Sesquilinearity on the left**: `⟨x β, y⟩ = β* ⟨x, y⟩`. -/
theorem skewHermitianForm_rightAction_left (hs : ∀ x y, s y x = -star (s x y))
    (hsL : ∀ x y, s (L x) y = s (L y) x) (x y : X) (β : ℍ[R,a,b,c]) :
    skewHermitianForm c L s (rightAction L hL (op β) x) y =
      star β * skewHermitianForm c L s x y := by
  rw [skewHermitianForm_swap hs hsL, skewHermitianForm_rightAction_right hL hs hsL,
    star_mul, skewHermitianForm_swap hs hsL x y, star_neg, star_star, mul_neg, neg_neg]

/-- `⟨x, y⟩` vanishes exactly when `s x y` and `s (L x) y` do. -/
theorem skewHermitianForm_eq_zero_iff (x y : X) :
    skewHermitianForm c L s x y = 0 ↔ s x y = 0 ∧ s (L x) y = 0 := by
  rw [skewHermitianForm_apply, sub_eq_add_neg, ← mul_neg, ← map_neg,
    ofQuadraticAlgebra_add_j_mul_eq_zero_iff, neg_eq_zero,
    (isUnit_of_invertible (⅟c)).smul_eq_zero]

/-- **Nondegeneracy**: if `s` is left nondegenerate, then so is `⟨·, ·⟩`: `⟨x, y⟩ = 0` for all `y`
only when `x = 0`. -/
theorem forall_skewHermitianForm_eq_zero_iff (hs : s.SeparatingLeft) (x : X) :
    (∀ y, skewHermitianForm c L s x y = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ hs x fun y ↦ ((skewHermitianForm_eq_zero_iff x y).1 (h y)).1, ?_⟩
  rintro rfl y
  simp

end QuaternionAlgebra

end TauCeti
