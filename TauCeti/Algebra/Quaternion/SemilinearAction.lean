/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Quaternion.QuadraticSubalgebra

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Module.LinearMap.Semilinear.Collinear
import TauCeti.Algebra.QuadraticAlgebra.Star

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

Replacing `L` by `σ(z) L` for a unit `z ∈ E` replaces `c` by `N(z) c`. The two structures
correspond under the isomorphism `TauCeti.QuaternionAlgebra.normMulEquiv` from `ℍ[R,a,b,N(z) c]`
to `ℍ[R,a,b,c]` sending `j` to `z j`: the actions agree, and the forms correspond.

When `E` is a field with `σ ≠ id` and `c ≠ 0`, a finite-dimensional `X` of dimension `2 r` over
`E` is free of rank `r` as a right `B`-module. Vectors `v₁, …, v_r` such that the `v_i` and `L v_i`
are independent over `E` are chosen one at a time. A nonzero `σ`-semilinear map always moves some
vector off its own line (`LinearMap.exists_linearIndependent_pair_apply`), and one passes to the
quotient by the `L`-stable plane spanned by `v` and `L v`.

This is the linear algebra that turns the second exterior power of a four-dimensional Hermitian
space, with its conjugate-linear exterior operator, into a skew-Hermitian space over a quaternion
algebra (Ichino–Prasanna, §5.2).

## Main definitions

* `TauCeti.QuaternionAlgebra.rightAction L hL`: the right action of `ℍ[R,a,b,c]` on `X` in which
  `j` acts by `L`, as a ring homomorphism `ℍ[R,a,b,c]ᵐᵒᵖ →+* AddMonoid.End X`.
* `TauCeti.QuaternionAlgebra.skewHermitianForm c L s`: the form `s x y - j (c⁻¹ s (L x) y)`.
* `TauCeti.QuaternionAlgebra.rightModule L hL`: `X` as a module over `ℍ[R,a,b,c]ᵐᵒᵖ` through
  `rightAction L hL`.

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
* `TauCeti.QuaternionAlgebra.rightAction_normMulEquiv`,
  `TauCeti.QuaternionAlgebra.normMulEquiv_skewHermitianForm`: rescaling `L` by `σ(z)` corresponds
  to `normMulEquiv` on the action and on the form.
* `TauCeti.QuaternionAlgebra.nonempty_basis_rightModule`: if `E` is a field, `σ ≠ id` and
  `c ≠ 0`, an `E`-space of dimension `2 r` is a free right `B`-module of rank `r`.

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

/-- The quaternion basis `i = ω`, `j = L` of `(End_R X)ᵐᵒᵖ`. -/
private def basisAux (L : X →ₛₗ[starRingEnd E] X) (hL : ∀ x, L (L x) = algebraMap R E c • x) :
    Basis (Module.End R X)ᵐᵒᵖ a b c where
  i := op (Algebra.lsmul R R X (ω : E))
  j := op (L.toLinearMapOfMapAlgebraMap QuadraticAlgebra.star_algebraMap)
  k := op (L.toLinearMapOfMapAlgebraMap QuadraticAlgebra.star_algebraMap *
    Algebra.lsmul R R X (ω : E))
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
    simp [L.map_smulₛₗ, starRingEnd_apply, sub_smul]

end Aux

/-- The right action of `ℍ[R,a,b,c]` on an `E`-module `X` in which `j` acts by a
`σ`-semilinear operator `L` with `L (L x) = c x`, and `E ⊆ ℍ[R,a,b,c]` acts through the
`E`-module structure: `x · (p + j q) = p x + q L x`. -/
noncomputable def rightAction (L : X →ₛₗ[starRingEnd E] X)
    (hL : ∀ x, L (L x) = algebraMap R E c • x) : ℍ[R,a,b,c]ᵐᵒᵖ →+* AddMonoid.End X :=
  letI : Module R X := Module.compHom X (algebraMap R E)
  haveI : IsScalarTower R E X := .of_algebraMap_smul fun _ _ ↦ rfl
  (Module.toAddMonoidEnd (Module.End R X) X).comp
    ((RingEquiv.opOp (Module.End R X)).symm.toRingHom.comp
      (RingHom.op (basisAux L hL).liftHom.toRingHom))

variable (L : X →ₛₗ[starRingEnd (QuadraticAlgebra R a b)] X)
  (hL : ∀ x, L (L x) = algebraMap R (QuadraticAlgebra R a b) c • x)

/-- Unfolding `rightAction` through the quaternion basis `i = ω`, `j = L` of `(End_R X)ᵐᵒᵖ`, for
`X` regarded as an `R`-module through `E`. -/
private theorem rightAction_apply_aux (y : ℍ[R,a,b,c]) (x : X) :
    letI : Module R X := Module.compHom X (algebraMap R E)
    haveI : IsScalarTower R E X := .of_algebraMap_smul fun _ _ ↦ rfl
    rightAction L hL (op y) x = ((basisAux L hL).liftHom y).unop x :=
  -- `rightAction` is a composite of ring homomorphisms, the last of which sends an endomorphism to
  -- its action `f • x`, which is `f x` by definition (`Module.End.smul_def`).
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

/-- `x · (p + j q) = p x + q L x` for `p, q ∈ E`. -/
theorem rightAction_op_ofQuadraticAlgebra_add_j_mul (p q : E) (x : X) :
    rightAction L hL (op (ofQuadraticAlgebra c p + 𝐣 * ofQuadraticAlgebra c q)) x =
      p • x + q • L x := by
  rw [op_add, op_mul, map_add, map_mul]
  -- Addition and multiplication in `AddMonoid.End X` are pointwise addition and composition.
  calc _ = rightAction L hL (op (ofQuadraticAlgebra c p)) x +
        rightAction L hL (op (ofQuadraticAlgebra c q)) (rightAction L hL (op 𝐣) x) := rfl
    _ = _ := by
      rw [rightAction_op_ofQuadraticAlgebra, rightAction_op_ofQuadraticAlgebra, rightAction_op_j]

/-- **The right action in coordinates**: `x · (p + j q) = p x + q L x`, where `p = re + imI i`
and `q = (imJ + b imK) - imK i`. -/
theorem rightAction_apply (y : ℍ[R,a,b,c]) (x : X) :
    rightAction L hL (op y) x =
      (⟨y.re, y.imI⟩ : E) • x + (⟨y.imJ + b * y.imK, -y.imK⟩ : E) • L x := by
  conv_lhs => rw [eq_ofQuadraticAlgebra_add_j_mul c y]
  exact rightAction_op_ofQuadraticAlgebra_add_j_mul L hL _ _ x

/-- `X` as a right `ℍ[R,a,b,c]`-module, that is, a module over the opposite ring, through
`TauCeti.QuaternionAlgebra.rightAction L hL`. It is not an instance, since it depends on `L`. -/
noncomputable abbrev rightModule : Module ℍ[R,a,b,c]ᵐᵒᵖ X :=
  Module.compHom X (rightAction L hL)

/-- The scalar action of `TauCeti.QuaternionAlgebra.rightModule L hL` is the right action. -/
theorem rightModule_smul (y : ℍ[R,a,b,c]ᵐᵒᵖ) (x : X) :
    letI := rightModule L hL
    y • x = rightAction L hL y x :=
  rfl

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
  map_add' x x' := AddMonoidHom.ext fun y ↦ by
    simp only [map_add, LinearMap.add_apply, smul_add, map_smul, mul_add, Algebra.mul_smul_comm,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_apply]
    abel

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
      rw [hsL, hL, LinearMap.map_smulₛₗ₂, starRingEnd_apply, QuadraticAlgebra.star_algebraMap,
        smul_eq_mul, hs, mul_neg, ← Algebra.smul_def]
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

/-! ### Rescaling the operator -/

section Rescale

variable (z : (QuadraticAlgebra R a b)ˣ) {L' : X →ₛₗ[starRingEnd (QuadraticAlgebra R a b)] X}
  (hL' : ∀ x, L' (L' x) =
    algebraMap R (QuadraticAlgebra R a b) ((z : QuadraticAlgebra R a b).norm * c) • x)

omit [Invertible c] in
/-- **Rescaling the operator, for the action**: if `L' = σ(z) L` for a unit `z ∈ E`, so that
`L' ∘ L' = N(z) c`, then the right action of `ℍ[R,a,b,N(z) c]` through `L'` is the right action of
`ℍ[R,a,b,c]` through `L` composed with `TauCeti.QuaternionAlgebra.normMulEquiv`, which sends
`j` to `z j`. -/
theorem rightAction_normMulEquiv (hzL : ∀ x, L' x = star (z : E) • L x)
    (y : ℍ[R,a,b,(z : E).norm * c]) (x : X) :
    rightAction L hL (op (normMulEquiv a b c z y)) x = rightAction L' hL' (op y) x := by
  rw [eq_ofQuadraticAlgebra_add_j_mul _ y, map_add, map_mul, normMulEquiv_ofQuadraticAlgebra,
    normMulEquiv_ofQuadraticAlgebra, normMulEquiv_apply_j_eq_ofQuadraticAlgebra_mul,
    ofQuadraticAlgebra_mul_j, mul_assoc, ← map_mul, rightAction_op_ofQuadraticAlgebra_add_j_mul,
    rightAction_op_ofQuadraticAlgebra_add_j_mul, hzL, smul_smul, mul_comm (star _)]

/-- **Rescaling the operator, for the form**: if `L' = σ(z) L` for a unit `z ∈ E`, then
`TauCeti.QuaternionAlgebra.normMulEquiv` carries the `ℍ[R,a,b,N(z) c]`-valued form built from `L'`
to the `ℍ[R,a,b,c]`-valued form built from `L`. Together with
`TauCeti.QuaternionAlgebra.rightAction_normMulEquiv`, the identity of `X` is an isometry between
the two quaternionic structures, transported along `normMulEquiv`. -/
theorem normMulEquiv_skewHermitianForm [Invertible ((z : E).norm * c)]
    (hzL : ∀ x, L' x = star (z : E) • L x) (x y : X) :
    normMulEquiv a b c z (skewHermitianForm ((z : E).norm * c) L' s x y) =
      skewHermitianForm c L s x y := by
  have hinv : ⅟((z : E).norm * c) * (z : E).norm = ⅟c :=
    (invOf_eq_left_inv (by rw [mul_assoc, invOf_mul_self])).symm
  rw [skewHermitianForm_apply, skewHermitianForm_apply, map_sub, map_mul,
    normMulEquiv_ofQuadraticAlgebra, normMulEquiv_ofQuadraticAlgebra,
    normMulEquiv_apply_j_eq_ofQuadraticAlgebra_mul, ofQuadraticAlgebra_mul_j, mul_assoc, ← map_mul,
    hzL, LinearMap.map_smulₛₗ₂, starRingEnd_apply, star_star, smul_eq_mul, mul_smul_comm,
    ← mul_assoc, mul_comm (star _), ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← Algebra.smul_def, smul_smul, hinv]

end Rescale

end QuaternionAlgebra

/-! ### Freeness -/

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra MulOpposite Module Submodule

universe u

variable {K : Type*} [Field K] {a b c : K} [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]

omit [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] in
/-- Reindexing the family `x₀, f x₀, v₁, …, v_r, f v₁, …, f v_r` as `w, f ∘ w` for
`w = (x₀, v₁, …, v_r)` preserves linear independence. -/
private theorem linearIndependent_sumElim_cons {X : Type*} [AddCommGroup X]
    [Module (QuadraticAlgebra K a b) X] {f : X → X} {x₀ : X} {r : ℕ} {v : Fin r → X}
    (h : LinearIndependent (QuadraticAlgebra K a b)
      (Sum.elim (fun i : Fin 2 ↦ ![x₀, f x₀] i) (Sum.elim v (f ∘ v)))) :
    LinearIndependent (QuadraticAlgebra K a b)
      (Sum.elim (Fin.cons x₀ v : Fin (r + 1) → X) (f ∘ Fin.cons x₀ v)) := by
  let φ : Fin (r + 1) ⊕ Fin (r + 1) → Fin 2 ⊕ (Fin r ⊕ Fin r) :=
    Sum.elim (Fin.cons (.inl 0) (.inr ∘ .inl)) (Fin.cons (.inl 1) (.inr ∘ .inr))
  have hφ : Function.Injective φ := by
    rintro (i | i) (j | j) h <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp_all [φ]
  convert h.comp φ hφ using 1
  ext (i | i) <;> cases i using Fin.cases <;> simp [φ]

/-- If `σ ≠ id` and `c ≠ 0`, then a finite-dimensional `E`-space `X` of dimension `2 r` with a
`σ`-semilinear `L`, `L ∘ L = c`, has vectors `v₁, …, v_r` such that the `v_i` and the `L v_i`
are linearly independent over `E`. One finds `v` with `v` and `L v` independent, and passes to the
quotient by the `L`-stable plane they span. -/
private theorem exists_linearIndependent_sumElim
    (hσ : starRingEnd (QuadraticAlgebra K a b) ≠ RingHom.id _) (hc : c ≠ 0) (r : ℕ) :
    ∀ {X : Type u} [AddCommGroup X] [Module (QuadraticAlgebra K a b) X]
      [Module.Finite (QuadraticAlgebra K a b) X]
      (L : X →ₛₗ[starRingEnd (QuadraticAlgebra K a b)] X),
      (∀ x, L (L x) = algebraMap K (QuadraticAlgebra K a b) c • x) →
      finrank (QuadraticAlgebra K a b) X = 2 * r →
      ∃ v : Fin r → X, LinearIndependent (QuadraticAlgebra K a b) (Sum.elim v (L ∘ v)) := by
  induction r with
  | zero =>
    intro X _ _ _ L _ _
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ r ih =>
    intro X _ _ _ L hL hX
    have hc' : algebraMap K (QuadraticAlgebra K a b) c ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hc
    have hL0 : L ≠ 0 := by
      have : Nontrivial X :=
        Module.nontrivial_of_finrank_pos (R := QuadraticAlgebra K a b) (by omega)
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      rintro rfl
      have := hL x
      rw [LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
      exact hx (this.resolve_left hc')
    -- A vector `x₀` with `x₀` and `L x₀` independent; the plane `V` they span is `L`-stable.
    obtain ⟨x₀, hx₀⟩ := LinearMap.exists_linearIndependent_pair_apply hσ
      (Module.one_lt_rank_of_one_lt_finrank (by omega)) hL0
    set V := span (QuadraticAlgebra K a b) (Set.range ![x₀, L x₀])
    have hV : V ≤ V.comap L := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact subset_span ⟨1, rfl⟩
      · simpa [hL] using smul_mem V _ (subset_span ⟨0, rfl⟩)
    -- Pass to the quotient by `V`, of dimension `2 r`.
    let L' : (X ⧸ V) →ₛₗ[starRingEnd (QuadraticAlgebra K a b)] X ⧸ V := V.mapQ V L hV
    have hL' (q : X ⧸ V) : L' (L' q) = algebraMap K (QuadraticAlgebra K a b) c • q := by
      obtain ⟨x, rfl⟩ := V.mkQ_surjective q
      simp [L', hL]
    have hQ : finrank (QuadraticAlgebra K a b) (X ⧸ V) = 2 * r := by
      have h₁ := V.finrank_quotient_add_finrank
      have h₂ : finrank (QuadraticAlgebra K a b) V = 2 := by
        simpa using finrank_span_eq_card hx₀
      omega
    obtain ⟨w, hw⟩ := ih L' hL' hQ
    choose v hv using fun i ↦ V.mkQ_surjective (w i)
    have hg : LinearIndependent (QuadraticAlgebra K a b)
        (Submodule.Quotient.mk (p := V) ∘ Sum.elim v (L ∘ v)) := by
      convert hw using 1
      ext (i | i) <;> simp [← hv, L']
    have hf : LinearIndependent (QuadraticAlgebra K a b)
        (fun i : Fin 2 ↦ (⟨![x₀, L x₀] i, subset_span ⟨i, rfl⟩⟩ : V)) :=
      LinearIndependent.of_comp V.subtype hx₀
    exact ⟨Fin.cons x₀ v, linearIndependent_sumElim_cons (hf.sumElim_of_quotient _ hg)⟩

variable {X : Type*} [AddCommGroup X] [Module (QuadraticAlgebra K a b) X]
  [Module.Finite (QuadraticAlgebra K a b) X]

/-- **Freeness of the right quaternionic module.** Let `E = QuadraticAlgebra K a b` be a field
whose conjugation `σ` is not the identity, and let `L` be a `σ`-semilinear operator on a
finite-dimensional `E`-space `X` with `L ∘ L = c ≠ 0`. If `X` has dimension `2 r` over `E`, then
it is a free right `ℍ[K,a,b,c]`-module of rank `r` (`TauCeti.QuaternionAlgebra.rightModule`):
for vectors `v₁, …, v_r` such that the `v_i` and `L v_i` form an `E`-basis of `X`, every vector
is uniquely `v₁ β₁ + ⋯ + v_r β_r`. -/
theorem nonempty_basis_rightModule (hσ : starRingEnd (QuadraticAlgebra K a b) ≠ RingHom.id _)
    (hc : c ≠ 0) (L : X →ₛₗ[starRingEnd (QuadraticAlgebra K a b)] X)
    (hL : ∀ x, L (L x) = algebraMap K (QuadraticAlgebra K a b) c • x) {r : ℕ}
    (hr : finrank (QuadraticAlgebra K a b) X = 2 * r) :
    letI := rightModule L hL
    Nonempty (Basis (Fin r) ℍ[K,a,b,c]ᵐᵒᵖ X) := by
  let := rightModule L hL
  obtain ⟨v, hv⟩ := exists_linearIndependent_sumElim hσ hc r L hL hr
  have hspan : span (QuadraticAlgebra K a b) (Set.range (Sum.elim v (L ∘ v))) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank' (by simp [hr, two_mul])
  refine ⟨Basis.mk (v := v) ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    -- In coordinates, `g i = p_i + j q_i` acts on `v i` as `p_i v_i + q_i L v_i`.
    have hg' : ∑ i, ((⟨(g i).unop.re, (g i).unop.imI⟩ : QuadraticAlgebra K a b) • v i +
        (⟨(g i).unop.imJ + b * (g i).unop.imK, -(g i).unop.imK⟩ : QuadraticAlgebra K a b) •
          L (v i)) = 0 := by
      rw [← hg]
      exact Finset.sum_congr rfl fun i _ ↦ (rightAction_apply L hL (g i).unop (v i)).symm
    have h := Fintype.linearIndependent_iff.mp hv
      (Sum.elim (fun i ↦ ⟨(g i).unop.re, (g i).unop.imI⟩)
        (fun i ↦ ⟨(g i).unop.imJ + b * (g i).unop.imK, -(g i).unop.imK⟩))
      (by simpa [Fintype.sum_sum_type, Finset.sum_add_distrib] using hg')
    have h₁ := h (.inl i)
    have h₂ := h (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h₁ h₂
    rw [← op_unop (g i), eq_ofQuadraticAlgebra_add_j_mul c (g i).unop, h₁, h₂]
    simp
  · intro x _
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun (QuadraticAlgebra K a b)).mp
      (hspan ▸ mem_top : x ∈ span (QuadraticAlgebra K a b) (Set.range (Sum.elim v (L ∘ v))))
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine sum_mem fun i _ ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    rw [← rightAction_op_ofQuadraticAlgebra_add_j_mul L hL, ← rightModule_smul L hL]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

end QuaternionAlgebra

end TauCeti
