/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
public import TauCeti.Algebra.Quaternion.QuadraticSubalgebra

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.RingTheory.Semisimple.SimpleArtinian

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

Over a field `R = K`, suppose that `c` and the discriminant of `E` are nonzero, so that `E` is
either a separable quadratic field extension of `K` or split. Then a free `E`-module `X` of rank
`2 r` is free of rank `r` as a right `B`-module: `B` is simple
(`TauCeti.QuaternionAlgebra.isSimpleRing_of_j_sq_mul_discr_ne_zero`), and `X` and `Bʳ` both have
dimension `4 r` over `K`, so they are isomorphic by the classification of modules over a simple
algebra (`IsSimpleRing.nonempty_linearEquiv_of_finrank_eq`).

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
* `TauCeti.QuaternionAlgebra.coe_rightAction_restrict`: an `L`-stable submodule is a right
  `B`-submodule, whose action is that of the restriction of `L`.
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
* `TauCeti.QuaternionAlgebra.nonempty_basis_rightModule`: over a field, if `c` and the
  discriminant of `E` are nonzero, a free `E`-module of rank `2 r` is a free right `B`-module of
  rank `r`.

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
  j := op (L.restrictScalarsₛₗ QuadraticAlgebra.star_algebraMap)
  k := op (L.restrictScalarsₛₗ QuadraticAlgebra.star_algebraMap *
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
@[simp]
theorem rightModule_smul (y : ℍ[R,a,b,c]ᵐᵒᵖ) (x : X) :
    letI := rightModule L hL
    y • x = rightAction L hL y x :=
  (rfl)

/-! ### Restriction to a stable submodule -/

section Restrict

variable {p : Submodule (QuadraticAlgebra R a b) X} (hp : ∀ x ∈ p, L x ∈ p)

include hL in
/-- The relation `L ∘ L = c` restricts to an `L`-stable submodule `p`, so that `p` is a right
`ℍ[R,a,b,c]`-module in which `j` acts by the restriction of `L`. -/
theorem restrict_restrict_eq_algebraMap_smul (x : p) :
    L.restrict hp (L.restrict hp x) = algebraMap R (QuadraticAlgebra R a b) c • x :=
  Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, hL, Submodule.coe_smul])

/-- The right action on an `L`-stable submodule `p`, through the restriction of `L`, is the
restriction of the right action on `X`: `p` is a right `ℍ[R,a,b,c]`-submodule of `X`. -/
theorem coe_rightAction_restrict (y : ℍ[R,a,b,c]) (x : p) :
    (rightAction (L.restrict hp) (restrict_restrict_eq_algebraMap_smul L hL hp) (op y) x : X) =
      rightAction L hL (op y) x := by
  rw [rightAction_apply, rightAction_apply, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, LinearMap.restrict_apply]

end Restrict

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
  rw [eq_ofQuadraticAlgebra_add_j_mul _ y, map_add, normMulEquiv_ofQuadraticAlgebra,
    normMulEquiv_j_mul_ofQuadraticAlgebra, rightAction_op_ofQuadraticAlgebra_add_j_mul,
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
  -- The scalar factors: `σ(z) (N(z) c)⁻¹ z = c⁻¹`, since `z σ(z) = N(z)`.
  have key (t : E) : star (z : E) * ⅟((z : E).norm * c) • ((z : E) * t) = ⅟c • t := by
    rw [← hinv, Algebra.smul_def, Algebra.smul_def, map_mul,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ring
  rw [skewHermitianForm_apply, skewHermitianForm_apply, map_sub, normMulEquiv_ofQuadraticAlgebra,
    normMulEquiv_j_mul_ofQuadraticAlgebra, hzL, LinearMap.map_smulₛₗ₂, starRingEnd_apply,
    star_star, smul_eq_mul, key]

end Rescale

end QuaternionAlgebra

/-! ### Freeness -/

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra MulOpposite Module

variable {K : Type*} [Field K] {a b c : K}
  {X : Type*} [AddCommGroup X] [Module (QuadraticAlgebra K a b) X]
  [Module.Finite (QuadraticAlgebra K a b) X] [Module.Free (QuadraticAlgebra K a b) X]

/-- **Freeness of the right quaternionic module.** Let `E = QuadraticAlgebra K a b` over a field
`K` have nonzero discriminant; it may be a field or split. Let `L` be a semilinear operator, for the
conjugation of `E`, on a finite free `E`-module `X`, with `L ∘ L = c ≠ 0`. If `X` has rank `2 r`
over `E`, then it is a free right `ℍ[K,a,b,c]`-module of rank `r`
(`TauCeti.QuaternionAlgebra.rightModule`). -/
theorem nonempty_basis_rightModule (h : c * QuadraticAlgebra.discr a b ≠ 0)
    (L : X →ₛₗ[starRingEnd (QuadraticAlgebra K a b)] X)
    (hL : ∀ x, L (L x) = algebraMap K (QuadraticAlgebra K a b) c • x) {r : ℕ}
    (hr : finrank (QuadraticAlgebra K a b) X = 2 * r) :
    letI := rightModule L hL
    Nonempty (Basis (Fin r) ℍ[K,a,b,c]ᵐᵒᵖ X) := by
  let := rightModule L hL
  -- Regard `X` as a `K`-space through `E`; the right action of `ℍ[K,a,b,c]` is `K`-linear.
  let : Module K X := Module.compHom X (algebraMap K (QuadraticAlgebra K a b))
  have : IsScalarTower K (QuadraticAlgebra K a b) X := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower K ℍ[K,a,b,c]ᵐᵒᵖ X := .of_algebraMap_smul fun k x ↦ by
    rw [MulOpposite.algebraMap_apply, rightModule_smul, ← (ofQuadraticAlgebra c).commutes,
      rightAction_op_ofQuadraticAlgebra, algebraMap_smul]
  have : FiniteDimensional K X := Module.Finite.trans (QuadraticAlgebra K a b) X
  have := isSimpleRing_of_j_sq_mul_discr_ne_zero h
  -- `X` and `ℍ[K,a,b,c]ʳ` both have dimension `4 r` over `K`.
  have hX : finrank K X = 2 * (2 * r) := by
    rw [← finrank_mul_finrank K (QuadraticAlgebra K a b) X, hr, QuadraticAlgebra.finrank_eq_two]
  have hB : finrank K ℍ[K,a,b,c]ᵐᵒᵖ = 4 := by
    rw [← (opLinearEquiv K).finrank_eq, QuaternionAlgebra.finrank_eq_four]
  have hBr : finrank K (Fin r → ℍ[K,a,b,c]ᵐᵒᵖ) = r * 4 := by simp [finrank_pi_fintype, hB]
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := ℍ[K,a,b,c]ᵐᵒᵖ) K
    (M := X) (N := Fin r → ℍ[K,a,b,c]ᵐᵒᵖ) (by lia)
  exact ⟨.ofEquivFun φ⟩

end QuaternionAlgebra

end TauCeti
