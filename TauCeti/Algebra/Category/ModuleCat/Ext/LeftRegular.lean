/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Ext into the left regular module, and its tensor products

For a left module `X` over a ring `A`, the group `Extⁿ_A(X, A)` is a right `A`-module by
postcomposition with right multiplication on the left regular module; right modules are
represented as left `Aᵐᵒᵖ`-modules. As elsewhere in Tau Ceti, the left regular module is lifted to
the module universe as `ULift A`, and the action is `TauCeti.Abelian.ExtWithAction` for
`TauCeti.leftRegularEndRingEquiv`. Use `open scoped ModuleCat.LeftRegularExt` to enable this
action; it mirrors the left action on Ext into the right regular module of
`ModuleCat.RightRegularExt`. Yoneda precomposition commutes with it
(`CategoryTheory.Abelian.Ext.comp_leftRegular_smul`).

For an algebra `A` over a commutative ring `k` and a left `A`-module `M`, pushing a class
`e ∈ Extⁿ_A(X, A)` forward along `a ↦ a • m` gives the canonical `k`-linear comparison

`Extⁿ_A(X, A) ⊗_A M → Extⁿ_A(X, M)`, `e ⊗ m ↦ (a ↦ a • m)_* e`

(`TauCeti.regularExtTensorHom`, `TauCeti.regularExtTensorHom_tmul`). It is natural in `M`
(`TauCeti.regularExtTensorHom_lTensor`) and commutes with Yoneda precomposition by any class
`α ∈ Extᵖ_A(X', X)` (`TauCeti.precompOfLinear_comp_regularExtTensorHom`); for `α` of degree zero
this is the compatibility with endomorphisms of `X`, which act on both sides on the left. Over a
commutative ring `A`, the comparison `ModuleCat.tensorExt` with flat coefficients is the analogous
map `N ⊗_A Extⁿ_A(X, Y) → Extⁿ_A(X, N ⊗_A Y)`; here `A` need not be commutative, and the
coefficients of the first factor are the regular module.

When `X` has a projective resolution `0 → P₁ → P₀ → X → 0` by finitely generated projective modules,
this comparison is bijective in degree one (`TauCeti.regularExtTensorEquivExt`, in
`TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.RegularExtTensor`).

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Section 2.3 and Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian TauCeti

universe w u v

namespace ModuleCat

variable {A : Type u} [Ring A]

namespace LeftRegularExt

/-- The right action of `A` on Ext into the left regular module is the action
`TauCeti.Abelian.ExtWithAction` pulled back along right multiplication
`TauCeti.leftRegularEndRingEquiv`. -/
scoped instance leftRegularExtModule (X : ModuleCat.{max u v} A) (n : ℕ) :
    Module Aᵐᵒᵖ (Ext X (ModuleCat.of A (ULift.{v} A)) n) :=
  inferInstanceAs (Module Aᵐᵒᵖ
    (TauCeti.Abelian.ExtWithAction TauCeti.leftRegularEndRingEquiv.{u, v}.toRingHom X n))

end LeftRegularExt

end ModuleCat

open scoped ModuleCat.LeftRegularExt

namespace CategoryTheory.Abelian.Ext

variable {A : Type u} [Ring A] {X X' : ModuleCat.{max u v} A} {n : ℕ}

/-- The right action on Ext is the action of the right multiplication endomorphisms. This holds by
definition: the scoped instance is `TauCeti.Abelian.ExtWithAction`'s `Module.compHom` of Mathlib's
`CategoryTheory.Abelian.Ext.moduleEndRight` along `TauCeti.leftRegularEndRingEquiv`. -/
private theorem leftRegular_smul_eq_end_smul (x : Ext X (ModuleCat.of A (ULift.{v} A)) n)
    (a : Aᵐᵒᵖ) : a • x = leftRegularEndRingEquiv.{u, v} a • x :=
  rfl

/-- The right action of `A` on Ext into the left regular module is postcomposition with right
multiplication. -/
theorem leftRegular_smul_eq_comp_mk₀ (x : Ext X (ModuleCat.of A (ULift.{v} A)) n) (a : Aᵐᵒᵖ) :
    a • x = x.comp (mk₀ (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
      DistribSMul.toLinearMap A A a ∘ₗ ULift.moduleEquiv.toLinearMap))) (add_zero n) := by
  rw [leftRegular_smul_eq_end_smul, smul_end_def, leftRegularEndRingEquiv_apply_asHom]

/-- Yoneda composition commutes with the right action on the regular-coefficient factor. -/
@[simp]
theorem comp_leftRegular_smul {p q : ℕ} (α : Ext X' X p)
    (x : Ext X (ModuleCat.of A (ULift.{v} A)) n) (h : p + n = q) (a : Aᵐᵒᵖ) :
    α.comp (a • x) h = a • α.comp x h :=
  α.comp_end_smul x h (leftRegularEndRingEquiv.{u, v} a)

end CategoryTheory.Abelian.Ext

namespace TauCeti

open scoped ModuleCat.Algebra MulOpposite

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (k : Type w) [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The morphism from the lifted left regular module sending `1` to `m`. -/
private abbrev regularHom {M : ModuleCat.{max u v} A} (m : M) :
    ModuleCat.of A (ULift.{v} A) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton A M m ∘ₗ ULift.moduleEquiv.toLinearMap)

private theorem regularHom_add {M : ModuleCat.{max u v} A} (m m' : M) :
    regularHom.{u, v} (m + m') = regularHom m + regularHom m' := by
  ext x
  simp

private theorem regularHom_smul {M : ModuleCat.{max u v} A} (c : k) (m : M) :
    regularHom.{u, v} (c • m) = c • regularHom m := by
  ext x
  simpa using smul_comm x.down c m

/-- Right multiplication by `a` followed by `1 ↦ m` sends `1` to `a • m`. -/
private theorem leftRegularEnd_comp_regularHom {M : ModuleCat.{max u v} A} (a : A) (m : M) :
    (leftRegularEndRingEquiv.{u, v} (MulOpposite.op a)).asHom ≫ regularHom m =
      regularHom (a • m) := by
  ext x
  simp [mul_smul]

/-- The pairing `(e, m) ↦ (a ↦ a • m)_* e` underlying `TauCeti.regularExtTensorHom`. -/
private def regularExtPairing (X M : ModuleCat.{max u v} A) (n : ℕ) :
    Ext X (ModuleCat.of A (ULift.{v} A)) n →ₗ[k] M →ₗ[k] Ext X M n :=
  LinearMap.mk₂ k (fun e m ↦ e.comp (Ext.mk₀ (regularHom m)) (add_zero n))
    (fun e e' m ↦ Ext.add_comp e e' _ _)
    (fun c e m ↦ Ext.smul_comp e _ _ c)
    (fun e m m' ↦ by rw [regularHom_add, Ext.mk₀_add, Ext.comp_add])
    (fun c e m ↦ by rw [regularHom_smul, Ext.mk₀_smul, Ext.comp_smul])

private theorem regularExtPairing_apply (X M : ModuleCat.{max u v} A) (n : ℕ)
    (e : Ext X (ModuleCat.of A (ULift.{v} A)) n) (m : M) :
    regularExtPairing k X M n e m = e.comp (Ext.mk₀ (regularHom m)) (add_zero n) :=
  (rfl)

private theorem regularExtPairing_balanced (X M : ModuleCat.{max u v} A) (n : ℕ) (a : A)
    (e : Ext X (ModuleCat.of A (ULift.{v} A)) n) (m : M) :
    regularExtPairing k X M n (MulOpposite.op a • e) m = regularExtPairing k X M n e (a • m) := by
  rw [regularExtPairing_apply, regularExtPairing_apply, ← leftRegularEnd_comp_regularHom,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, Ext.leftRegular_smul_eq_comp_mk₀,
    leftRegularEndRingEquiv_apply_asHom]

/-- **The comparison `Extⁿ_A(X, A) ⊗_A M → Extⁿ_A(X, M)`.** For a left module `X` over a
`k`-algebra `A` and a left module `M`, the class of `e ⊗ m` is the pushforward of `e` along the
morphism `a ↦ a • m` from the regular module (`TauCeti.regularExtTensorHom_tmul`). -/
def regularExtTensorHom (X M : ModuleCat.{max u v} A) (n : ℕ) :
    BalancedTensorProduct k A (Ext X (ModuleCat.of A (ULift.{v} A)) n) M →ₗ[k] Ext X M n :=
  BalancedTensorProduct.lift (regularExtPairing k X M n) (regularExtPairing_balanced k X M n)

/-- The comparison sends `e ⊗ m` to the pushforward of `e` along `a ↦ a • m`. -/
@[simp]
theorem regularExtTensorHom_tmul (X M : ModuleCat.{max u v} A) (n : ℕ)
    (e : Ext X (ModuleCat.of A (ULift.{v} A)) n) (m : M) :
    regularExtTensorHom k X M n (BalancedTensorProduct.tmul k A e m) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom
        (LinearMap.toSpanSingleton A M m ∘ₗ ULift.moduleEquiv.toLinearMap))) (add_zero n) :=
  BalancedTensorProduct.lift_tmul _ _ e m

/-- The comparison is natural in the module `M`: tensoring with a morphism `g : M ⟶ M'`
corresponds to pushing classes forward along `g`. -/
theorem regularExtTensorHom_lTensor (X : ModuleCat.{max u v} A) {M M' : ModuleCat.{max u v} A}
    (g : M ⟶ M') (n : ℕ)
    (z : BalancedTensorProduct k A (Ext X (ModuleCat.of A (ULift.{v} A)) n) M) :
    regularExtTensorHom k X M' n
        (BalancedTensorProduct.lTensor k (Ext X (ModuleCat.of A (ULift.{v} A)) n) g.hom z) =
      (regularExtTensorHom k X M n z).comp (Ext.mk₀ g) (add_zero n) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht e m =>
    simp only [BalancedTensorProduct.lTensor_tmul, regularExtTensorHom_tmul,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    congr 2
    ext
    simp
  | ha x y hx hy => simp only [map_add, hx, hy, Ext.add_comp]

/-- The comparison commutes with Yoneda precomposition by a class `α ∈ Extᵖ_A(X', X)`, applied to
the factor `Extⁿ_A(X, A)`. For `α` of degree zero this says that the comparison is linear for the
left actions of endomorphisms of `X`; for `α` the class of a short exact sequence it is the
compatibility with the connecting maps in the first variable. -/
theorem precompOfLinear_comp_regularExtTensorHom {X X' : ModuleCat.{max u v} A}
    (M : ModuleCat.{max u v} A) {p n q : ℕ} (α : Ext X' X p) (h : p + n = q) :
    α.precompOfLinear k M h ∘ₗ regularExtTensorHom k X M n =
      regularExtTensorHom k X' M q ∘ₗ BalancedTensorProduct.map
        (α.precompOfLinear k (ModuleCat.of A (ULift.{v} A)) h) LinearMap.id
        (fun a e ↦ by simp) (fun _ _ ↦ rfl) := by
  refine BalancedTensorProduct.hom_ext fun e m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, BalancedTensorProduct.map_tmul]
  simp only [Ext.bilinearCompOfLinear_apply_apply, LinearMap.id_apply, regularExtTensorHom_tmul,
    Ext.comp_assoc_of_third_deg_zero]

end TauCeti
