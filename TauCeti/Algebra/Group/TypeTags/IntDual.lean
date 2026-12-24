/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Homomorphisms of commutative groups and integral duals

Let `X` and `U` be commutative groups, written multiplicatively. The dual `Hom(X, ℤ)` of `X` is
`Module.Dual ℤ (Additive X)`. This file identifies it with the group of homomorphisms from `X` to
`Multiplicative ℤ`, and relates it to the group of homomorphisms from `X` to `U`: a homomorphism
`o : U →* Multiplicative ℤ` gives a map `b ↦ o ∘ b` to the dual, and an element `u` of `U` gives a
map `λ ↦ (x ↦ u ^ λ(x))` from the dual.

If `X` is the character group of a split torus `T` over a field `L` and `U = Lˣ`, the homomorphisms
from `X` to `U` are the points of `T`, the dual is the group of cocharacters, and the second map
sends `λ` to the point `λ(u)`.

## Main definitions

* `MonoidHom.intDualMulEquiv`: the isomorphism from `X →* Multiplicative ℤ` to `Hom(X, ℤ)`.
* `MonoidHom.toIntDual o`: the homomorphism `b ↦ o ∘ b` from `X →* U` to `Hom(X, ℤ)`.
* `MonoidHom.ofIntDual u`: the homomorphism from `Hom(X, ℤ)` to `X →* U` sending `λ` to
  `x ↦ u ^ λ(x)`.

## Main results

* `MonoidHom.toIntDual_ofIntDual`: `toIntDual o` is a left inverse of `ofIntDual u` if `o u = 1`.
* `MonoidHom.toIntDual_surjective`: `toIntDual o` is surjective if `o` is.
* `MonoidHom.toAdd_toIntDual_comp`, `MonoidHom.ofIntDual_comp`: naturality in `X`.
-/

public section

open Function

namespace MonoidHom

variable {X U : Type*} [CommGroup X] [CommGroup U]

/-- The isomorphism from the group of homomorphisms from `X` to `ℤ`, written multiplicatively, to
the dual `Hom(X, ℤ)`. -/
def intDualMulEquiv :
    (X →* Multiplicative ℤ) ≃* Multiplicative (Module.Dual ℤ (Additive X)) :=
  toAdditiveLeftMulEquiv.trans (addMonoidHomLequivInt ℤ).toAddEquiv.toMultiplicative

@[simp]
theorem toAdd_intDualMulEquiv_apply_ofMul (f : X →* Multiplicative ℤ) (x : X) :
    (intDualMulEquiv f).toAdd (.ofMul x) = (f x).toAdd :=
  (rfl)

@[simp]
theorem intDualMulEquiv_symm_apply_apply (l : Multiplicative (Module.Dual ℤ (Additive X))) (x : X) :
    intDualMulEquiv.symm l x = .ofAdd (l.toAdd (.ofMul x)) :=
  (rfl)

/-- Composition with `o : U →* ℤ`, as a homomorphism from the group of homomorphisms `X →* U` to
the dual `Hom(X, ℤ)`. -/
def toIntDual (o : U →* Multiplicative ℤ) :
    (X →* U) →* Multiplicative (Module.Dual ℤ (Additive X)) :=
  intDualMulEquiv.toMonoidHom.comp (compHom o)

@[simp]
theorem toAdd_toIntDual_apply_ofMul (o : U →* Multiplicative ℤ) (b : X →* U) (x : X) :
    (toIntDual o b).toAdd (.ofMul x) = (o (b x)).toAdd :=
  (rfl)

theorem mem_ker_toIntDual {o : U →* Multiplicative ℤ} {b : X →* U} :
    b ∈ (toIntDual (X := X) o).ker ↔ b.range ≤ o.ker := by
  rw [mem_ker, ← Multiplicative.toAdd.injective.eq_iff, LinearMap.ext_iff]
  simp [Additive.forall, IsMemLE.le_iff_mem_imp_mem, mem_ker]

/-- The homomorphism from the dual `Hom(X, ℤ)` to the group of homomorphisms `X →* U` which sends
`λ` to `x ↦ u ^ λ(x)`, for `u : U`. If `X` is the character group of a torus `T` and `U = Lˣ`, then
`λ` is a cocharacter of `T` and its image is the point `λ(u)` of `T`. -/
def ofIntDual (u : U) : Multiplicative (Module.Dual ℤ (Additive X)) →* (X →* U) :=
  (compHom (zpowersHom U u)).comp intDualMulEquiv.symm.toMonoidHom

@[simp]
theorem ofIntDual_apply_apply (u : U) (l : Multiplicative (Module.Dual ℤ (Additive X)))
    (x : X) : ofIntDual u l x = u ^ l.toAdd (.ofMul x) :=
  (rfl)

/-- If `o u = 1`, then `λ` is recovered from the homomorphism `x ↦ u ^ λ(x)`. -/
theorem toIntDual_ofIntDual {o : U →* Multiplicative ℤ} {u : U}
    (hu : o u = .ofAdd 1) (l : Multiplicative (Module.Dual ℤ (Additive X))) :
    toIntDual o (ofIntDual u l) = l :=
  Multiplicative.toAdd.injective <| LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul]
    simp [hu]

/-- If `o` is surjective, every element of the dual of `X` has the form `o ∘ b`. -/
theorem toIntDual_surjective {o : U →* Multiplicative ℤ} (ho : Surjective o) :
    Surjective (toIntDual (X := X) o) :=
  fun l ↦
    let ⟨_, hu⟩ := ho (.ofAdd 1)
    ⟨_, toIntDual_ofIntDual hu l⟩

variable {Y : Type*} [CommGroup Y]

/-- **Naturality in the character group**: composition with `f : X →* Y` corresponds to the dual
map of `f`. -/
theorem toAdd_toIntDual_comp (o : U →* Multiplicative ℤ) (b : Y →* U) (f : X →* Y) :
    (toIntDual o (b.comp f)).toAdd =
      f.toAdditive.toIntLinearMap.dualMap (toIntDual o b).toAdd :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul, LinearMap.dualMap_apply,
      AddMonoidHom.coe_toIntLinearMap, toAdditive_apply_apply, toMul_ofMul,
      toAdd_toIntDual_apply_ofMul, comp_apply]

/-- Composition of `y ↦ u ^ λ(y)` with `f : X →* Y` is `x ↦ u ^ (λ ∘ f)(x)`. -/
theorem ofIntDual_comp (u : U) (l : Module.Dual ℤ (Additive Y)) (f : X →* Y) :
    (ofIntDual u (.ofAdd l)).comp f =
      ofIntDual u (.ofAdd (f.toAdditive.toIntLinearMap.dualMap l)) :=
  MonoidHom.ext fun x ↦ by simp

end MonoidHom
