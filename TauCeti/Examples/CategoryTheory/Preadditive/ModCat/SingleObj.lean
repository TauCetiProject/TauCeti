/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Modules over the one-object categories of `k[X]` and of a ring

Two checks on rings as one-object categories.

**`k[X]`.** For a commutative ring `k`, a module `F` over `SingleObj k[X]ᵐᵒᵖ` is a `k`-module with
an endomorphism: the constants `c ∈ k` and the variable `X` act on `F(∗)` by commuting additive
maps (`TauCeti.map_C_comp_map_X`), so `F(∗)` is a `k`-module on which `X` acts `k`-linearly.
Conversely, a `k`-module `V` with an endomorphism `φ` gives, through the `k[X]`-module
`Module.AEval' φ` and `TauCeti.moduleCatEquivModCat`, a module over `SingleObj k[X]ᵐᵒᵖ` with value
`V` on which `X` acts as `φ` and `c` as `c • -` (`TauCeti.map_X_aeval'_of`,
`TauCeti.map_C_aeval'_of`).

**Right modules.** On `SingleObj A` itself, a module `F` is contravariant: `F(a b) = F(b) ∘ F(a)`
(`TauCeti.map_op_mul`, `TauCeti.map_op_mul_apply`), so `x • a := F(a) x` makes `F(∗)` a right
`A`-module. These are the right `A`-modules of `TauCeti.moduleCatMulOppositeEquivModCatOp`.
-/

public section

open CategoryTheory Opposite Polynomial

universe u v

namespace TauCeti

section Polynomial

variable {k : Type u} [CommRing k]

/-- **A module over `SingleObj k[X]ᵐᵒᵖ` is a `k`-module with an endomorphism**: the actions of a
constant `c ∈ k` and of `X` on `F(∗)` commute. -/
theorem map_C_comp_map_X (F : ModCat.{v} (SingleObj k[X]ᵐᵒᵖ)) (c : k) :
    F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op (C c))) ≫
      F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X)) =
    F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X)) ≫
      F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op (C c))) := by
  rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, SingleObj.comp_as_mul,
    SingleObj.comp_as_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, X_mul_C]

variable {V : Type u} [AddCommGroup V] [Module k V] (φ : Module.End k V)

/-- The module over `SingleObj k[X]ᵐᵒᵖ` of a `k`-module `V` with an endomorphism `φ`, through the
`k[X]`-module `Module.AEval' φ`. -/
noncomputable abbrev aeval'ModCat : ModCat.{u} (SingleObj k[X]ᵐᵒᵖ) :=
  (moduleCatEquivModCat k[X]).functor.obj (ModuleCat.of k[X] (Module.AEval' φ))

/-- On the module of `(V, φ)`, the variable `X` acts as `φ`. -/
theorem map_X_aeval'_of (x : V) :
    ((aeval'ModCat φ).obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ)
      (Y := SingleObj.star k[X]ᵐᵒᵖ) (MulOpposite.op X))).hom (Module.AEval'.of φ x) =
      Module.AEval'.of φ (φ x) := by
  rw [moduleCatEquivModCat_functor_obj_obj_map]
  exact Module.AEval'.X_smul_of φ x

/-- On the module of `(V, φ)`, a constant `c ∈ k` acts as `c • -`. -/
theorem map_C_aeval'_of (c : k) (x : V) :
    ((aeval'ModCat φ).obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ)
      (Y := SingleObj.star k[X]ᵐᵒᵖ) (MulOpposite.op (C c)))).hom (Module.AEval'.of φ x) =
      Module.AEval'.of φ (c • x) := by
  rw [moduleCatEquivModCat_functor_obj_obj_map, map_smul]
  exact Module.AEval.C_smul φ c (Module.AEval'.of φ x)

end Polynomial

section RightModule

variable {A : Type u} [Ring A]

/-- **Modules over `SingleObj A` are right `A`-modules**: `F(a b) = F(a) ≫ F(b)`, that is,
`F(a b) = F(b) ∘ F(a)` as maps. -/
theorem map_op_mul (F : ModCat.{v} (SingleObj A)) (a b : A) :
    F.obj.map (Quiver.Hom.op (X := SingleObj.star A) (Y := SingleObj.star A) (a * b)) =
      F.obj.map (Quiver.Hom.op (X := SingleObj.star A) (Y := SingleObj.star A) a) ≫
        F.obj.map (Quiver.Hom.op (X := SingleObj.star A) (Y := SingleObj.star A) b) := by
  rw [← F.obj.map_comp, ← op_comp, SingleObj.comp_as_mul]

/-- `F(a b) x = F(b) (F(a) x)`: with `x • a := F(a) x`, this is `x • (a b) = (x • a) • b`. -/
theorem map_op_mul_apply (F : ModCat.{v} (SingleObj A)) (a b : A)
    (x : F.obj.obj (op (SingleObj.star A))) :
    (F.obj.map (Quiver.Hom.op (X := SingleObj.star A) (Y := SingleObj.star A) (a * b))).hom x =
      (F.obj.map (Quiver.Hom.op (X := SingleObj.star A) (Y := SingleObj.star A) b)).hom
        ((F.obj.map (Quiver.Hom.op (X := SingleObj.star A) (Y := SingleObj.star A) a)).hom x) := by
  rw [map_op_mul, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]

end RightModule

end TauCeti
