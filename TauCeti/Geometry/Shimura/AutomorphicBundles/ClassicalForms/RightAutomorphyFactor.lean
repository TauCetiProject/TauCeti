/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import TauCeti.Algebra.Group.Action.LeftToRight
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor

/-!
# Right automorphy factors

Let a monoid `G` act on the right on a set `X`, written `x <• g` (in Mathlib's convention, a left
action of `Gᵐᵒᵖ`), and let `H` be a monoid, typically a possibly noncommutative group of
coefficient automorphisms. A *right automorphy factor* `J : RightAutomorphyFactor G X H` is a
function `J : G → X → H` with

* `J 1 x = 1` (normalization), and
* `J (g * h) x = J g x * J h (x <• g)` (the right cocycle law, with the base point shifted to
  `x <• g` in the *second* factor).

When `H` is a group acting on a coefficient `V`, a *section* of `J` is a function `f : X → V` with
`f (x <• g) = (J g x)⁻¹ • f x`. This is the convention by which functions on a torsor descend: for
Hilbert modular forms, functions on the infinite-level variety transforming by `κ(c z + d)⁻¹`. The
right cocycle law, in this product order, is exactly what applying the transformation law twice
requires; with a noncommutative `H` the order of the two factors matters.

A change of frame by `b : X → H` replaces `J` by `J' g x = (b x)⁻¹ * J g x * b (x <• g)`
(`RightAutomorphyFactor.changeFrame`). Two successive changes of frame by `b` and then `c` are the
change of frame by the pointwise product `b * c`, and `f ↦ (x ↦ (b x)⁻¹ • f x)` identifies the
sections of `J` with those of `J'` (`RightAutomorphyFactor.changeFrameSectionsEquiv`).

Since `x <• g` is `op g • x`, inverting the values of a right factor `J` gives the left automorphy
factor `(op g, x) ↦ (J g x)⁻¹` of `Gᵐᵒᵖ` acting on `X` (`RightAutomorphyFactor.toLeftOp`). The
sections of `J` are by definition those of this left factor, and the right change of frame by `b`
is the left change of frame by `b⁻¹` (`RightAutomorphyFactor.toLeftOp_changeFrame`); the inverse
law, the change-of-frame laws and the isomorphism of sections are derived from the left ones.

Left and right factors are related by inversion. A left group action `g • x` is turned into the
right action `x <• g = g⁻¹ • x` on the type copy `TauCeti.LeftToRightAction G X`, and a left
automorphy factor `K` (with `K (g * h) x = K g (h • x) * K h x`) into the right factor
`J g x = (K g⁻¹ x)⁻¹` (`AutomorphyFactor.toRight`). Both the action and the factor must be
inverted: this is a bijection between left and right factors (`AutomorphyFactor.toRightEquiv`), it
identifies the sections of `K` with those of `J` (`AutomorphyFactor.toRightSectionsEquiv`), and it
turns the left change of frame by `u` into the right change of frame by `u⁻¹`
(`AutomorphyFactor.toRight_changeFrame`).

## Main declarations

* `TauCeti.AutomorphicBundles.RightAutomorphyFactor`: normalized right automorphy factors.
* `TauCeti.AutomorphicBundles.RightAutomorphyFactor.toLeftOp`: the associated left factor of
  `Gᵐᵒᵖ`, with inverted values.
* `TauCeti.AutomorphicBundles.RightAutomorphyFactor.map_inv_op_smul`: the inverse law
  `J g⁻¹ (x <• g) = (J g x)⁻¹`.
* `TauCeti.AutomorphicBundles.RightAutomorphyFactor.changeFrame`: the change of frame by
  `b : X → H`.
* `TauCeti.AutomorphicBundles.RightAutomorphyFactor.sections`: the module of sections of a factor.
* `TauCeti.AutomorphicBundles.RightAutomorphyFactor.changeFrameSectionsEquiv`: the isomorphism of
  section modules induced by a change of frame.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.toRight`: the inverted right factor of a left factor.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.toRightSectionsEquiv`: its sections are those of the
  left factor.

## References

* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid modular
  varieties*, Ann. Inst. Fourier 73 (2023), Definition 6.5, p. 1758.
* G. Boxer, V. Pilloni, *Higher Coleman theory*, §6.3.1, p. 154.
-/

public section

open MulOpposite
open scoped RightActions

namespace TauCeti.AutomorphicBundles

/-- A normalized automorphy factor for a right action of `G` on `X` (a left action of `Gᵐᵒᵖ`) with
values in a monoid `H`: a function `J : G → X → H` with `J 1 x = 1` and
`J (g * h) x = J g x * J h (x <• g)`. -/
structure RightAutomorphyFactor (G X H : Type*) [Monoid G] [MulAction Gᵐᵒᵖ X] [Monoid H] where
  /-- The value `J g x` of the factor at `g : G` and `x : X`. -/
  toFun : G → X → H
  map_one' : ∀ x, toFun 1 x = 1
  map_mul' : ∀ g h x, toFun (g * h) x = toFun g x * toFun h (x <• g)

namespace RightAutomorphyFactor

section Monoid

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Monoid H]

instance : FunLike (RightAutomorphyFactor G X H) G (X → H) where
  coe := toFun
  coe_injective J J' h := by cases J; cases J'; congr

@[simp]
theorem toFun_eq_coe (J : RightAutomorphyFactor G X H) : J.toFun = ⇑J := rfl

@[simp]
theorem coe_mk (f : G → X → H) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : RightAutomorphyFactor G X H) = f := rfl

/-- Two right automorphy factors with the same value at every `g` and `x` are equal. -/
@[ext]
theorem ext {J J' : RightAutomorphyFactor G X H} (h : ∀ g x, J g x = J' g x) : J = J' :=
  DFunLike.coe_injective <| funext fun g ↦ funext (h g)

@[simp]
protected theorem map_one (J : RightAutomorphyFactor G X H) (x : X) : J 1 x = 1 :=
  J.map_one' x

@[simp]
protected theorem map_mul (J : RightAutomorphyFactor G X H) (g h : G) (x : X) :
    J (g * h) x = J g x * J h (x <• g) :=
  J.map_mul' g h x

/-- The trivial right automorphy factor, with every value `1`. -/
instance : One (RightAutomorphyFactor G X H) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ _ _ ↦ (mul_one 1).symm⟩⟩

@[simp]
theorem one_apply (g : G) (x : X) : (1 : RightAutomorphyFactor G X H) g x = 1 := rfl

@[simp, norm_cast]
theorem coe_one : ⇑(1 : RightAutomorphyFactor G X H) = 1 := rfl

instance : Inhabited (RightAutomorphyFactor G X H) := ⟨1⟩

end Monoid

/-! ### Right factors as left factors of the opposite monoid -/

section ToLeftOp

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Group H]

/-- The left automorphy factor `(op g, x) ↦ (J g x)⁻¹` of `Gᵐᵒᵖ` acting on `X` determined by a
right automorphy factor `J`: inverting the values turns the right cocycle law of `J` into the left
cocycle law, since `x <• g` is `op g • x`. -/
def toLeftOp (J : RightAutomorphyFactor G X H) : AutomorphyFactor Gᵐᵒᵖ X H where
  toFun g x := (J g.unop x)⁻¹
  map_one' x := by simp
  map_mul' g h x := by simp [mul_inv_rev]

@[simp]
theorem toLeftOp_apply (J : RightAutomorphyFactor G X H) (g : Gᵐᵒᵖ) (x : X) :
    J.toLeftOp g x = (J g.unop x)⁻¹ := (rfl)

/-- A right automorphy factor is determined by its associated left factor of `Gᵐᵒᵖ`. -/
theorem toLeftOp_injective :
    Function.Injective (toLeftOp : RightAutomorphyFactor G X H → AutomorphyFactor Gᵐᵒᵖ X H) :=
  fun J J' h ↦ ext fun g x ↦ inv_injective <| by
    simpa using congrFun (DFunLike.congr_fun h (op g)) x

end ToLeftOp

section GroupValued

variable {G X H : Type*} [Group G] [MulAction Gᵐᵒᵖ X] [Group H]

/-- The inverse law of a right automorphy factor: its value at `g⁻¹` and the translated point
`x <• g` is the inverse of its value at `g` and `x`. -/
@[simp]
theorem map_inv_op_smul (J : RightAutomorphyFactor G X H) (g : G) (x : X) :
    J g⁻¹ (x <• g) = (J g x)⁻¹ :=
  inv_injective <| by
    simpa only [toLeftOp_apply, unop_inv, unop_op] using J.toLeftOp.map_inv_smul (op g) x

end GroupValued

/-! ### Change of frame -/

section ChangeFrame

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Group H]

/-- The right automorphy factor `J' g x = (b x)⁻¹ * J g x * b (x <• g)` obtained from `J` by the
change of frame `b : X → H`. -/
def changeFrame (J : RightAutomorphyFactor G X H) (b : X → H) : RightAutomorphyFactor G X H where
  toFun g x := (b x)⁻¹ * J g x * b (x <• g)
  map_one' x := by simp
  map_mul' g h x := by simp [mul_smul, mul_assoc]

@[simp]
theorem changeFrame_apply (J : RightAutomorphyFactor G X H) (b : X → H) (g : G) (x : X) :
    J.changeFrame b g x = (b x)⁻¹ * J g x * b (x <• g) := (rfl)

/-- The right change of frame by `b` is the left change of frame by `b⁻¹` of the associated left
factor of `Gᵐᵒᵖ`. -/
@[simp]
theorem toLeftOp_changeFrame (J : RightAutomorphyFactor G X H) (b : X → H) :
    (J.changeFrame b).toLeftOp = J.toLeftOp.changeFrame b⁻¹ := by
  ext; simp [mul_assoc]

/-- Changing frame by the constant identity frame does nothing. -/
@[simp]
theorem changeFrame_one (J : RightAutomorphyFactor G X H) : J.changeFrame 1 = J :=
  toLeftOp_injective <| by simp

/-- Changing frame first by `b` and then by `c` is changing frame by `x ↦ b x * c x`. -/
@[simp]
theorem changeFrame_changeFrame (J : RightAutomorphyFactor G X H) (b c : X → H) :
    (J.changeFrame b).changeFrame c = J.changeFrame (b * c) :=
  toLeftOp_injective <| by simp [mul_inv_rev]

end ChangeFrame

/-! ### Sections -/

section Sections

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Group H]
  (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- The `R`-module of sections of a right automorphy factor `J` with coefficients in `V`: the
functions `f : X → V` with `f (x <• g) = (J g x)⁻¹ • f x` for all `g` and `x`, that is, the
sections of the left factor `J.toLeftOp`. -/
def sections (J : RightAutomorphyFactor G X H) : Submodule R (X → V) :=
  J.toLeftOp.sections R V

variable {R V}

@[simp]
theorem mem_sections_iff {J : RightAutomorphyFactor G X H} {f : X → V} :
    f ∈ J.sections R V ↔ ∀ g x, f (x <• g) = (J g x)⁻¹ • f x := by
  simp [sections]

/-- The isomorphism `f ↦ (x ↦ (b x)⁻¹ • f x)` from the sections of `J` to the sections of its
change of frame by `b`: the left isomorphism `AutomorphyFactor.changeFrameSectionsEquiv` of
`J.toLeftOp` for the frame `b⁻¹`. -/
def changeFrameSectionsEquiv (J : RightAutomorphyFactor G X H) (b : X → H) :
    J.sections R V ≃ₗ[R] (J.changeFrame b).sections R V :=
  (J.toLeftOp.changeFrameSectionsEquiv b⁻¹).trans <| LinearEquiv.ofEq _ _ <|
    congrArg (AutomorphyFactor.sections R V) (toLeftOp_changeFrame J b).symm

@[simp]
theorem changeFrameSectionsEquiv_apply (J : RightAutomorphyFactor G X H) (b : X → H)
    (f : J.sections R V) (x : X) :
    (changeFrameSectionsEquiv J b f : X → V) x = (b x)⁻¹ • (f : X → V) x :=
  -- `LinearEquiv.trans` with `LinearEquiv.ofEq` does not change the underlying function, so by
  -- `rfl` the value is that of the left isomorphism for the frame `b⁻¹`, evaluated at `x`.
  (AutomorphyFactor.changeFrameSectionsEquiv_apply J.toLeftOp b⁻¹ f x).trans <| by
    rw [Pi.inv_apply]

@[simp]
theorem changeFrameSectionsEquiv_symm_apply (J : RightAutomorphyFactor G X H) (b : X → H)
    (f : (J.changeFrame b).sections R V) (x : X) :
    ((changeFrameSectionsEquiv J b).symm f : X → V) x = b x • (f : X → V) x := by
  obtain ⟨f, rfl⟩ := (changeFrameSectionsEquiv J b).surjective f
  simp

end Sections

end RightAutomorphyFactor

/-! ### Inversion of left automorphy factors -/

namespace AutomorphyFactor

open LeftToRightAction

section ToRight

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- The right automorphy factor `J g x = (K g⁻¹ x)⁻¹` of a left automorphy factor `K`, for the right
action `x <• g = g⁻¹ • x` obtained by inverting the left action. -/
def toRight (K : AutomorphyFactor G X H) : RightAutomorphyFactor G (LeftToRightAction G X) H where
  toFun g y := (K g⁻¹ ((equiv G X).symm y))⁻¹
  map_one' y := by simp
  map_mul' g h y := by simp [mul_inv_rev]

@[simp]
theorem toRight_apply (K : AutomorphyFactor G X H) (g : G) (y : LeftToRightAction G X) :
    K.toRight g y = (K g⁻¹ ((equiv G X).symm y))⁻¹ := (rfl)

/-- The inverted right factor of the trivial left factor is trivial. -/
@[simp]
theorem toRight_one : (1 : AutomorphyFactor G X H).toRight = 1 := by
  ext; simp

end ToRight

end AutomorphyFactor

namespace RightAutomorphyFactor

open LeftToRightAction

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- The left automorphy factor `K g x = (J g⁻¹ x)⁻¹` of a right automorphy factor `J` for the right
action obtained by inverting a left action. -/
def toLeft (J : RightAutomorphyFactor G (LeftToRightAction G X) H) : AutomorphyFactor G X H where
  toFun g x := (J g⁻¹ (equiv G X x))⁻¹
  map_one' x := by simp
  map_mul' g h x := by simp [mul_inv_rev, smul_equiv]

@[simp]
theorem toLeft_apply (J : RightAutomorphyFactor G (LeftToRightAction G X) H) (g : G) (x : X) :
    J.toLeft g x = (J g⁻¹ (equiv G X x))⁻¹ := (rfl)

@[simp]
theorem toRight_toLeft (J : RightAutomorphyFactor G (LeftToRightAction G X) H) :
    J.toLeft.toRight = J := by
  ext; simp

end RightAutomorphyFactor

namespace AutomorphyFactor

open LeftToRightAction

section ToRight

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

@[simp]
theorem toLeft_toRight (K : AutomorphyFactor G X H) : K.toRight.toLeft = K := by
  ext; simp

/-- Inversion of the action and of the factor is a bijection between left automorphy factors and
right automorphy factors for the inverted action. -/
def toRightEquiv : AutomorphyFactor G X H ≃ RightAutomorphyFactor G (LeftToRightAction G X) H where
  toFun := toRight
  invFun := RightAutomorphyFactor.toLeft
  left_inv := toLeft_toRight
  right_inv := RightAutomorphyFactor.toRight_toLeft

@[simp]
theorem toRightEquiv_apply (K : AutomorphyFactor G X H) : toRightEquiv K = K.toRight := (rfl)

@[simp]
theorem toRightEquiv_symm_apply (J : RightAutomorphyFactor G (LeftToRightAction G X) H) :
    toRightEquiv.symm J = J.toLeft := (rfl)

/-- Inversion turns the left change of frame by `u` into the right change of frame by `u⁻¹`. -/
theorem toRight_changeFrame (K : AutomorphyFactor G X H) (u : X → H) :
    (K.changeFrame u).toRight = K.toRight.changeFrame fun y ↦ (u ((equiv G X).symm y))⁻¹ := by
  ext; simp [mul_assoc]

end ToRight

section ToRightSections

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]
  {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- A function on the inverted right action is a section of the inverted factor `K.toRight` if and
only if, read on `X`, it is a section of the left factor `K`. -/
theorem mem_sections_toRight_iff (K : AutomorphyFactor G X H) {f : LeftToRightAction G X → V} :
    f ∈ K.toRight.sections R V ↔ f ∘ equiv G X ∈ K.sections R V := by
  simp only [RightAutomorphyFactor.mem_sections_iff, mem_sections_iff, toRight_apply, inv_inv,
    Function.comp_apply]
  refine ⟨fun h g x ↦ by simpa [smul_equiv] using h g⁻¹ (equiv G X x), fun h g y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (equiv G X).surjective y
  simpa [smul_equiv] using h g⁻¹ x

/-- The isomorphism `f ↦ f ∘ (equiv G X).symm` from the sections of a left automorphy factor `K` to
the sections of its inverted right factor `K.toRight`. -/
def toRightSectionsEquiv (K : AutomorphyFactor G X H) :
    K.sections R V ≃ₗ[R] K.toRight.sections R V where
  toFun f := ⟨f.val ∘ (equiv G X).symm, (mem_sections_toRight_iff K).2 <| by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using f.property⟩
  invFun f := ⟨f.val ∘ equiv G X, (mem_sections_toRight_iff K).1 f.property⟩
  map_add' f f' := rfl
  map_smul' r f := rfl
  left_inv f := by ext; simp
  right_inv f := by ext; simp

@[simp]
theorem toRightSectionsEquiv_apply (K : AutomorphyFactor G X H) (f : K.sections R V)
    (y : LeftToRightAction G X) :
    (toRightSectionsEquiv K f : LeftToRightAction G X → V) y = (f : X → V) ((equiv G X).symm y) :=
  (rfl)

@[simp]
theorem toRightSectionsEquiv_symm_apply (K : AutomorphyFactor G X H)
    (f : K.toRight.sections R V) (x : X) :
    ((toRightSectionsEquiv K).symm f : X → V) x = (f : LeftToRightAction G X → V) (equiv G X x) :=
  (rfl)

end ToRightSections

end AutomorphyFactor

end TauCeti.AutomorphicBundles
