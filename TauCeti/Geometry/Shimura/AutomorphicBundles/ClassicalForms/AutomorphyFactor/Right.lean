/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor.Map

/-!
# Right automorphy cocycles and inverse coefficient descent

For a right action of `G` on `X`, a right cocycle with values in `H` satisfies
`J(g h, x) = J(g, x) J(h, x g)`. We use the existing type
`AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ`: reversing both products gives precisely this law,
without a second cocycle structure. Its values in `H` are accessed by `rightValue`.

For a left action, the associated right action is `x g = g⁻¹ • x`. Inverting the
left factor as well gives `J(g, x) = K(g⁻¹, x)⁻¹`. The equivalence `rightEquiv`
implements this conversion for left and right actions related by this identity.

Sections transform by `f(x g) = J(g, x)⁻¹ • f(x)`. They are the existing section
submodule after mapping coefficients by inversion from `Hᵐᵒᵖ` to `H`.
A frame change `b` gives `J'(g, x) = b(x)⁻¹ J(g, x) b(x g)` and
`f'(x) = b(x)⁻¹ • f(x)`. These formulas hold for noncommutative coefficient groups.

## References

* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via
  perfectoid modular varieties*, Ann. Inst. Fourier 73 (2023), Definition 6.5.
* G. Boxer, V. Pilloni, *Higher Coleman theory*, §6.3.1.
-/

public section

open MulOpposite

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

section RightValues

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Monoid H]

/-- The value in `H` of a right cocycle, represented by a factor with both
acting and coefficient monoids opposite. -/
def rightValue (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) (g : G) (x : X) : H :=
  unop (J (op g) x)

/-- Evaluate a right cocycle in terms of its underlying opposite-valued factor. -/
theorem rightValue_def (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) (g : G) (x : X) :
    J.rightValue g x = unop (J (op g) x) := (rfl)

/-- Bundle a right cocycle from its identity and ordered product laws. -/
def ofRightValue (j : G → X → H) (h_one : ∀ x, j 1 x = 1)
    (h_mul : ∀ g h x, j (g * h) x = j g x * j h (op g • x)) :
    AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ where
  toFun g x := op (j (unop g) x)
  map_one' x := by simpa using congrArg op (h_one x)
  map_mul' g h x := by simpa using congrArg op (h_mul (unop h) (unop g) x)

/-- The right values of the bundled cocycle are the original function. -/
@[simp]
theorem rightValue_ofRightValue (j : G → X → H) (h_one : ∀ x, j 1 x = 1)
    (h_mul : ∀ g h x, j (g * h) x = j g x * j h (op g • x)) (g : G) (x : X) :
    (ofRightValue j h_one h_mul).rightValue g x = j g x := (rfl)

/-- The identity value of a right cocycle. -/
@[simp]
theorem rightValue_one (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) (x : X) :
    J.rightValue 1 x = 1 := by
  simp [rightValue]

@[simp]
theorem one_rightValue (g : G) (x : X) :
    (1 : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ).rightValue g x = 1 := (rfl)

/-- The right cocycle law, with the shifted point in the second factor. -/
@[simp]
theorem rightValue_mul (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) (g h : G) (x : X) :
    J.rightValue (g * h) x = J.rightValue g x * J.rightValue h (op g • x) := by
  simp [rightValue, op_mul]

/-- Right cocycles are determined by their values in the coefficient monoid. -/
@[ext]
theorem rightValue_ext {J K : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ}
    (h : ∀ g x, J.rightValue g x = K.rightValue g x) : J = K := by
  ext g x
  exact unop_injective (h (unop g) x)

end RightValues

section RightGroup

variable {G X H : Type*} [Group G] [MulAction Gᵐᵒᵖ X] [DivisionMonoid H]

/-- The right cocycle inverse law at a translated point. -/
@[simp]
theorem rightValue_inv_smul (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) (g : G) (x : X) :
    J.rightValue g⁻¹ (op g • x) = (J.rightValue g x)⁻¹ := by
  simpa only [rightValue_def, op_inv, unop_inv] using
    congrArg unop (J.map_inv_smul (op g) x)

end RightGroup

section RightFrame

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Group H]

/-- The existing change of frame, on opposite coefficients, is the right gauge
`b(x)⁻¹ J(g, x) b(x g)`. -/
@[simp]
theorem rightValue_changeFrame (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ)
    (b : X → H) (g : G) (x : X) :
    (J.changeFrame (op ∘ b)).rightValue g x =
      (b x)⁻¹ * J.rightValue g x * b (op g • x) := by
  simp [rightValue, mul_assoc]

end RightFrame

section Conversion

variable {G X H : Type*} [DivisionMonoid G] [MulAction G X] [MulAction Gᵐᵒᵖ X] [DivisionMonoid H]

/-- Convert a left factor to a right cocycle by inverting both its group
argument and its value. The two base actions must be related by inversion. -/
def toRight (K : AutomorphyFactor G X H)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) :
    AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ where
  toFun g x := op ((K (unop g)⁻¹ x)⁻¹)
  map_one' x := by simp
  map_mul' g h x := by
    have hx := hX (unop h) x
    simp only [op_unop] at hx
    simp [hx]

@[simp]
theorem rightValue_toRight (K : AutomorphyFactor G X H)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) (g : G) (x : X) :
    (K.toRight hX).rightValue g x = (K g⁻¹ x)⁻¹ := (rfl)

/-- The trivial left factor converts to the trivial right cocycle. -/
@[simp]
theorem toRight_one (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) :
    (1 : AutomorphyFactor G X H).toRight hX = 1 := by
  apply rightValue_ext
  simp

/-- Recover a left factor from a right cocycle on the inverse base action. -/
def toLeft (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) : AutomorphyFactor G X H where
  toFun g x := (J.rightValue g⁻¹ x)⁻¹
  map_one' x := by simp
  map_mul' g h x := by
    simp only [mul_inv_rev, rightValue_mul, hX, inv_inv]

@[simp]
theorem toLeft_apply (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) (g : G) (x : X) :
    J.toLeft hX g x = (J.rightValue g⁻¹ x)⁻¹ := (rfl)

@[simp]
theorem toLeft_toRight (K : AutomorphyFactor G X H)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) :
    (K.toRight hX).toLeft hX = K := by
  ext; simp

@[simp]
theorem toRight_toLeft (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) :
    (J.toLeft hX).toRight hX = J := by
  apply rightValue_ext
  simp

/-- Left factors and right cocycles for the inverse base action carry the same data. -/
def rightEquiv (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) :
    AutomorphyFactor G X H ≃ AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ where
  toFun K := K.toRight hX
  invFun J := J.toLeft hX
  left_inv K := toLeft_toRight K hX
  right_inv J := toRight_toLeft J hX

@[simp]
theorem rightEquiv_apply (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x)
    (K : AutomorphyFactor G X H) : rightEquiv hX K = K.toRight hX := (rfl)

@[simp]
theorem rightEquiv_symm_apply (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x)
    (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) : (rightEquiv hX).symm J = J.toLeft hX := (rfl)

end Conversion

section FrameConversion

variable {G X H : Type*} [DivisionMonoid G] [MulAction G X] [MulAction Gᵐᵒᵖ X] [Group H]

/-- Converting a left frame change by `b` gives the right frame change by `b⁻¹`. -/
@[simp]
theorem toRight_changeFrame (K : AutomorphyFactor G X H)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) (b : X → H) :
    (K.changeFrame b).toRight hX = (K.toRight hX).changeFrame (op ∘ b⁻¹) := by
  apply rightValue_ext
  intro g x
  simp [hX, mul_assoc]

end FrameConversion

section Sections

variable {G X H : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [DivisionMonoid H]
  (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- Sections of a right cocycle transform by its inverse on the coefficients. -/
def rightSections (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) : Submodule R (X → V) :=
  (J.map (MulEquiv.inv' H).symm.toMonoidHom).sections R V

variable {R V}

/-- The inverse-coefficient transformation law for a right section. -/
@[simp]
theorem mem_rightSections_iff {J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ} {f : X → V} :
    f ∈ J.rightSections R V ↔
      ∀ (g : G) x, f (op g • x) = (J.rightValue g x)⁻¹ • f x := by
  simp only [rightSections, mem_sections_iff, map_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.inv'_symm_apply, Function.comp_apply, rightValue_def]
  exact MulOpposite.forall

/-- Inverting the action and the factor preserves the original left section law. -/
@[simp]
theorem rightSections_toRight {G : Type*} [DivisionMonoid G]
    [MulAction G X] [MulAction Gᵐᵒᵖ X] (K : AutomorphyFactor G X H)
    (hX : ∀ (g : G) (x : X), op g • x = g⁻¹ • x) :
    (K.toRight hX).rightSections R V = K.sections R V := by
  ext f
  simp only [mem_rightSections_iff, rightValue_toRight, inv_inv, hX, mem_sections_iff]
  exact (inv_surjective.forall (p := fun g : G ↦ ∀ x, f (g • x) = K g x • f x)).symm

end Sections

section FrameSections

variable {G X H R V : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [Group H]
  [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- A right change of frame identifies section modules by multiplying by `b⁻¹`. -/
def rightChangeFrameSectionsEquiv (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ) (b : X → H) :
    J.rightSections R V ≃ₗ[R] (J.changeFrame (op ∘ b)).rightSections R V :=
  ((J.map (MulEquiv.inv' H).symm.toMonoidHom).changeFrameSectionsEquiv (b⁻¹)).trans
    (LinearEquiv.ofEq _ _ (by
      simp only [rightSections, map_changeFrame, MulEquiv.coe_toMonoidHom,
        MulEquiv.inv'_symm_apply, Function.comp_def, unop_op, Pi.inv_def]))

@[simp]
theorem rightChangeFrameSectionsEquiv_apply (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ)
    (b : X → H) (f : J.rightSections R V) (x : X) :
    (J.rightChangeFrameSectionsEquiv b f : X → V) x = (b x)⁻¹ • (f : X → V) x := by
  -- `erw` unfolds `rightSections` in the subtype instances to match the section API;
  -- `rw` and `simp` cannot match these instances at their default transparency.
  erw [rightChangeFrameSectionsEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    changeFrameSectionsEquiv_apply]
  simp only [Pi.inv_apply]

@[simp]
theorem rightChangeFrameSectionsEquiv_symm_apply (J : AutomorphyFactor Gᵐᵒᵖ X Hᵐᵒᵖ)
    (b : X → H) (f : (J.changeFrame (op ∘ b)).rightSections R V) (x : X) :
    ((J.rightChangeFrameSectionsEquiv b).symm f : X → V) x = b x • (f : X → V) x := by
  -- As above, `erw` unfolds the `rightSections` subtype instances so that the section
  -- evaluation and equality-transport lemmas match, unlike `rw` or `simp`.
  erw [rightChangeFrameSectionsEquiv, LinearEquiv.symm_trans_apply,
    changeFrameSectionsEquiv_symm_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  simp only [Pi.inv_apply, inv_inv]

end FrameSections

end TauCeti.AutomorphicBundles.AutomorphyFactor
