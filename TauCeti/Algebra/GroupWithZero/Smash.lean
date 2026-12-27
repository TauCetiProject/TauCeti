/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.GroupWithZero.Prod
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# The smash product of monoids with zero

A monoid with zero is a monoid in pointed sets, the basepoint being its absorbing element `0`.
The smash product `M₀ ∧ N₀` of two monoids with zero is the quotient of the monoid `M₀ × N₀` that
collapses all pairs with a zero coordinate to one element. That element is absorbing, so
`M₀ ∧ N₀` is again a monoid with zero.

It is to monoids with zero what the direct product is to monoids: homomorphisms out of `M₀ ∧ N₀`
are pairs of homomorphisms out of `M₀` and `N₀` with commuting values, so among commutative
monoids with zero it is the coproduct. The product `M₀ × N₀` itself does not have this property,
since the elements `(0, 1)` and `(1, 0)` are nonzero.

The underlying pointed type is the smash product of pointed types, which is
`Pointed.smash` for types in a common universe.

## Main definitions

* `TauCeti.SmashProduct M₀ N₀`: the smash product, a `MonoidWithZero`, and a `CommMonoidWithZero`
  if both factors are commutative.
* `TauCeti.SmashProduct.mk`: the class of a pair.
* `TauCeti.SmashProduct.inl`, `TauCeti.SmashProduct.inr`: the homomorphisms from the factors.
* `TauCeti.SmashProduct.lift`: the homomorphism out of the smash product given by two homomorphisms
  with commuting values, unique by `TauCeti.SmashProduct.hom_ext`.
* `TauCeti.SmashProduct.map`: the smash product of two homomorphisms.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3 (pointed monoids).
-/

public section

namespace TauCeti

variable (M₀ N₀ : Type*) [MonoidWithZero M₀] [MonoidWithZero N₀]

/-- The congruence on `M₀ × N₀` identifying all pairs with a zero coordinate and nothing else. -/
private def smashCon : Con (M₀ × N₀) where
  r p q := p = q ∨ (p.1 = 0 ∨ p.2 = 0) ∧ (q.1 = 0 ∨ q.2 = 0)
  iseqv := ⟨fun _ ↦ .inl rfl, by grind, by grind⟩
  mul' {w x y z} h h' := by
    have key (p q : M₀ × N₀) (h : (p.1 = 0 ∨ p.2 = 0) ∨ q.1 = 0 ∨ q.2 = 0) :
        (p * q).1 = 0 ∨ (p * q).2 = 0 := by
      rw [Prod.fst_mul, Prod.snd_mul]
      rcases h with (h | h) | h | h <;> simp [h]
    rcases h with rfl | h
    · rcases h' with rfl | h'
      · exact .inl rfl
      · exact .inr ⟨key _ _ (.inr h'.1), key _ _ (.inr h'.2)⟩
    · exact .inr ⟨key _ _ (.inl h.1), key _ _ (.inl h.2)⟩

/-- The smash product of two monoids with zero: the quotient of the monoid `M₀ × N₀` collapsing
all pairs with a zero coordinate to a single element, which is the zero. -/
def SmashProduct : Type _ :=
  (smashCon M₀ N₀).Quotient

variable {M₀ N₀}

namespace SmashProduct

/-- The class of the pair `(x, y)` in the smash product. -/
def mk (x : M₀) (y : N₀) : SmashProduct M₀ N₀ :=
  (smashCon M₀ N₀).toQuotient (x, y)

/-- Two pairs have the same class exactly when they are equal or both have a zero coordinate. -/
theorem mk_eq_mk_iff {x x' : M₀} {y y' : N₀} :
    mk x y = mk x' y' ↔ x = x' ∧ y = y' ∨ (x = 0 ∨ y = 0) ∧ (x' = 0 ∨ y' = 0) :=
  (Con.eq _).trans (or_congr_left Prod.ext_iff)

/-- Induction on the smash product: it suffices to treat the classes of pairs. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : SmashProduct M₀ N₀ → Prop} (mk : ∀ x y, motive (mk x y))
    (a : SmashProduct M₀ N₀) : motive a :=
  Con.induction_on a fun p ↦ mk p.1 p.2

@[no_expose]
instance : Monoid (SmashProduct M₀ N₀) :=
  inferInstanceAs (Monoid (smashCon M₀ N₀).Quotient)

@[simp]
theorem mk_mul_mk (x x' : M₀) (y y' : N₀) : mk x y * mk x' y' = mk (x * x') (y * y') := (rfl)

@[simp]
theorem mk_one_one : mk (1 : M₀) (1 : N₀) = 1 := (rfl)

instance : Zero (SmashProduct M₀ N₀) := ⟨mk 0 0⟩

theorem zero_def : (0 : SmashProduct M₀ N₀) = mk 0 0 := (rfl)

instance : MonoidWithZero (SmashProduct M₀ N₀) where
  zero_mul := ind fun x y ↦ by rw [zero_def, mk_mul_mk, zero_mul, zero_mul]
  mul_zero := ind fun x y ↦ by rw [zero_def, mk_mul_mk, mul_zero, mul_zero]

/-- The class of a pair is zero exactly when one of its coordinates is. -/
@[simp]
theorem mk_eq_zero_iff {x : M₀} {y : N₀} : mk x y = 0 ↔ x = 0 ∨ y = 0 :=
  zero_def (M₀ := M₀) (N₀ := N₀) ▸ mk_eq_mk_iff.trans (by grind)

@[simp]
theorem mk_zero_left (y : N₀) : mk (0 : M₀) y = 0 := mk_eq_zero_iff.2 (.inl rfl)

@[simp]
theorem mk_zero_right (x : M₀) : mk x (0 : N₀) = 0 := mk_eq_zero_iff.2 (.inr rfl)

instance {M₀ N₀ : Type*} [CommMonoidWithZero M₀] [CommMonoidWithZero N₀] :
    CommMonoidWithZero (SmashProduct M₀ N₀) where
  mul_comm a b := by
    induction a with | mk x y
    induction b with | mk x' y'
    rw [mk_mul_mk, mk_mul_mk, mul_comm x, mul_comm y]

variable (M₀ N₀) in
/-- The homomorphism `x ↦ (x, 1)` from the first factor to the smash product. -/
def inl : M₀ →*₀ SmashProduct M₀ N₀ where
  toFun x := mk x 1
  map_zero' := mk_zero_left 1
  map_one' := mk_one_one
  map_mul' x x' := by rw [mk_mul_mk, one_mul]

variable (M₀ N₀) in
/-- The homomorphism `y ↦ (1, y)` from the second factor to the smash product. -/
def inr : N₀ →*₀ SmashProduct M₀ N₀ where
  toFun y := mk 1 y
  map_zero' := mk_zero_right 1
  map_one' := mk_one_one
  map_mul' y y' := by rw [mk_mul_mk, one_mul]

@[simp]
theorem inl_apply (x : M₀) : inl M₀ N₀ x = mk x 1 := (rfl)

@[simp]
theorem inr_apply (y : N₀) : inr M₀ N₀ y = mk 1 y := (rfl)

theorem inl_mul_inr (x : M₀) (y : N₀) : inl M₀ N₀ x * inr M₀ N₀ y = mk x y := by
  rw [inl_apply, inr_apply, mk_mul_mk, mul_one, one_mul]

theorem commute_inl_inr (x : M₀) (y : N₀) : Commute (inl M₀ N₀ x) (inr M₀ N₀ y) := by
  rw [commute_iff_eq, inl_apply, inr_apply, mk_mul_mk, mk_mul_mk]
  simp only [mul_one, one_mul]

variable {P₀ : Type*} [MonoidWithZero P₀]

/-- Homomorphisms out of the smash product are determined by their restrictions to the factors. -/
@[ext]
theorem hom_ext {f g : SmashProduct M₀ N₀ →*₀ P₀} (hl : f.comp (inl M₀ N₀) = g.comp (inl M₀ N₀))
    (hr : f.comp (inr M₀ N₀) = g.comp (inr M₀ N₀)) : f = g := by
  refine DFunLike.ext _ _ (ind fun x y ↦ ?_)
  have hx := DFunLike.congr_fun hl x
  have hy := DFunLike.congr_fun hr y
  rw [MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.comp_apply] at hx hy
  rw [← inl_mul_inr, map_mul, map_mul, hx, hy]

/-- The homomorphism `(x, y) ↦ f x * g y` out of the smash product given by two homomorphisms
with commuting values. -/
def lift (f : M₀ →*₀ P₀) (g : N₀ →*₀ P₀) (h : ∀ x y, Commute (f x) (g y)) :
    SmashProduct M₀ N₀ →*₀ P₀ where
  __ := (smashCon M₀ N₀).lift (MonoidHom.noncommCoprod (f : M₀ →* P₀) (g : N₀ →* P₀) h) <| by
    have key (p : M₀ × N₀) (hp : p.1 = 0 ∨ p.2 = 0) : f p.1 * g p.2 = 0 := by
      rcases hp with hp | hp <;> simp [hp]
    rintro p q (rfl | ⟨hp, hq⟩)
    exacts [rfl, (key p hp).trans (key q hq).symm]
  -- The class of `(0, 0)` is sent to `f 0 * g 0` by the computation rule of `Con.lift`.
  map_zero' := (congr_arg (· * g 0) (map_zero f)).trans (zero_mul _)

@[simp]
theorem lift_mk (f : M₀ →*₀ P₀) (g : N₀ →*₀ P₀) (h : ∀ x y, Commute (f x) (g y)) (x : M₀)
    (y : N₀) : lift f g h (mk x y) = f x * g y := (rfl)

@[simp]
theorem lift_comp_inl (f : M₀ →*₀ P₀) (g : N₀ →*₀ P₀) (h : ∀ x y, Commute (f x) (g y)) :
    (lift f g h).comp (inl M₀ N₀) = f := by
  ext x
  rw [MonoidWithZeroHom.comp_apply, inl_apply, lift_mk, map_one, mul_one]

@[simp]
theorem lift_comp_inr (f : M₀ →*₀ P₀) (g : N₀ →*₀ P₀) (h : ∀ x y, Commute (f x) (g y)) :
    (lift f g h).comp (inr M₀ N₀) = g := by
  ext y
  rw [MonoidWithZeroHom.comp_apply, inr_apply, lift_mk, map_one, one_mul]

section Map

variable {M₁ N₁ M₂ N₂ : Type*} [MonoidWithZero M₁] [MonoidWithZero N₁] [MonoidWithZero M₂]
  [MonoidWithZero N₂]

/-- The smash product `(x, y) ↦ (f x, g y)` of two homomorphisms. -/
def map (f : M₀ →*₀ M₁) (g : N₀ →*₀ N₁) : SmashProduct M₀ N₀ →*₀ SmashProduct M₁ N₁ :=
  lift ((inl M₁ N₁).comp f) ((inr M₁ N₁).comp g) fun _ _ ↦ by
    rw [MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.comp_apply]
    exact commute_inl_inr _ _

@[simp]
theorem map_mk (f : M₀ →*₀ M₁) (g : N₀ →*₀ N₁) (x : M₀) (y : N₀) :
    map f g (mk x y) = mk (f x) (g y) := by
  rw [map, lift_mk, MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.comp_apply, inl_mul_inr]

@[simp]
theorem map_comp_inl (f : M₀ →*₀ M₁) (g : N₀ →*₀ N₁) :
    (map f g).comp (inl M₀ N₀) = (inl M₁ N₁).comp f := by
  rw [map, lift_comp_inl]

@[simp]
theorem map_comp_inr (f : M₀ →*₀ M₁) (g : N₀ →*₀ N₁) :
    (map f g).comp (inr M₀ N₀) = (inr M₁ N₁).comp g := by
  rw [map, lift_comp_inr]

@[simp]
theorem map_id : map (.id M₀) (.id N₀) = .id (SmashProduct M₀ N₀) :=
  DFunLike.ext _ _ (ind fun x y ↦ by simp)

theorem map_comp_map (f' : M₁ →*₀ M₂) (g' : N₁ →*₀ N₂) (f : M₀ →*₀ M₁) (g : N₀ →*₀ N₁) :
    (map f' g').comp (map f g) = map (f'.comp f) (g'.comp g) :=
  DFunLike.ext _ _ (ind fun x y ↦ by simp)

end Map

end SmashProduct

end TauCeti
