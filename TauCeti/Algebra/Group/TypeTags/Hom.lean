/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Additive homomorphisms as characters valued in a unit group

Mathlib's `AddMonoidHom.toMultiplicative` reads an additive homomorphism `M →+ N` as a monoid
homomorphism `Multiplicative M →* Multiplicative N`. When `N` is an additive group, the target
`Multiplicative N` is a group, so it is its own group of units through `toUnits`, and the
homomorphism becomes a character `Multiplicative M →* (Multiplicative N)ˣ`. This is the shape in
which Mathlib's duality theory for finite abelian groups states its results, with the characters of
`G` valued in `Mˣ` for a monoid `M` with enough roots of unity.

## Main definitions

* `MonoidHom.mulPowComp`: twist a multiplicative character by powers of a fixed element.
* `AddMonoidHom.toMultiplicativeUnits`: the equivalence
  `(M →+ N) ≃ (Multiplicative M →* (Multiplicative N)ˣ)`, with the evaluation lemmas
  `AddMonoidHom.toMultiplicativeUnits_apply_apply` and
  `AddMonoidHom.toMultiplicativeUnits_symm_apply_apply`.

* `MonoidHom.toIntLinearMapAddEquiv`: characters on a multiplicatively tagged additive group
  are integer-linear maps into the additively tagged target, compatibly with precomposition by
  `MonoidHom.toIntLinearMapAddEquiv_comp`.

## Main results

* `AddMonoidHom.toMultiplicativeLeftAddEquiv_apply`: applying
  `AddMonoidHom.toMultiplicativeLeftAddEquiv` evaluates to `Additive.ofMul` of
  `AddMonoidHom.toMultiplicativeLeft`.
* `AddMonoidHom.map_ofMul_conj`: an additive character of a group with values in a commutative
  monoid is invariant under conjugation.
* `AddMonoidHom.toMultiplicative_injective_iff`: reading an additive homomorphism
  multiplicatively preserves and reflects injectivity.
* `MonoidHom.toAdditive_surjective_iff`: a monoid homomorphism read additively, through
  `MonoidHom.toAdditive`, is surjective exactly when the homomorphism is.
* `MonoidHom.toAdditive_comp`: viewing a composite of monoid homomorphisms additively gives the
  composite of their additive homomorphisms.
-/

public section

namespace AddMonoidHom

/-- An additive homomorphism read multiplicatively is injective exactly when it is injective
as an additive homomorphism. -/
theorem toMultiplicative_injective_iff {M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (f : M →+ N) : Function.Injective f.toMultiplicative ↔ Function.Injective f := by
  rw [coe_toMultiplicative, Equiv.comp_injective, Equiv.injective_comp]

section

variable {M N : Type*} [AddZeroClass M] [AddGroup N]

/-- **Additive homomorphisms into an additive group are characters valued in its unit group**:
`M →+ N` read multiplicatively, through `AddMonoidHom.toMultiplicative`, lands in the group
`Multiplicative N`, which is its own group of units through `toUnits`. -/
def toMultiplicativeUnits : (M →+ N) ≃ (Multiplicative M →* (Multiplicative N)ˣ) :=
  AddMonoidHom.toMultiplicative.trans (MulEquiv.monoidHomCongrRightEquiv toUnits)

/-- The character attached to `f : M →+ N` sends `x` to the unit `ofAdd (f (toAdd x))`. -/
@[simp]
theorem toMultiplicativeUnits_apply_apply (f : M →+ N) (x : Multiplicative M) :
    toMultiplicativeUnits f x = toUnits (Multiplicative.ofAdd (f (Multiplicative.toAdd x))) :=
  (rfl)

/-- The additive homomorphism attached to a character `φ` sends `x` to the additive reading of the
underlying element of the unit `φ (ofAdd x)`. -/
@[simp]
theorem toMultiplicativeUnits_symm_apply_apply (φ : Multiplicative M →* (Multiplicative N)ˣ)
    (x : M) :
    toMultiplicativeUnits.symm φ x =
      Multiplicative.toAdd (φ (Multiplicative.ofAdd x) : Multiplicative N) :=
  (rfl)

end

/-- Applying `AddMonoidHom.toMultiplicativeLeftAddEquiv` is `AddMonoidHom.toMultiplicativeLeft`
followed by `Additive.ofMul`. -/
@[simp]
theorem toMultiplicativeLeftAddEquiv_apply {M N : Type*} [AddMonoid M] [CommMonoid N]
    (f : M →+ Additive N) :
    toMultiplicativeLeftAddEquiv f = Additive.ofMul (toMultiplicativeLeft f) :=
  (rfl)

/-- The additive group of multiplicative characters on an additive group is equivalent
to the group of integer-linear maps into the additively tagged target. -/
def _root_.MonoidHom.toIntLinearMapAddEquiv (M : Type*) [AddCommGroup M]
    (G : Type*) [CommGroup G] : Additive (Multiplicative M →* G) ≃+ (M →ₗ[ℤ] Additive G) :=
  AddMonoidHom.toMultiplicativeLeftAddEquiv.symm.trans (addMonoidHomLequivInt ℤ).toAddEquiv

/-- Linearize a character by viewing it as an additive homomorphism. -/
@[simp] theorem _root_.MonoidHom.toIntLinearMapAddEquiv_apply {M G : Type*}
    [AddCommGroup M] [CommGroup G] (φ : Multiplicative M →* G) :
    MonoidHom.toIntLinearMapAddEquiv M G (Additive.ofMul φ) =
      φ.toAdditiveRight.toIntLinearMap := (rfl)

/-- Linearization of characters commutes with precomposition by an integer-linear map. -/
theorem _root_.MonoidHom.toIntLinearMapAddEquiv_comp {M M' G : Type*}
    [AddCommGroup M] [AddCommGroup M'] [CommGroup G]
    (f : M →ₗ[ℤ] M') (φ : Multiplicative M' →* G) :
    MonoidHom.toIntLinearMapAddEquiv M G (Additive.ofMul
      (φ.comp f.toAddMonoidHom.toMultiplicative)) =
        (MonoidHom.toIntLinearMapAddEquiv M' G (Additive.ofMul φ)).comp f := by
  ext x
  simp only [MonoidHom.toIntLinearMapAddEquiv_apply, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditiveRight, Function.comp_apply,
    MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, LinearMap.toAddMonoidHom_coe,
    toAdd_ofAdd]

/-- **Characters are invariant under conjugation**: an additive character `Additive G →+ A` of a
group `G` with values in a commutative monoid takes the same value at `g * x * g⁻¹` and at `x`. -/
theorem map_ofMul_conj {G A : Type*} [Group G] [AddCommMonoid A] (φ : Additive G →+ A)
    (g x : G) : φ (Additive.ofMul (g * x * g⁻¹)) = φ (Additive.ofMul x) := by
  -- `φ (g x g⁻¹) = φ g + φ x + φ g⁻¹ = φ x + φ (g g⁻¹)`
  rw [ofMul_mul, ofMul_mul, map_add, map_add, add_right_comm, ← map_add, ← ofMul_mul]
  simp

end AddMonoidHom

namespace MonoidHom

/-- A monoid homomorphism read additively, through `MonoidHom.toAdditive`, is surjective exactly
when the homomorphism is. -/
theorem toAdditive_surjective_iff {α β : Type*} [MulOneClass α] [MulOneClass β] {f : α →* β} :
    Function.Surjective f.toAdditive ↔ Function.Surjective f := by
  rw [coe_toAdditive, Equiv.comp_surjective, Equiv.surjective_comp]

/-- Viewing a composite of monoid homomorphisms additively gives the composite of their additive
homomorphisms. -/
@[simp]
theorem toAdditive_comp {α β γ : Type*} [MulOneClass α] [MulOneClass β] [MulOneClass γ]
    (g : β →* γ) (f : α →* β) :
    (g.comp f).toAdditive = g.toAdditive.comp f.toAdditive :=
  AddMonoidHom.ext fun _ ↦ rfl

end MonoidHom

namespace MonoidHom

/-- The character `a ↦ χ (Multiplicative.ofAdd (k a.toAdd)) * u ^ d a.toAdd`, obtained by
multiplying the pullback of `χ` along `k` pointwise by powers of `u`. -/
def mulPowComp {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [CommMonoid C]
    (χ : Multiplicative B →* C) (k : A →+ B) (d : A →+ ℕ) (u : C) :
    Multiplicative A →* C :=
  χ.comp k.toMultiplicative * (powersHom C u).comp d.toMultiplicative

@[simp] theorem mulPowComp_apply {A B C : Type*}
    [AddZeroClass A] [AddZeroClass B] [CommMonoid C]
    (χ : Multiplicative B →* C) (k : A →+ B) (d : A →+ ℕ) (u : C) (a : Multiplicative A) :
    mulPowComp χ k d u a =
      χ (Multiplicative.ofAdd (k a.toAdd)) * u ^ d a.toAdd := (rfl)

end MonoidHom
