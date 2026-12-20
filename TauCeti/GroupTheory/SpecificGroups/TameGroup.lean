/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
public import TauCeti.GroupTheory.GroupAction.ConjAct.Power
import TauCeti.GroupTheory.GroupAction.Burnside

/-!
# Homomorphisms from the tame group

Let `q` be a natural number. The tame group is the abstract group with two generators `τ` and `Fr`
and the one relation `Fr * τ * Fr⁻¹ = τ ^ q`. A homomorphism to a group `H` is a pair of elements of
`H` with this relation. For a given image `x` of `τ`, the possible images of `Fr` form a torsor
under the centralizer of `x`, if there is one (`MulAction.stabilizerEquivTransporter` for
conjugation).

This file proves that the homomorphisms are in bijection with the pairs of a conjugacy class `C` of
`H` with `C ^ q = C` and an element of `H`. The proof is Burnside's lemma for an equivariant map
(`MulActionHom.transporterPairsEquiv`), applied to the conjugation action of `H` on itself and the
`q`-th power map.

## Main declarations

* `TauCeti.TameGroup`: the group with the generators `TauCeti.TameGroup.τ` and
  `TauCeti.TameGroup.Fr` and the tame relation.
* `TauCeti.TameGroup.lift`: the homomorphism with given values at the generators.
* `TauCeti.TameGroup.homEquiv`: homomorphisms are pairs with the tame relation.
* `TauCeti.TameGroup.homEquivConjClasses`: the bijection with classes and elements.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

namespace TauCeti

open GraphOfGroups

/-- The group with two generators `τ` and `Fr` and the relation `Fr * τ * Fr⁻¹ = τ ^ q`. This is an
abstract discrete group. In the tame Weil group of a local field with residue field of `q` elements,
a lift of the arithmetic Frobenius (the inverse of a geometric Frobenius) and a generator of tame
inertia satisfy this relation. -/
abbrev TameGroup (q : ℕ) : Type :=
  PresentedGroup {baumslagSolitarRelator (q : ℤ) 1}

namespace TameGroup

variable (q : ℕ)

/-- The generator `τ` of the tame group, which stands for a generator of tame inertia. -/
def τ : TameGroup q :=
  PresentedGroup.of false

/-- The generator `Fr` of the tame group, which stands for a lift of the arithmetic Frobenius,
the inverse of a geometric Frobenius. -/
def Fr : TameGroup q :=
  PresentedGroup.of true

theorem τ_def : τ q = PresentedGroup.of false :=
  (rfl)

theorem Fr_def : Fr q = PresentedGroup.of true :=
  (rfl)

/-- The defining relation of the tame group. -/
@[simp]
theorem Fr_mul_τ_mul_Fr_inv : Fr q * τ q * (Fr q)⁻¹ = τ q ^ q := by
  have h := baumslagSolitarRelator_relation (q : ℤ) 1
  rwa [zpow_one, zpow_natCast] at h

variable {q} {H : Type*} [Group H]

/-- A homomorphism from the tame group is determined by its values at `τ` and `Fr`. -/
@[ext]
theorem hom_ext {f g : TameGroup q →* H} (hτ : f (τ q) = g (τ q)) (hFr : f (Fr q) = g (Fr q)) :
    f = g :=
  PresentedGroup.ext fun
    | false => hτ
    | true => hFr

/-- The homomorphism from the tame group with given values `x` at `τ` and `y` at `Fr`. -/
def lift {x y : H} (h : y * x * y⁻¹ = x ^ q) : TameGroup q →* H :=
  PresentedGroup.toGroup (f := fun b ↦ cond b y x) (by
    rintro _ rfl
    rw [lift_baumslagSolitarRelator, zpow_one, zpow_natCast, mul_inv_eq_one]
    exact h)

@[simp]
theorem lift_τ {x y : H} (h : y * x * y⁻¹ = x ^ q) : lift h (τ q) = x :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_Fr {x y : H} (h : y * x * y⁻¹ = x ^ q) : lift h (Fr q) = y :=
  PresentedGroup.toGroup.of _

variable (H) (q)

/-- **Homomorphisms from the tame group are pairs with the tame relation.** The homomorphism `f`
goes to the pair `(f τ, f Fr)`. -/
def homEquiv : (TameGroup q →* H) ≃ {p : H × H // p.2 * p.1 * p.2⁻¹ = p.1 ^ q} where
  toFun f := ⟨(f (τ q), f (Fr q)), by
    rw [← map_pow, ← Fr_mul_τ_mul_Fr_inv, map_mul, map_mul, map_inv]⟩
  invFun p := lift p.property
  left_inv f := hom_ext (lift_τ _) (lift_Fr _)
  right_inv p := Subtype.ext (Prod.ext (lift_τ _) (lift_Fr _))

variable {H q}

@[simp]
theorem coe_homEquiv_apply (f : TameGroup q →* H) :
    (homEquiv q H f : H × H) = (f (τ q), f (Fr q)) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply_τ (p : {p : H × H // p.2 * p.1 * p.2⁻¹ = p.1 ^ q}) :
    (homEquiv q H).symm p (τ q) = p.val.1 :=
  lift_τ p.property

@[simp]
theorem homEquiv_symm_apply_Fr (p : {p : H × H // p.2 * p.1 * p.2⁻¹ = p.1 ^ q}) :
    (homEquiv q H).symm p (Fr q) = p.val.2 :=
  lift_Fr p.property

variable (H) (q) in
/-- Homomorphisms from the tame group as the pairs to which `MulActionHom.transporterPairsEquiv`
applies: the value at `Fr` acts by conjugation. -/
private def homEquivTransporterPairs :
    (TameGroup q →* H) ≃
      {z : H × ConjAct H // z.2 • z.1 = (MulActionHom.id (ConjAct H) (X := H) ^ q) z.1} :=
  (homEquiv q H).trans <|
    ((Equiv.refl H).prodCongr ConjAct.toConjAct.toEquiv).subtypeEquiv fun p ↦ by
      simp [ConjAct.toConjAct_smul]

private theorem homEquivTransporterPairs_fst (f : TameGroup q →* H) :
    (homEquivTransporterPairs q H f).val.1 = f (τ q) :=
  (rfl)

variable (H) (q) in
/-- **Homomorphisms from the tame group by the class of inertia.** They are in bijection with the
pairs of a conjugacy class that is equal to its `q`-th power and an element of `H`. The class is the
one of the value at `τ`. The element depends on choices: for a fixed value `x` at `τ`, the values at
`Fr` form a torsor under the centralizer of `x`. -/
noncomputable def homEquivConjClasses :
    (TameGroup q →* H) ≃ {C : ConjClasses H // C ^ q = C} × H :=
  (homEquivTransporterPairs q H).trans
    ((MulActionHom.id (ConjAct H) (X := H) ^ q).transporterPairsEquiv.trans
    ((ConjAct.fixedOrbitsEquivConjClasses H q).prodCongr ConjAct.ofConjAct.toEquiv))

/-- The conjugacy class of a homomorphism `f` from the tame group is the class of `f τ`. -/
@[simp]
theorem coe_homEquivConjClasses_fst (f : TameGroup q →* H) :
    ((homEquivConjClasses q H f).1 : ConjClasses H) = ConjClasses.mk (f (τ q)) := by
  simp [homEquivConjClasses, homEquivTransporterPairs_fst]

end TameGroup

end TauCeti
