/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
public import TauCeti.GroupTheory.GroupAction.ConjAct.Conjugators

/-!
# Homomorphisms from the tame group

Let `q` be a natural number. The tame group has generators `τ` and `arithFr`
and the relation `arithFr * τ * arithFr⁻¹ = τ ^ q`. A homomorphism to `H` is a pair in
`H` with this relation. For a given image `x` of `τ`, the possible images of `arithFr` form a torsor
under the centralizer of `x`, if there is one (`MulAction.stabilizerEquivTransporter` for
conjugation).

The fibre of evaluation at `τ` over `x` consists of the conjugators from `x` to `x ^ q`.

## Main declarations

* `TauCeti.TameGroup`: the group with the generators `TauCeti.TameGroup.τ` and
  `TauCeti.TameGroup.arithFr` and the tame relation.
* `TauCeti.TameGroup.lift`: the homomorphism with given values at the generators.
* `TauCeti.TameGroup.homEquiv`: homomorphisms are pairs with the tame relation.
* `TauCeti.TameGroup.fiberEquivConjugators`: evaluation at `arithFr` on a fixed inertia fibre.
* `TauCeti.TameGroup.centralizerEquivFiber`: a choice of conjugator identifies this fibre with
  the centralizer.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

namespace TauCeti

open GraphOfGroups

/-- The group with generators `τ` and `arithFr` and the relation `arithFr * τ * arithFr⁻¹ = τ ^ q`.
In the tame Weil group of a local field with residue field of `q` elements,
a lift of the arithmetic Frobenius (the inverse of a geometric Frobenius) and a generator of tame
inertia satisfy this relation. -/
def TameGroup (q : ℕ) : Type :=
  PresentedGroup {baumslagSolitarRelator (q : ℤ) 1}

namespace TameGroup

variable (q : ℕ)

instance : Group (TameGroup q) :=
  inferInstanceAs (Group (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1}))

/-- The generator `τ` of the tame group, which stands for a generator of tame inertia. -/
def τ : TameGroup q :=
  PresentedGroup.of false

/-- The generator `arithFr` of the tame group, which stands for a lift of the arithmetic Frobenius,
the inverse of a geometric Frobenius. -/
def arithFr : TameGroup q :=
  PresentedGroup.of true

private theorem τ_def : τ q = PresentedGroup.of false :=
  (rfl)

private theorem arithFr_def : arithFr q = PresentedGroup.of true :=
  (rfl)

/-- The defining relation of the tame group. -/
@[simp]
theorem arithFr_mul_τ_mul_arithFr_inv : arithFr q * τ q * (arithFr q)⁻¹ = τ q ^ q := by
  have h := baumslagSolitarRelator_relation (q : ℤ) 1
  rw [zpow_one, zpow_natCast] at h
  rw [arithFr_def, τ_def]
  exact h

variable {q} {H : Type*} [Group H]

/-- A homomorphism from the tame group is determined by its values at `τ` and `arithFr`. -/
@[ext]
theorem hom_ext {f g : TameGroup q →* H} (hτ : f (τ q) = g (τ q))
    (hFr : f (arithFr q) = g (arithFr q)) :
    f = g :=
  PresentedGroup.ext fun
    | false => hτ
    | true => hFr

/-- The homomorphism from the tame group with given values `x` at `τ` and `y` at `arithFr`. -/
def lift {x y : H} (h : y * x * y⁻¹ = x ^ q) : TameGroup q →* H :=
  PresentedGroup.toGroup (f := fun b ↦ cond b y x) (by
    rintro _ rfl
    rw [lift_baumslagSolitarRelator, zpow_one, zpow_natCast, mul_inv_eq_one]
    exact h)

@[simp]
theorem lift_τ {x y : H} (h : y * x * y⁻¹ = x ^ q) : lift h (τ q) = x :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_arithFr {x y : H} (h : y * x * y⁻¹ = x ^ q) : lift h (arithFr q) = y :=
  PresentedGroup.toGroup.of _

/-- The images of Frobenius and tame inertia satisfy the tame relation. -/
theorem map_arithFr_mul_map_τ_mul_inv (f : TameGroup q →* H) :
    f (arithFr q) * f (τ q) * (f (arithFr q))⁻¹ = f (τ q) ^ q := by
  rw [← map_pow, ← arithFr_mul_τ_mul_arithFr_inv, map_mul, map_mul, map_inv]

variable (H) (q)

/-- **Homomorphisms from the tame group are pairs with the tame relation.** The homomorphism `f`
goes to the pair `(f τ, f arithFr)`. -/
def homEquiv : (TameGroup q →* H) ≃ {p : H × H // p.2 * p.1 * p.2⁻¹ = p.1 ^ q} where
  toFun f := ⟨(f (τ q), f (arithFr q)), map_arithFr_mul_map_τ_mul_inv f⟩
  invFun p := lift p.property
  left_inv _ := hom_ext (lift_τ _) (lift_arithFr _)
  right_inv _ := Subtype.ext (Prod.ext (lift_τ _) (lift_arithFr _))

variable {H q}

@[simp]
theorem coe_homEquiv_apply (f : TameGroup q →* H) :
    (homEquiv q H f : H × H) = (f (τ q), f (arithFr q)) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply_τ (p : {p : H × H // p.2 * p.1 * p.2⁻¹ = p.1 ^ q}) :
    (homEquiv q H).symm p (τ q) = p.val.1 :=
  lift_τ p.property

@[simp]
theorem homEquiv_symm_apply_arithFr (p : {p : H × H // p.2 * p.1 * p.2⁻¹ = p.1 ^ q}) :
    (homEquiv q H).symm p (arithFr q) = p.val.2 :=
  lift_arithFr p.property

/-- On the fibre over `x` of evaluation at `τ`, evaluation at `arithFr` gives the conjugators from
`x` to `x ^ q`. -/
def fiberEquivConjugators (q : ℕ) (x : H) :
    {f : TameGroup q →* H // f (τ q) = x} ≃ {y : H // y * x * y⁻¹ = x ^ q} where
  toFun f := ⟨f.val (arithFr q), by
    simpa only [f.property] using map_arithFr_mul_map_τ_mul_inv f.val⟩
  invFun y := ⟨lift y.property, lift_τ y.property⟩
  left_inv f := by
    apply Subtype.ext
    apply hom_ext
    · rw [lift_τ, f.property]
    · rw [lift_arithFr]
  right_inv y := Subtype.ext (lift_arithFr y.property)

@[simp]
theorem coe_fiberEquivConjugators_apply {x : H} (f : {f : TameGroup q →* H // f (τ q) = x}) :
    (fiberEquivConjugators q x f : H) = f.val (arithFr q) :=
  (rfl)

@[simp]
theorem fiberEquivConjugators_symm_apply_arithFr {x : H} (y : {y : H // y * x * y⁻¹ = x ^ q}) :
    ((fiberEquivConjugators q x).symm y).val (arithFr q) = y.val :=
  lift_arithFr y.property

/-- Given one possible image `y` of Frobenius, the fibre over `x` of evaluation at tame inertia
is parametrized by the centralizer of `x`. -/
def centralizerEquivFiber {x y : H} (h : y * x * y⁻¹ = x ^ q) :
    Subgroup.centralizer {x} ≃ {f : TameGroup q →* H // f (τ q) = x} :=
  (TauCeti.centralizerEquivConjugators h).trans (fiberEquivConjugators q x).symm

@[simp]
theorem centralizerEquivFiber_apply_arithFr {x y : H} (h : y * x * y⁻¹ = x ^ q)
    (u : Subgroup.centralizer {x}) :
    (centralizerEquivFiber h u).val (arithFr q) = y * u.val :=
  (fiberEquivConjugators_symm_apply_arithFr (TauCeti.centralizerEquivConjugators h u)).trans
    (TauCeti.coe_centralizerEquivConjugators_apply h u)

@[simp]
theorem coe_centralizerEquivFiber_symm_apply {x y : H} (h : y * x * y⁻¹ = x ^ q)
    (f : {f : TameGroup q →* H // f (τ q) = x}) :
    ((centralizerEquivFiber h).symm f).val = y⁻¹ * f.val (arithFr q) :=
  TauCeti.coe_centralizerEquivConjugators_symm_apply h (fiberEquivConjugators q x f)

end TameGroup

end TauCeti
