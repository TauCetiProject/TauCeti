/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Elements of the Grothendieck group

Basic facts about the Grothendieck group `M^gp` of a commutative monoid `M`: the lift of a
monoid homomorphism `f : M →* G` to `M^gp` restricts to `f` on `M`, and every element `x` of
`M^gp` is a fraction of elements of `M`, in the form `x * b = a`. A monoid homomorphism
`f : M →* N` induces the group homomorphism `f^gp : M^gp →* N^gp`, functorially. Monoid
homomorphisms to a cancellative monoid out of a submonoid of `M^gp` containing `M` are determined
by their values on `M`.

## Main definitions

* `Algebra.GrothendieckGroup.map`: the homomorphism `f^gp : M^gp →* N^gp` induced by `f : M →* N`.
* `Algebra.GrothendieckGroup.mulEquivMultiplicativeInt`: the isomorphism
  `M^gp ≃* Multiplicative ℤ` induced by `e : M ≃* Multiplicative ℕ`.

## Main statements

* `Algebra.GrothendieckGroup.lift_of`: `lift f (of m) = f m`.
* `Algebra.GrothendieckGroup.exists_mul_of_eq_of`: every `x` satisfies `x * of b = of a` for
  some `a b : M`.
* `Algebra.GrothendieckGroup.map_of`, `Algebra.GrothendieckGroup.map_id`,
  `Algebra.GrothendieckGroup.map_comp`: `f^gp` extends `f`, functorially.
* `Algebra.GrothendieckGroup.map_injective`: `f^gp` is injective when `f` and `N →* N^gp` are.
* `Algebra.GrothendieckGroup.submonoid_hom_ext`: monoid homomorphisms to a cancellative monoid
  out of a submonoid of `M^gp` containing `M` agree once they agree on `M`.
-/

public section

namespace Algebra.GrothendieckGroup

variable {M G : Type*} [CommMonoid M] [CommGroup G]

/-- The lift of `f : M →* G` to the Grothendieck group restricts to `f` on `M`. Not `@[simp]`:
`simp` rewrites `of m` to `Localization.monoidOf ⊤ m` first. -/
@[to_additive
/-- The lift of `f : M →+ G` to the Grothendieck group restricts to `f` on `M`. -/]
theorem lift_of (f : M →* G) (m : M) : lift f (of m) = f m :=
  DFunLike.congr_fun (lift.symm_apply_apply f) m

/-- Every element `x` of the Grothendieck group is a fraction `a / b` of elements of `M`, in the
form `x * of b = of a`. -/
@[to_additive
/-- Every element `x` of the Grothendieck group is a difference `a - b` of elements of `M`, in
the form `x + b = a`. -/]
theorem exists_mul_of_eq_of (x : GrothendieckGroup M) : ∃ a b : M, x * of b = of a :=
  -- `of` is the localization map `Localization.monoidOf ⊤` at the top submonoid, whose `sec`
  -- picks such a representation.
  ⟨_, _, (Localization.monoidOf ⊤).sec_spec x⟩

/-- Monoid homomorphisms out of a submonoid `S` of the Grothendieck group `M^gp` that contains the
image of `M`, to a right-cancellative monoid, are equal once they agree on the image of `M`. -/
@[to_additive
/-- Additive monoid homomorphisms out of an additive submonoid `S` of the Grothendieck group of `M`
that contains the image of `M`, to a right-cancellative additive monoid, are equal once they agree
on the image of `M`. -/]
theorem submonoid_hom_ext {L : Type*} [Monoid L] [IsRightCancelMul L]
    {S : Submonoid (GrothendieckGroup M)} (hS : ∀ m, of m ∈ S) {f g : S →* L}
    (h : ∀ m, f ⟨of m, hS m⟩ = g ⟨of m, hS m⟩) : f = g := by
  ext x
  obtain ⟨a, b, hx⟩ := exists_mul_of_eq_of (x : GrothendieckGroup M)
  have hx' : x * ⟨of b, hS b⟩ = ⟨of a, hS a⟩ := Subtype.ext hx
  have hf := congrArg f hx'
  have hg := congrArg g hx'
  rw [map_mul] at hf hg
  exact mul_right_cancel (hf.trans ((h a).trans (hg.symm.trans (by rw [h b]))))

section Map

variable {N P : Type*} [CommMonoid N] [CommMonoid P]

/-- The group homomorphism `f^gp : M^gp →* N^gp` of Grothendieck groups induced by a monoid
homomorphism `f : M →* N`: the map of localizations at the top submonoids induced by `f`. -/
@[to_additive
/-- The group homomorphism of Grothendieck groups induced by an additive monoid homomorphism
`f : M →+ N`: the map of localizations at the top additive submonoids induced by `f`. -/]
noncomputable def map (f : M →* N) : GrothendieckGroup M →* GrothendieckGroup N :=
  (Localization.monoidOf ⊤).map (g := f) (fun _ ↦ Submonoid.mem_top _) (Localization.monoidOf ⊤)

/-- `f^gp` extends `f`. Not `@[simp]`, as for `lift_of`. -/
@[to_additive /-- The induced map of Grothendieck groups extends `f`. -/]
theorem map_of (f : M →* N) (m : M) : map f (of m) = of (f m) :=
  (Localization.monoidOf ⊤).map_eq _ m

@[to_additive (attr := simp)]
theorem map_id : map (MonoidHom.id M) = MonoidHom.id (GrothendieckGroup M) :=
  MonoidHom.ext (Localization.monoidOf ⊤).map_id

@[to_additive]
theorem map_comp (g : N →* P) (f : M →* N) : map (g.comp f) = (map g).comp (map f) :=
  ((Localization.monoidOf ⊤).map_comp_map _ _ _).symm

@[to_additive]
theorem map_map (g : N →* P) (f : M →* N) (x : GrothendieckGroup M) :
    map g (map f x) = map (g.comp f) x :=
  (Localization.monoidOf ⊤).map_map _ _ _ x

/-- If `N` embeds in its Grothendieck group, then an injective homomorphism `f : M →* N` induces an
injective homomorphism of Grothendieck groups. -/
@[to_additive
/-- If `N` embeds in its Grothendieck group, then an injective homomorphism `f : M →+ N` induces an
injective homomorphism of Grothendieck groups. -/]
theorem map_injective {f : M →* N} (hN : Function.Injective (of : N →* GrothendieckGroup N))
    (hf : Function.Injective f) : Function.Injective (map f) :=
  (Localization.monoidOf ⊤).map_injective_of_surjOn_or_injective _ (.inr hN) hf

end Map

section Nat

/-- An isomorphism `e : M ≃* Multiplicative ℕ` induces an isomorphism `M^gp ≃* Multiplicative ℤ`,
sending `of m` to `e m`. For additive monoids see `Algebra.GrothendieckAddGroup.addEquivInt`. -/
noncomputable def mulEquivMultiplicativeInt (e : M ≃* Multiplicative ℕ) :
    GrothendieckGroup M ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (lift ((Nat.castAddMonoidHom ℤ).toMultiplicative.comp e.toMonoidHom))
    (zpowersHom _ (of (e.symm (.ofAdd 1))))
    -- Both composites are the identity on a generator, where `lift_of` evaluates the lift.
    (lift.symm.injective <| (MonoidHom.cancel_right (f := e.symm.toMonoidHom)
        e.symm.surjective).1 <| MonoidHom.ext_mnat <| by
      simp only [lift_symm_apply, MonoidHom.comp_apply, lift_of]
      simp)
    (MonoidHom.ext_mint <| by
      simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, lift_of]
      simp)

/-- The isomorphism `mulEquivMultiplicativeInt e` sends `of m` to `e m`. Not `@[simp]`, as for
`lift_of`. -/
theorem mulEquivMultiplicativeInt_of (e : M ≃* Multiplicative ℕ) (m : M) :
    mulEquivMultiplicativeInt e (of m) = .ofAdd ((e m).toAdd : ℤ) :=
  lift_of _ m

/-- The inverse of `mulEquivMultiplicativeInt e` sends a natural number `n` to `of (e.symm n)`. -/
theorem mulEquivMultiplicativeInt_symm_ofAdd_natCast (e : M ≃* Multiplicative ℕ) (n : ℕ) :
    (mulEquivMultiplicativeInt e).symm (.ofAdd (n : ℤ)) = of (e.symm (.ofAdd n)) :=
  (mulEquivMultiplicativeInt e).symm_apply_eq.2 <| by
    rw [mulEquivMultiplicativeInt_of, MulEquiv.apply_symm_apply, toAdd_ofAdd]

end Nat

end Algebra.GrothendieckGroup
