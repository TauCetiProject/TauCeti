/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Operations

/-!
# Lifting homomorphisms through injections and surjections

A multiplicative or additive homomorphism lifts through an injective homomorphism if and only if
its values lie in the range of that homomorphism, and the lift is then unique. This gives
coefficient descent whenever the coefficient map is injective and the values of a character
already lie in its image.

Dually, a homomorphism out of a group factors through a surjective group homomorphism if and only
if it kills the kernel of that surjection, and the factorization is then unique. The target only
needs to be a monoid: a homomorphism out of a group lands in the units. Through a surjection
onto a finite product of commutative groups, the factorization into a commutative monoid is a
product of homomorphisms on the factors, and that family is unique.

## Main results

* `MonoidHom.existsUnique_comp_eq_iff_ker_le`: factoring through a surjection.
* `MonoidHom.existsUnique_forall_eq_prod_iff_ker_le`: factoring as `g ↦ ∏ i, ψ i (f g i)`
  through a surjection `f` onto a finite product.
* `MonoidHom.pi_eq_of_forall_prod_eq`: such a family `ψ` is determined by its products.
-/

public section

namespace MonoidHom

variable {M N P : Type*} [MulOne M] [MulOne N] [MulOne P]

/-- A homomorphism lifts uniquely through an injective homomorphism if and only if its values lie
in the range of that homomorphism. -/
@[to_additive /-- An additive homomorphism lifts uniquely through an injective additive
homomorphism if and only if its values lie in the range of that homomorphism. -/]
theorem existsUnique_comp_eq_iff_of_injective (χ : M →* P) (f : N →* P)
    (hf : Function.Injective f) :
    (∃! ψ : M →* N, f.comp ψ = χ) ↔ ∀ g, χ g ∈ Set.range f := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g => ⟨ψ g, by rw [← hψ, comp_apply]⟩, fun hχ => ?_⟩
  let ψ : M → N := fun g => (hχ g).choose
  have hψ g : f (ψ g) = χ g := (hχ g).choose_spec
  let ψ' : M →* N :=
    { toFun := ψ
      map_one' := hf (by simp [hψ])
      map_mul' := fun _ _ => hf (by simp [hψ]) }
  have hψ' : f.comp ψ' = χ := MonoidHom.ext hψ
  exact ⟨ψ', hψ', fun _ h => (MonoidHom.cancel_left hf).mp (h.trans hψ'.symm)⟩

/-- A homomorphism out of a group factors uniquely through a surjective group homomorphism if and
only if it kills the kernel of that surjection. The target may be any monoid. -/
@[to_additive /-- An additive homomorphism out of an additive group factors uniquely through a
surjective additive group homomorphism if and only if it kills the kernel of that surjection. The
target may be any additive monoid. -/]
theorem existsUnique_comp_eq_iff_ker_le {G H M : Type*} [Group G] [Group H] [Monoid M]
    (χ : G →* M) (f : G →* H) (hf : Function.Surjective f) :
    (∃! ψ : H →* M, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g hg => by
    rw [mem_ker, ← hψ, comp_apply, (mem_ker).mp hg, map_one], fun hχ => ?_⟩
  -- `χ` lands in the units of `M`, where `f` lifts through any homomorphism killing its kernel.
  have hker : f.ker ≤ χ.toHomUnits.ker := fun g hg => by
    simpa [mem_ker, Units.ext_iff] using hχ hg
  have hcomp : ((Units.coeHom M).comp (f.liftOfSurjective hf ⟨χ.toHomUnits, hker⟩)).comp f = χ := by
    ext g
    simp
  exact ⟨_, hcomp, fun ψ hψ => (cancel_right hf).mp (hψ.trans hcomp.symm)⟩

end MonoidHom

namespace Pi

/-- The inverse of `Pi.monoidHomMulEquiv` sends a family `ψ` to `a ↦ ∏ i, ψ i (a i)`. -/
@[to_additive (attr := simp) /-- The inverse of `Pi.addMonoidHomAddEquiv` sends a family `ψ` to
`a ↦ ∑ i, ψ i (a i)`. -/]
theorem monoidHomMulEquiv_symm_apply {ι M : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, CommMonoid (A i)] [CommMonoid M] (ψ : (i : ι) → A i →* M) (a : (i : ι) → A i) :
    (Pi.monoidHomMulEquiv A M).symm ψ a = ∏ i, ψ i (a i) := by
  -- The inverse function of `Pi.monoidHomMulEquiv` has no apply lemma; unfold it.
  change (∏ i, (ψ i).comp (Pi.evalMonoidHom A i)) a = _
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

end Pi

namespace MonoidHom

variable {G M ι : Type*} {A : ι → Type*} [Fintype ι] [CommMonoid M]

/-- Through a surjection onto a finite product, a family of homomorphisms on the factors is
determined by the products `g ↦ ∏ i, ψ i (f g i)`. -/
@[to_additive /-- Through a surjection onto a finite product, a family of additive
homomorphisms on the factors is determined by the sums `g ↦ ∑ i, ψ i (f g i)`. -/]
theorem pi_eq_of_forall_prod_eq [MulOneClass G] [∀ i, CommMonoid (A i)]
    (f : G →* (i : ι) → A i) (hf : Function.Surjective f) {ψ ψ' : (i : ι) → A i →* M}
    (h : ∀ g, ∏ i, ψ i (f g i) = ∏ i, ψ' i (f g i)) : ψ = ψ' := by
  classical
  refine (Pi.monoidHomMulEquiv A M).symm.injective
    ((cancel_right hf).mp (MonoidHom.ext fun g ↦ ?_))
  simpa only [comp_apply, Pi.monoidHomMulEquiv_symm_apply] using h g

/-- A homomorphism `χ` out of a group factors uniquely as `g ↦ ∏ i, ψ i (f g i)` through a
surjection `f` onto a finite product of commutative groups if and only if it kills the kernel of
`f`. The target may be any commutative monoid. -/
@[to_additive /-- An additive homomorphism `χ` out of an additive group factors uniquely as
`g ↦ ∑ i, ψ i (f g i)` through a surjection `f` onto a finite product of additive commutative
groups if and only if it kills the kernel of `f`. The target may be any additive commutative
monoid. -/]
theorem existsUnique_forall_eq_prod_iff_ker_le [Group G] [∀ i, CommGroup (A i)]
    (χ : G →* M) (f : G →* (i : ι) → A i) (hf : Function.Surjective f) :
    (∃! ψ : (i : ι) → A i →* M, ∀ g, χ g = ∏ i, ψ i (f g i)) ↔ f.ker ≤ χ.ker := by
  classical
  let e := Pi.monoidHomMulEquiv A M
  have key (ψ : (i : ι) → A i →* M) :
      (∀ g, χ g = ∏ i, ψ i (f g i)) ↔ (e.symm ψ).comp f = χ := by
    simp only [MonoidHom.ext_iff, comp_apply, e, Pi.monoidHomMulEquiv_symm_apply, eq_comm]
  exact (existsUnique_congr key).trans <|
    (e.toEquiv.existsUnique_congr_left (p := fun φ ↦ φ.comp f = χ)).symm.trans
      (existsUnique_comp_eq_iff_ker_le χ f hf)

end MonoidHom
