/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.RepresentationTheory.Intertwining

/-!
# The automorphism group of a non-associative algebra

An **automorphism** of a unital, not necessarily associative, `R`-algebra `A` is an `R`-linear
equivalence of `A` that fixes `1` and preserves the product. Mathlib's `A ≃ₐ[R] A` needs `A` to be
an associative semiring, and it has no bundled equivalences of nonunital algebras, so this file
builds the automorphisms of a general `A` as a subgroup `TauCeti.automorphismGroup R A` of the
linear automorphisms of `A`. It is the group counterpart of the derivation Lie algebra
`TauCeti.derivationLieAlgebra R A`; for the split octonions it is the group of type `G₂`
(`TauCeti/Algebra/Octonion/Automorphism.lean`).

## Main definitions

* `TauCeti.automorphismGroup R A`: the `R`-linear equivalences of `A` that fix `1` and preserve
  multiplication.
* `TauCeti.automorphismGroup.representation`: the linear action induced by a monoid homomorphism
  into the automorphism group.
* `TauCeti.automorphismGroup.representationConj`: the intertwining equivalence for conjugate
  homomorphisms.

## Main results

* `TauCeti.mem_automorphismGroup_iff_map_mul`: a linear equivalence preserving the product
  automatically fixes `1`.
* `TauCeti.eq_of_adjoin_eq_top_of_eqOn`: two automorphisms agreeing on a set generating `A` as a
  nonunital algebra are equal.
-/

public section

namespace TauCeti

section Defs

variable (R A : Type*) [CommSemiring R] [NonAssocSemiring A] [Module R A]

/-- **The automorphism group of a non-associative algebra**: the `R`-linear equivalences `g` of `A`
with `g 1 = 1` and `g (x * y) = g x * g y` for all `x`, `y`. -/
def automorphismGroup : Subgroup (A ≃ₗ[R] A) where
  carrier := {g | g 1 = 1 ∧ ∀ x y, g (x * y) = g x * g y}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨?_, fun x y => ?_⟩
    · simp [hh.1, hg.1]
    · simp [hh.2, hg.2]
  inv_mem' {g} hg := by
    refine ⟨?_, fun x y => ?_⟩
    · rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq, hg.1]
    · rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq, hg.2, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]

variable {R A}

theorem mem_automorphismGroup_iff {g : A ≃ₗ[R] A} :
    g ∈ automorphismGroup R A ↔ g 1 = 1 ∧ ∀ x y, g (x * y) = g x * g y :=
  Iff.rfl

variable {g : A ≃ₗ[R] A}

@[simp]
theorem map_one_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R A) : g 1 = 1 :=
  hg.1

@[simp]
theorem map_mul_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R A) (x y : A) :
    g (x * y) = g x * g y :=
  hg.2 x y

/-- A linear equivalence of `A` preserving multiplication is an automorphism: it automatically
fixes `1`. -/
theorem mem_automorphismGroup_iff_map_mul :
    g ∈ automorphismGroup R A ↔ ∀ x y, g (x * y) = g x * g y := by
  refine ⟨fun hg => hg.2, fun hmul => ⟨?_, hmul⟩⟩
  -- `g` is surjective, so `g 1` is a left identity and `g 1 = g 1 * 1 = 1`.
  have := hmul 1 (g.symm 1)
  rwa [one_mul, LinearEquiv.apply_symm_apply, mul_one, eq_comm] at this

end Defs

namespace automorphismGroup

section Representation

variable {R A Γ : Type*} [CommSemiring R] [NonAssocSemiring A] [Module R A] [Monoid Γ]

/-- An automorphism-valued parameter acts linearly by evaluating its automorphisms. -/
def representation (ρ : Γ →* automorphismGroup R A) : Representation R Γ A :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((automorphismGroup R A).subtype.comp ρ)

/-- The action of `representation ρ` at `γ` evaluates the automorphism `ρ γ`. -/
@[simp] theorem representation_apply (ρ : Γ →* automorphismGroup R A) (γ : Γ) (x : A) :
    representation ρ γ x = (ρ γ).val x := by
  rw [representation]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_toLinearMap]

/-- The automorphism `a` intertwines the action of `ρ` with that of the conjugate of `ρ` by `a`. -/
def representationConj (ρ : Γ →* automorphismGroup R A) (a : automorphismGroup R A) :
    (representation ρ).Equiv
      (representation ((MulAut.conj a).toMonoidHom.comp ρ)) :=
  Representation.Equiv.mk a.val fun γ ↦ by
    have hγ : a * ρ γ = MulAut.conj a (ρ γ) * a := by
      simp [MulAut.conj_apply, mul_assoc]
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, representation_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_mul, mul_apply_eq_comp]
      using congrArg (fun u : automorphismGroup R A ↦ u.val x) hγ

/-- The linear equivalence underlying `representationConj ρ a` is `a`. -/
@[simp] theorem representationConj_toLinearEquiv (ρ : Γ →* automorphismGroup R A)
    (a : automorphismGroup R A) : (representationConj ρ a).toLinearEquiv = a.val := by
  rw [representationConj, Representation.Equiv.toLinearEquiv_mk']

end Representation

end automorphismGroup

section Adjoin

variable {R A : Type*} [CommSemiring R] [NonAssocSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {g h : A ≃ₗ[R] A}

/-- An automorphism of `A`, as a homomorphism of nonunital algebras. -/
private def toNonUnitalAlgHom (hg : g ∈ automorphismGroup R A) : A →ₙₐ[R] A where
  toFun := g
  map_smul' := g.map_smul
  map_zero' := g.map_zero
  map_add' := g.map_add
  map_mul' := map_mul_of_mem_automorphismGroup hg

/-- **Two automorphisms of `A` agreeing on a generating set are equal**: if `s` generates `A` as
a nonunital algebra, in particular if `s` spans `A`, then an automorphism is determined by its
values on `s`. -/
theorem eq_of_adjoin_eq_top_of_eqOn (hg : g ∈ automorphismGroup R A)
    (hh : h ∈ automorphismGroup R A) {s : Set A} (hs : NonUnitalAlgebra.adjoin R s = ⊤)
    (hgh : Set.EqOn g h s) : g = h := by
  have hle : NonUnitalAlgebra.adjoin R s ≤
      NonUnitalAlgHom.equalizer (toNonUnitalAlgHom hg) (toNonUnitalAlgHom hh) :=
    NonUnitalAlgebra.adjoin_le hgh
  rw [hs] at hle
  exact LinearEquiv.ext fun x =>
    (NonUnitalAlgHom.mem_equalizer _ _ x).1 (hle NonUnitalAlgebra.mem_top)

end Adjoin

end TauCeti
