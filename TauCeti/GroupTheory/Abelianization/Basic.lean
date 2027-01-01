/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.Commutator.Basic

/-!
# Elementary facts about the abelianization

Conjugate elements have the same image in the abelianization
(`Group.Abelianization.of_inv_mul_mul`),
and written additively, the abelianization map sends products to sums in either order
(`Group.Abelianization.ofMul_of_add_ofMul_of`). An element has trivial image exactly when it lies in
the commutator subgroup (`Group.Abelianization.of_eq_one_iff`), so the abelianization map of a
commutative group is injective (`Group.Abelianization.of_injective`). The homomorphism induced by
an injective homomorphism to a commutative group is injective
(`Group.Abelianization.lift_injective`), every homomorphism to a commutative monoid is trivial on
the commutator subgroup (`MonoidHom.commutator_le_ker`), and isomorphisms out of an abelianization
are determined by their values on classes (`Group.Abelianization.mulEquiv_ext`).
Every element of the additive abelianization is the class of a group element
(`Group.Abelianization.exists_eq_ofMul_of`). A surjective homomorphism induces a surjection on
abelianizations (`Group.Abelianization.map_surjective`). The abelianization of a product of two
groups is the product of their abelianizations (`Group.Abelianization.prodMulEquiv`).
-/

public section

namespace Group.Abelianization

variable {G : Type*} [Group G]

/-- Conjugate elements have the same image in the abelianization. -/
@[simp]
lemma of_inv_mul_mul (p q : G) : of (p⁻¹ * q * p) = of q := by
  simp only [map_mul, map_inv, inv_mul_cancel_comm]

/-- Written additively, the abelianization map sends the product `q * p` to the sum of the images
of `p` and `q`. -/
lemma ofMul_of_add_ofMul_of (p q : G) :
    Additive.ofMul (of p) + Additive.ofMul (of q) = Additive.ofMul (of (q * p)) := by
  simp [mul_comm]

/-- An element has trivial image in the abelianization exactly when it is in the commutator
subgroup. -/
@[simp]
theorem of_eq_one_iff {g : G} : of g = 1 ↔ g ∈ commutator G := by
  rw [← MonoidHom.mem_ker, ker_of]

/-- Written additively, every element of the abelianization is the class of a group element. -/
theorem exists_eq_ofMul_of (x : Additive (Group.Abelianization G)) : ∃ g : G, x = .ofMul (of
    g) := by
  obtain ⟨g, hg⟩ : ∃ g, of g = x.toMul := QuotientGroup.mk_surjective x.toMul
  exact ⟨g, by rw [hg, ofMul_toMul]⟩

/-- The commutator subgroup lies in the kernel of every homomorphism to a commutative monoid. For a
commutative group as target this is `Group.Abelianization.commutator_le_ker`. -/
theorem _root_.MonoidHom.commutator_le_ker {M : Type*} [CommMonoid M] (f : G →* M) :
    commutator G ≤ f.ker :=
  (Group.Abelianization.commutator_le_ker f.toHomUnits).trans f.ker_toHomUnits.le

/-- The abelianization map of a commutative group is injective. -/
theorem of_injective [IsMulCommutative G] : Function.Injective (of (G := G)) :=
  (MonoidHom.ker_eq_bot_iff _).1 (by rw [ker_of, commutator_eq_bot])

/-- The homomorphism induced on the abelianization by an injective homomorphism to a commutative
group is injective. -/
theorem lift_injective {A : Type*} [Group A] [IsMulCommutative A] {f : G →* A}
    (hf : Function.Injective f) : Function.Injective (lift f) := by
  intro a b h
  obtain ⟨g, rfl⟩ := surjective_of G a
  obtain ⟨g', rfl⟩ := surjective_of G b
  rw [lift_apply_of, lift_apply_of] at h
  rw [hf h]

/-- Two isomorphisms out of an abelianization agree if they agree on the classes of elements. -/
theorem mulEquiv_ext {M : Type*} [Monoid M] {e e' : Group.Abelianization G ≃* M}
    (h : ∀ x : G, e (of x) = e' (of x)) : e = e' :=
  MulEquiv.toMonoidHom_injective (hom_ext _ _ (MonoidHom.ext h))

/-- A surjective homomorphism induces a surjection on abelianizations. -/
theorem map_surjective {H : Type*} [Group H] {f : G →* H} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  intro x
  obtain ⟨h, rfl⟩ := surjective_of H x
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨of g, map_of f g⟩

/-- **The abelianization of a product** of two groups is the product of their abelianizations:
the class of `(g, h)` corresponds to the pair of the classes of `g` and `h`. -/
def prodMulEquiv {H : Type*} [Group H] :
    Group.Abelianization (G × H) ≃* Group.Abelianization G × Group.Abelianization H :=
  (QuotientGroup.quotientMulEquivOfEq TauCeti.commutator_prod).trans
    (QuotientGroup.prodMulEquiv _ _)

@[simp]
theorem prodMulEquiv_of {H : Type*} [Group H] (gh : G × H) :
    prodMulEquiv (of gh) = (of gh.1, of gh.2) :=
  (rfl)

end Group.Abelianization
