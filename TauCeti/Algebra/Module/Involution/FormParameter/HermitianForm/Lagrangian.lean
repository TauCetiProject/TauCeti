/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition
public import TauCeti.Algebra.Module.Involution.Lagrangian

/-!
# Lagrangians of hermitian forms with values in a form parameter

Let `Λ` be a form parameter for a module with involution `J` on `M` over a ring `R`, and `h` a
`Λ`-hermitian form on `P`, with underlying pairing `φ`. A **Lagrangian** of `h` is a direct summand
`N` of `P` which is its own orthogonal for `φ` and on which the refinement `h` vanishes.

The second condition is not a consequence of the first. On a Lagrangian `N` of `φ` the refinement is
additive, with values in the kernel of the restriction `Λ → M`. So the condition is automatic for
symmetric and for even forms, whose refinement is determined by the pairing
(`TauCeti.ModuleWithInvolution.FormParameter.HermitianForm.isLagrangian_iff_of_injective`). It is
not for quadratic forms: over `𝔽₂` the plane `x² + xy + y²` has no Lagrangian, although each of its
lines is one of the polar form.

## Main definitions

* `TauCeti.ModuleWithInvolution.FormParameter.HermitianForm.IsLagrangian`: Lagrangians of a
  hermitian form.

## Main results

* `TauCeti.ModuleWithInvolution.FormParameter.HermitianForm.isLagrangian_range_prod_id_id`: the
  diagonal is a Lagrangian of `h ⊕ (-h)`, if the pairing of `h` is injective.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.4.
-/

public section

namespace TauCeti.ModuleWithInvolution.FormParameter.HermitianForm

variable {R M Q Q' P P' : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']

section AddCommMonoid

variable [AddCommMonoid Q] [AddCommMonoid Q'] {Λ : J.FormParameter Q} {Λ' : J.FormParameter Q'}

/-- A **Lagrangian** of a hermitian form: a Lagrangian of its underlying pairing on which the
refinement vanishes. -/
structure IsLagrangian (h : Λ.HermitianForm P) (N : Submodule R P) : Prop where
  /-- It is a Lagrangian of the underlying pairing. -/
  pairing : ModuleWithInvolution.IsLagrangian h.pairing N
  /-- The refinement vanishes on it. -/
  apply_eq_zero : ∀ x ∈ N, h x = 0

variable {h : Λ.HermitianForm P} {h' : Λ.HermitianForm P'} {N : Submodule R P}

/-- If the restriction of the form parameter is injective, as for symmetric and even forms, then the
Lagrangians of a hermitian form are exactly those of its pairing: the refinement vanishes on them
automatically. -/
theorem isLagrangian_iff_of_injective (hΛ : Function.Injective Λ.restriction) :
    h.IsLagrangian N ↔ ModuleWithInvolution.IsLagrangian h.pairing N :=
  ⟨IsLagrangian.pairing, fun hN ↦ ⟨hN, fun x hx ↦ hΛ <| by
    rw [restriction_apply, hN.apply_eq_zero hx hx, map_zero]⟩⟩

/-- The zero module is a Lagrangian of every form on it. -/
theorem isLagrangian_of_subsingleton [Subsingleton P] (h : Λ.HermitianForm P)
    (N : Submodule R P) : h.IsLagrangian N :=
  ⟨ModuleWithInvolution.isLagrangian_of_subsingleton _ _, fun x _ ↦ by
    rw [Subsingleton.elim x 0, apply_zero]⟩

/-- An isometry carries Lagrangians to Lagrangians. -/
theorem IsLagrangian.map_linearEquiv {g : P ≃ₗ[R] P'}
    (hN : (comap g.toLinearMap h').IsLagrangian N) : h'.IsLagrangian (N.map g.toLinearMap) where
  pairing := hN.pairing.map g fun _ _ ↦ by simp
  apply_eq_zero := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hN.apply_eq_zero x hx

/-- The product of Lagrangians is a Lagrangian of the orthogonal sum. -/
theorem IsLagrangian.prod {N' : Submodule R P'} (hN : h.IsLagrangian N)
    (hN' : h'.IsLagrangian N') : (h.prod h').IsLagrangian (N.prod N') where
  pairing := hN.pairing.prod hN'.pairing (pairing_prod_apply h h')
  apply_eq_zero x hx := by
    rw [prod_apply, hN.apply_eq_zero _ hx.1, hN'.apply_eq_zero _ hx.2, add_zero]

/-- A Lagrangian stays one under a change of form parameter. -/
theorem IsLagrangian.map (hN : h.IsLagrangian N) (f : Λ.Hom Λ') :
    (HermitianForm.map f h).IsLagrangian N where
  pairing := by simpa using hN.pairing
  apply_eq_zero x hx := by rw [map_apply, hN.apply_eq_zero x hx, _root_.map_zero]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup Q] {Λ : J.FormParameter Q} {h : Λ.HermitianForm P} {N : Submodule R P}

/-- A Lagrangian of a hermitian form is one of its negative. -/
@[simp]
theorem isLagrangian_neg_iff : (-h).IsLagrangian N ↔ h.IsLagrangian N := by
  constructor <;> exact fun hN ↦ ⟨by simpa using hN.pairing, by simpa using hN.apply_eq_zero⟩

/-- **The diagonal** is a Lagrangian of `h ⊕ (-h)`, for a form `h` with injective
pairing. -/
theorem isLagrangian_range_prod_id_id (hh : Function.Injective h.pairing) :
    (h.prod (-h)).IsLagrangian
      (LinearMap.range (LinearMap.id.prod LinearMap.id : P →ₗ[R] P × P)) where
  pairing := ModuleWithInvolution.isLagrangian_range_prod_id_id hh fun x y ↦ by
    simp [sub_eq_add_neg]
  apply_eq_zero := by
    rintro _ ⟨x, rfl⟩
    simp

end AddCommGroup

end TauCeti.ModuleWithInvolution.FormParameter.HermitianForm
