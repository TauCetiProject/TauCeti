/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Homomorphisms to a semidirect product and their composites with a lift

Let `W` act on a group `N`, and let `lift f₁ f₂ h : N ⋊ W →* K` be the homomorphism
`(n, w) ↦ f₁ n * f₂ w` given by compatible homomorphisms `f₁ : N →* K` and `f₂ : W →* K`. Suppose
that `f₁` is injective. The lift itself need not be injective, but an element of `N ⋊ W` is
determined by its image in `K` and its projection to `W`. This file compares homomorphisms from a
monoid `L` to `N ⋊ W` with homomorphisms to `K`.

A homomorphism `L →* N ⋊ W` with given projection `p : L →* W` is determined by its composite with
the lift. The homomorphisms `ρ : L →* K` that arise are those with `ρ g ∈ f₁ N * f₂ (p g)`, and
conjugation by `n : N` corresponds to conjugation by `f₁ n`.

The main case is that of a normal subgroup `N` of `K` on which `W` acts by conjugation through a
homomorphism `s : W →* K`. The example in view is the L-group of a quasi-split even special
orthogonal group: there `N` is the special orthogonal group in the orthogonal group `K`, and the
Galois group acts through a homomorphism to `K`.

## Main definitions

* `Subgroup.conjNormalLift`: for a normal subgroup `N` of `K` and `s : W →* K`, the homomorphism
  `(n, w) ↦ n * s w` from `N ⋊ W` to `K`.

## Main results

* `SemidirectProduct.lift_prod_rightHom_injective`: an element of `N ⋊ W` is determined by its
  images in `K` and in `W`, if `f₁` is injective.
* `SemidirectProduct.exists_lift_comp_eq_iff`: the homomorphisms to `K` that come from a
  homomorphism to `N ⋊ W` with a given projection to `W`.
* `SemidirectProduct.eq_of_lift_comp_eq`: this homomorphism to `N ⋊ W` is unique.
* `SemidirectProduct.eq_conj_inl_comp_iff`: conjugation by `N` before and after composing with the
  lift.
* `SemidirectProduct.monoidHom_ext`: a homomorphism from `N ⋊ W` to a monoid is determined by its
  restrictions to `N` and to `W`.
-/

public section

namespace SemidirectProduct

variable {N K W L : Type*} [Group N] [Group K] [Group W] [Monoid L] {α : W →* MulAut N}
  {f₁ : N →* K} {f₂ : W →* K}
  {h : ∀ w, f₁.comp (α w).toMonoidHom = (MulAut.conj (f₂ w)).toMonoidHom.comp f₁}
  {φ ψ : L →* N ⋊[α] W}

/-- If `f₁` is injective, then an element of `N ⋊ W` is determined by its image under
`lift f₁ f₂ h` and its projection to `W`. -/
theorem lift_prod_rightHom_injective (hf₁ : Function.Injective f₁) :
    Function.Injective ((lift f₁ f₂ h).prod rightHom) := by
  intro x y hxy
  obtain ⟨hl, hr⟩ : f₁ x.left * f₂ x.right = f₁ y.left * f₂ y.right ∧ x.right = y.right := by
    simpa using hxy
  rw [hr, mul_left_inj] at hl
  exact SemidirectProduct.ext (hf₁ hl) hr

/-- If `f₁` is injective, then a homomorphism to `N ⋊ W` is determined by its projection to `W` and
its composite with `lift f₁ f₂ h`. -/
theorem eq_of_lift_comp_eq (hf₁ : Function.Injective f₁) (hp : rightHom.comp φ = rightHom.comp ψ)
    (hl : (lift f₁ f₂ h).comp φ = (lift f₁ f₂ h).comp ψ) : φ = ψ :=
  MonoidHom.ext fun g ↦ lift_prod_rightHom_injective (h := h) hf₁ <| Prod.ext
    (by simpa using DFunLike.congr_fun hl g) (by simpa using DFunLike.congr_fun hp g)

/-- Let `f₁` be injective. A homomorphism `ρ : L →* K` is the composite of `lift f₁ f₂ h` with a
homomorphism `L →* N ⋊ W` with projection `p` to `W` if and only if `ρ` and `f₂ ∘ p` agree modulo
the range of `f₁`. -/
theorem exists_lift_comp_eq_iff (hf₁ : Function.Injective f₁) {p : L →* W} {ρ : L →* K} :
    (∃ φ : L →* N ⋊[α] W, rightHom.comp φ = p ∧ (lift f₁ f₂ h).comp φ = ρ) ↔
      ∀ g, ρ g * (f₂ (p g))⁻¹ ∈ f₁.range := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩ g
    simp
  · intro H
    -- The pair `(ρ, p)` lifts through the injective homomorphism `N ⋊ W →* K × W`.
    have hmem (g : L) : ρ.prod p g ∈ Set.range ((lift f₁ f₂ h).prod rightHom) := by
      obtain ⟨n, hn⟩ := H g
      exact ⟨⟨n, p g⟩, by simp [hn]⟩
    obtain ⟨φ, hφ, -⟩ := ((ρ.prod p).existsUnique_comp_eq_iff_of_injective _
      (lift_prod_rightHom_injective hf₁)).mpr hmem
    exact ⟨φ, by simpa [← MonoidHom.comp_assoc] using congrArg (MonoidHom.snd K W).comp hφ,
      by simpa [← MonoidHom.comp_assoc] using congrArg (MonoidHom.fst K W).comp hφ⟩

/-- Let `f₁` be injective. Two homomorphisms to `N ⋊ W` with the same projection to `W` are
conjugate by an element `n` of `N` if and only if their composites with `lift f₁ f₂ h` are conjugate
by `f₁ n`. -/
theorem eq_conj_inl_comp_iff (hf₁ : Function.Injective f₁)
    (hp : rightHom.comp φ = rightHom.comp ψ) (n : N) :
    φ = (MulAut.conj (inl n)).toMonoidHom.comp ψ ↔
      (lift f₁ f₂ h).comp φ =
        (MulAut.conj (f₁ n)).toMonoidHom.comp ((lift f₁ f₂ h).comp ψ) := by
  have hn : (lift f₁ f₂ h).comp ((MulAut.conj (inl n)).toMonoidHom.comp ψ) =
      (MulAut.conj (f₁ n)).toMonoidHom.comp ((lift f₁ f₂ h).comp ψ) := by
    ext g
    simp [-lift_apply]
  refine ⟨fun hφ ↦ by rw [← hn, ← hφ], fun hφ ↦ eq_of_lift_comp_eq hf₁ ?_ (hφ.trans hn.symm)⟩
  rw [hp]
  ext g
  simp

/-- Two homomorphisms from `N ⋊ W` to a monoid `M` are equal if they agree after composition with
both `inl` and `inr`. This is `SemidirectProduct.hom_ext` for a target that is only a monoid, such
as the endomorphisms `Module.End k V` receiving a representation. -/
theorem monoidHom_ext {M : Type*} [MulOneClass M] {f g : N ⋊[α] W →* M}
    (hl : f.comp inl = g.comp inl) (hr : f.comp inr = g.comp inr) : f = g :=
  MonoidHom.ext fun x ↦ by
    rw [← inl_left_mul_inr_right x, map_mul, map_mul]
    exact congr_arg₂ (· * ·) (DFunLike.congr_fun hl x.left) (DFunLike.congr_fun hr x.right)

end SemidirectProduct

open SemidirectProduct

namespace Subgroup

variable {K W : Type*} [Group K] [Group W] {N : Subgroup K} [N.Normal]

variable (N) in
/-- The homomorphism `(n, w) ↦ n * s w` from the semidirect product `N ⋊ W` to `K`, where `W` acts
on the normal subgroup `N` of `K` by conjugation through `s : W →* K`. -/
def conjNormalLift (s : W →* K) : N ⋊[MulAut.conjNormal.comp s] W →* K :=
  lift N.subtype s fun w ↦ by ext; simp

/-- The homomorphism `conjNormalLift` is the instance of `SemidirectProduct.lift` given by the
inclusion of `N` and `s`. -/
theorem conjNormalLift_def (s : W →* K) :
    N.conjNormalLift s = lift N.subtype s fun w ↦ by ext; simp :=
  (rfl)

/-- The value of `conjNormalLift` at `x` is the product of `x.left` and the image of `x.right`. -/
theorem conjNormalLift_apply (s : W →* K) (x : N ⋊[MulAut.conjNormal.comp s] W) :
    N.conjNormalLift s x = x.left * s x.right :=
  lift_apply ..

/-- On the normal factor `conjNormalLift` is the inclusion. -/
@[simp]
theorem conjNormalLift_inl (s : W →* K) (n : N) : N.conjNormalLift s (inl n) = n :=
  lift_inl ..

/-- On `W` the homomorphism `conjNormalLift` is `s`. -/
@[simp]
theorem conjNormalLift_inr (s : W →* K) (w : W) : N.conjNormalLift s (inr w) = s w :=
  lift_inr ..

/-- The restriction of `conjNormalLift` to the normal factor is the inclusion. -/
@[simp]
theorem conjNormalLift_comp_inl (s : W →* K) : (N.conjNormalLift s).comp inl = N.subtype :=
  lift_comp_inl ..

/-- The restriction of `conjNormalLift` to `W` is `s`. -/
@[simp]
theorem conjNormalLift_comp_inr (s : W →* K) : (N.conjNormalLift s).comp inr = s :=
  lift_comp_inr ..

end Subgroup
