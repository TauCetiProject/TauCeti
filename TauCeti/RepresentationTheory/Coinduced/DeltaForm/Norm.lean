/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm.Norm
public import TauCeti.RepresentationTheory.Coinduced.DeltaForm

/-!
# Seminorm bounds for coinduced delta forms

Let `φ : H →* G` be injective, `ρ` a representation of `H` on `V`, `χ` a character of a subgroup
`K` of `G` and `p y` a seminorm on `V` for each `y : G`. If every term `χ(k) • ρ(h) v` of the
delta form `δ_{x,v} = Representation.coindDeltaForm ρ φ χ x v` is bounded at `φ(h) x k` by
`p x v`, then:

* `p y (δ_{x,v}(y)) ≤ #(φ(H) ∩ x K x⁻¹) * p x v`, where an infinite stabiliser has order `0`
  and then `δ_{x,v} = 0`;
* `p y (δ_{x,v}(y)) ≤ p x v` when `p y` is nonarchimedean.

These are `TauCeti.seminorm_deltaForm_le_natCard_mul` and
`TauCeti.seminorm_deltaForm_le_of_isNonarchimedean` for the delta form of `φ(H)`, through
`Representation.coindDeltaForm_eq_deltaForm`.

## Main results

* `Representation.seminorm_coindDeltaForm_le_natCard_mul`: the bound by the order of the
  stabiliser.
* `Representation.seminorm_coindDeltaForm_le_of_isNonarchimedean`: the nonarchimedean bound.
-/

public section

open TauCeti

namespace Representation

variable {H G R V F : Type*} [Group H] [Group G] {K : Subgroup G} [CommRing R] [AddCommGroup V]
  [Module R V] (ρ : Representation R H V) {φ : H →* G} (χ : K →* R) [FunLike F V ℝ]
  [AddGroupSeminormClass F V ℝ]

/-- **The size of a coinduced delta form.** For injective `φ` and seminorms `p y` with
`p (φ(h) x k) (χ(k) • ρ(h) v) ≤ p x v`, the value of `δ_{x,v}` at `y` has `p y`-seminorm at most
the order `Nat.card` of the stabiliser `φ(H) ∩ x K x⁻¹` times `p x v`. For an infinite stabiliser
both sides are `0`. -/
theorem seminorm_coindDeltaForm_le_natCard_mul (hφ : Function.Injective φ) (p : G → F) (x : G)
    (v : V) (h : ∀ (h : H) (k : K), p (φ h * x * k) (χ k • ρ h v) ≤ p x v) (y : G) :
    p y (coindDeltaForm ρ φ χ x v y) ≤ Nat.card (mackeySubgroup x K φ.range) * p x v := by
  cases finite_or_infinite (mackeySubgroup x K φ.range)
  case inr =>
    rw [coindDeltaForm_eq_zero_of_infinite (ρ := ρ) (χ := χ) hφ v, Pi.zero_apply, map_zero,
      Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_mul]
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  refine seminorm_deltaForm_le_natCard_mul χ p x v (fun γ k ↦ ?_) y
  obtain ⟨h', rfl⟩ := φ.rangeRestrict_surjective γ
  rw [rangeDistribMulAction_smul ρ hφ, MonoidHom.coe_rangeRestrict]
  exact h h' k

/-- **The ultrametric size of a coinduced delta form.** For injective `φ`, seminorms `p y` with
`p (φ(h) x k) (χ(k) • ρ(h) v) ≤ p x v` and `p y` nonarchimedean, the value of `δ_{x,v}` at `y`
has `p y`-seminorm at most `p x v`. -/
theorem seminorm_coindDeltaForm_le_of_isNonarchimedean (hφ : Function.Injective φ) (p : G → F)
    (x : G) (v : V) (h : ∀ (h : H) (k : K), p (φ h * x * k) (χ k • ρ h v) ≤ p x v) (y : G)
    (hp : IsNonarchimedean (p y)) : p y (coindDeltaForm ρ φ χ x v y) ≤ p x v := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  refine seminorm_deltaForm_le_of_isNonarchimedean χ p x v (fun γ k ↦ ?_) y hp
  obtain ⟨h', rfl⟩ := φ.rangeRestrict_surjective γ
  rw [rangeDistribMulAction_smul ρ hφ, MonoidHom.coe_rangeRestrict]
  exact h h' k

end Representation
