/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Crossed cocycles of a cyclic group

Let `Γ` be a finite cyclic group of order `n` with generator `g`, and let `Γ` act on a group `H`. A
crossed cocycle `c` of `Γ` with values in `H` is determined by its value `h = c g`, because
`c (g ^ k) = h * g h * ⋯ * g ^ (k - 1) h`. This product is the twisted norm of length `k`. For
`k = n` the value is `1`. This file proves that each element `h` of twisted norm `1` of length `n`
comes from a unique crossed cocycle: the element `(h, g)` of `H ⋊ Γ` has an order that divides `n`,
so it defines a splitting of `H ⋊ Γ`. The proof also covers an infinite cyclic group. There
`orderOf g` is `0`, and the condition on the twisted norm is empty.

For a cyclic group of prime order that acts on an algebraic group, this identifies the space of
constant tuples in the cyclic resolution of the fixed locus with the space of crossed cocycles.

## Main definitions

* `TauCeti.CrossedCocycle.cyclicEquiv`: the crossed cocycles of a cyclic group are the elements of
  twisted norm `1`.

## Main results

* `TauCeti.CrossedCocycle.apply_pow_eq_twistedNorm`: the values on the powers of an element.
* `TauCeti.CrossedCocycle.coe_cyclicEquiv_smul`: the gauge action is the twisted conjugation.
* `TauCeti.CrossedCocycle.mem_orbit_one_iff_of_forall_mem_zpowers`: the crossed cocycles that are
  gauge equivalent to the unit crossed cocycle.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.5.16](https://arxiv.org/abs/2102.13459)
* J.-P. Serre, *Galois Cohomology*, I.5.
-/

public section

namespace TauCeti.CrossedCocycle

section Monoid

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}

/-- The value of a crossed cocycle on a power of `g` is a twisted norm of its value at `g`. -/
theorem apply_pow_eq_twistedNorm (c : CrossedCocycle α) (g : Γ) (k : ℕ) :
    c (g ^ k) = (α g : H →* H).twistedNorm k (c g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', apply_mul, ih, MonoidHom.twistedNorm_succ, MonoidHom.coe_ofClass]

end Monoid

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H} {g : Γ}
  (hg : ∀ x, x ∈ Subgroup.zpowers g)

variable (α) in
/-- The crossed cocycles of a cyclic group `Γ` with generator `g` are the elements of twisted norm
`1`. A crossed cocycle corresponds to its value at `g`. -/
noncomputable def cyclicEquiv :
    CrossedCocycle α ≃ {h : H // (α g : H →* H).twistedNorm (orderOf g) h = 1} where
  toFun c := ⟨c g, by rw [← apply_pow_eq_twistedNorm, pow_orderOf_eq_one, apply_one]⟩
  invFun h := ofSemidirectHom (β := α) (η := MonoidHom.id Γ)
    (monoidHomOfForallMemZpowers hg (g' := SemidirectProduct.inl h.val * SemidirectProduct.inr g)
      (orderOf_dvd_of_pow_eq_one (by
        simp [inl_mul_inr_pow, h.property])))
    ((MonoidHom.eq_iff_eq_on_generator hg _ _).2 (by
      simp [monoidHomOfForallMemZpowers_apply_gen]))
  left_inv c := by
    refine ext_of_closure_eq_top (S := {g}) ?_ ?_
    · rw [← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
      exact hg
    · rintro _ rfl
      rw [ofSemidirectHom_apply, monoidHomOfForallMemZpowers_apply_gen]
      simp
  right_inv h := Subtype.ext <| (ofSemidirectHom_apply _ _ g).trans <|
    (congrArg SemidirectProduct.left (monoidHomOfForallMemZpowers_apply_gen hg _)).trans (by simp)

@[simp]
theorem coe_cyclicEquiv (c : CrossedCocycle α) : (cyclicEquiv α hg c : H) = c g :=
  (rfl)

/-- The values of the crossed cocycle attached to an element of twisted norm `1`. -/
@[simp]
theorem cyclicEquiv_symm_apply_pow
    (h : {h : H // (α g : H →* H).twistedNorm (orderOf g) h = 1}) (k : ℕ) :
    (cyclicEquiv α hg).symm h (g ^ k) = (α g : H →* H).twistedNorm k h := by
  rw [apply_pow_eq_twistedNorm, ← coe_cyclicEquiv hg, Equiv.apply_symm_apply]

/-- The gauge action on crossed cocycles is the twisted conjugation on the elements of twisted norm
`1`. -/
theorem coe_cyclicEquiv_smul (y : H) (c : CrossedCocycle α) :
    (cyclicEquiv α hg (y • c) : H) = y * cyclicEquiv α hg c * (α g y)⁻¹ := by
  simp

include hg in
/-- An element of twisted norm `1` is a twisted coboundary if and only if its crossed cocycle is
gauge equivalent to the unit crossed cocycle. -/
theorem mem_orbit_one_iff_of_forall_mem_zpowers (c : CrossedCocycle α) :
    c ∈ MulAction.orbit H (1 : CrossedCocycle α) ↔ ∃ y : H, c g = y * (α g y)⁻¹ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, (cyclicEquiv α hg).injective ?_⟩⟩
  exact Subtype.ext (by simp [hy])

end TauCeti.CrossedCocycle
