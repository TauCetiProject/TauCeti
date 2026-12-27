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

On points, this gives the description of the constant tuples of twisted norm `1` that is used in
Fargues–Scholze, Lemma VIII.5.16.

## Main definitions

* `TauCeti.CrossedCocycle.cyclicEquiv`: the crossed cocycles of a cyclic group are the elements of
  twisted norm `1`.

## Main results

* `TauCeti.CrossedCocycle.apply_pow_eq_twistedNorm`: the values on the powers of an element.
* `TauCeti.CrossedCocycle.mem_orbit_iff_of_forall_mem_zpowers`: the gauge equivalence of two crossed
  cocycles is the twisted conjugacy of their values at the generator.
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

include hg in
/-- If each element of `Γ` is a power of `g`, then two crossed cocycles with the same value at `g`
are equal. -/
theorem ext_of_forall_mem_zpowers {c c' : CrossedCocycle α} (h : c g = c' g) : c = c' := by
  refine ext_of_closure_eq_top (S := {g}) ?_ (by rintro _ rfl; exact h)
  rw [← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
  exact hg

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
    refine ext_of_forall_mem_zpowers hg ?_
    rw [ofSemidirectHom_apply, monoidHomOfForallMemZpowers_apply_gen]
    simp
  right_inv h := Subtype.ext <| (ofSemidirectHom_apply _ _ g).trans <|
    (congrArg SemidirectProduct.left (monoidHomOfForallMemZpowers_apply_gen hg _)).trans (by simp)

@[simp]
theorem coe_cyclicEquiv_apply (c : CrossedCocycle α) : (cyclicEquiv (α := α) hg c : H) = c g :=
  (rfl)

/-- The values of the crossed cocycle attached to an element of twisted norm `1`. -/
@[simp]
theorem cyclicEquiv_symm_apply_pow
    (h : {h : H // (α g : H →* H).twistedNorm (orderOf g) h = 1}) (k : ℕ) :
    (cyclicEquiv (α := α) hg).symm h (g ^ k) = (α g : H →* H).twistedNorm k h := by
  rw [apply_pow_eq_twistedNorm, ← coe_cyclicEquiv_apply hg, Equiv.apply_symm_apply]

/-- The value at the generator of the crossed cocycle attached to an element of twisted norm `1`. -/
@[simp]
theorem cyclicEquiv_symm_apply_gen
    (h : {h : H // (α g : H →* H).twistedNorm (orderOf g) h = 1}) :
    (cyclicEquiv (α := α) hg).symm h g = h := by
  rw [← coe_cyclicEquiv_apply hg, Equiv.apply_symm_apply]

include hg in
/-- If each element of `Γ` is a power of `g`, then two crossed cocycles `c` and `c'` are gauge
equivalent if and only if their values at `g` are twisted conjugate: `c' g = y * c g * (g y)⁻¹` for
some `y : H`. -/
theorem mem_orbit_iff_of_forall_mem_zpowers (c c' : CrossedCocycle α) :
    c' ∈ MulAction.orbit H c ↔ ∃ y : H, c' g = y * c g * (α g y)⁻¹ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  exact ext_of_forall_mem_zpowers hg (by simp [hy])

include hg in
/-- If each element of `Γ` is a power of `g`, then a crossed cocycle `c` is gauge equivalent to the
unit crossed cocycle if and only if `c g = y * (g y)⁻¹` for some `y : H`. -/
theorem mem_orbit_one_iff_of_forall_mem_zpowers (c : CrossedCocycle α) :
    c ∈ MulAction.orbit H (1 : CrossedCocycle α) ↔ ∃ y : H, c g = y * (α g y)⁻¹ := by
  simpa using mem_orbit_iff_of_forall_mem_zpowers hg 1 c

end TauCeti.CrossedCocycle
