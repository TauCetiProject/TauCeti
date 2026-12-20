/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Crossed cocycles of a finite cyclic group

Let `Γ` be a finite cyclic group of order `n` with generator `g`, and let `Γ` act on a group `H`. A
crossed cocycle `c` of `Γ` with values in `H` is determined by its value `h = c g`, because
`c (g ^ k) = h * g h * ⋯ * g ^ (k - 1) h`. This product is the twisted norm of length `k`. For
`k = n` the value is `1`. This file proves that each element `h` of twisted norm `1` of length `n`
comes from a unique crossed cocycle.

For a cyclic group of prime order that acts on an algebraic group, this identifies the space of
constant tuples in the cyclic resolution of the fixed locus with the space of crossed cocycles.

## Main definitions

* `TauCeti.CrossedCocycle.cyclicEquiv`: the crossed cocycles of a finite cyclic group are the
  elements of twisted norm `1`.

## Main results

* `TauCeti.CrossedCocycle.apply_pow_eq_twistedNorm`: the values on the powers of an element.
* `TauCeti.CrossedCocycle.coe_cyclicEquiv_smul`: the gauge action is the twisted conjugation.
* `TauCeti.CrossedCocycle.mem_orbit_one_iff`: the crossed cocycles that are gauge equivalent to the
  unit crossed cocycle.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.5.16](https://arxiv.org/abs/2102.13459)
* J.-P. Serre, *Galois Cohomology*, I.5.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H}

/-- The value of a crossed cocycle on a power of `g` is a twisted norm of its value at `g`. -/
theorem apply_pow_eq_twistedNorm (c : CrossedCocycle α) (g : Γ) (k : ℕ) :
    c (g ^ k) = (α g : H →* H).twistedNorm k (c g) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', apply_mul, ih, MonoidHom.twistedNorm_succ]; rfl

private theorem iterate_apply (g : Γ) (k : ℕ) (h : H) :
    (⇑(α g : H →* H))^[k] h = α (g ^ k) h := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul]; rfl

private theorem twistedNorm_orderOf_mul {g : Γ} {h : H}
    (hh : (α g : H →* H).twistedNorm (orderOf g) h = 1) (q : ℕ) :
    (α g : H →* H).twistedNorm (orderOf g * q) h = 1 := by
  rw [MonoidHom.twistedNorm_mul_eq_pow _ (by
    rw [iterate_apply, pow_orderOf_eq_one]; simp), hh, one_pow]

private theorem twistedNorm_mod {g : Γ} {h : H}
    (hh : (α g : H →* H).twistedNorm (orderOf g) h = 1) (k : ℕ) :
    (α g : H →* H).twistedNorm (k % orderOf g) h = (α g : H →* H).twistedNorm k h := by
  conv_rhs => rw [← Nat.div_add_mod k (orderOf g), MonoidHom.twistedNorm_add,
    twistedNorm_orderOf_mul hh, iterate_apply, pow_mul, pow_orderOf_eq_one]
  simp

private theorem twistedNorm_eq_of_pow_eq {g : Γ} {h : H}
    (hh : (α g : H →* H).twistedNorm (orderOf g) h = 1) {k l : ℕ} (hkl : g ^ k = g ^ l) :
    (α g : H →* H).twistedNorm k h = (α g : H →* H).twistedNorm l h := by
  rw [← twistedNorm_mod hh k, ← twistedNorm_mod hh l, pow_eq_pow_iff_modEq.mp hkl]

variable {g : Γ} (hg : ∀ x, x ∈ Submonoid.powers g)

/-- A natural number whose power of `g` is the given element. -/
private noncomputable def exponent (x : Γ) : ℕ :=
  ((Submonoid.mem_powers_iff x g).mp (hg x)).choose

private theorem pow_exponent (x : Γ) : g ^ exponent hg x = x :=
  ((Submonoid.mem_powers_iff x g).mp (hg x)).choose_spec

variable (α) in
/-- The crossed cocycles of a finite cyclic group `Γ` with generator `g` are the elements of twisted
norm `1`. A crossed cocycle corresponds to its value at `g`. The hypothesis says that each element
of `Γ` is a power of `g` with a natural number as exponent. -/
noncomputable def cyclicEquiv :
    CrossedCocycle α ≃ {h : H // (α g : H →* H).twistedNorm (orderOf g) h = 1} where
  toFun c := ⟨c g, by rw [← apply_pow_eq_twistedNorm, pow_orderOf_eq_one, apply_one]⟩
  invFun h :=
    { toFun x := (α g : H →* H).twistedNorm (exponent hg x) h
      map_mul' x y := by
        have hxy : g ^ exponent hg (x * y) = g ^ (exponent hg x + exponent hg y) := by
          rw [pow_add, pow_exponent, pow_exponent, pow_exponent]
        rw [twistedNorm_eq_of_pow_eq h.property hxy, MonoidHom.twistedNorm_add, iterate_apply,
          pow_exponent] }
  left_inv c := by
    ext x
    change (α g : H →* H).twistedNorm (exponent hg x) (c g) = c x
    rw [← apply_pow_eq_twistedNorm, pow_exponent]
  right_inv h := by
    refine Subtype.ext ?_
    change (α g : H →* H).twistedNorm (exponent hg g) h = h
    rw [twistedNorm_eq_of_pow_eq (l := 1) h.property (by rw [pow_exponent, pow_one])]
    simp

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
theorem mem_orbit_one_iff (c : CrossedCocycle α) :
    c ∈ MulAction.orbit H (1 : CrossedCocycle α) ↔ ∃ y : H, c g = y * (α g y)⁻¹ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, (cyclicEquiv α hg).injective ?_⟩⟩
  exact Subtype.ext (by simp [hy])

end TauCeti.CrossedCocycle
