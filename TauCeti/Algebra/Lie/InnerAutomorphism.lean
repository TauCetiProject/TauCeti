/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Derivation.TaylorExp
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# The inner automorphisms `exp (ad x)`

If `x` is an element of a Lie algebra `L` whose adjoint action `ad x` is locally nilpotent, so that
every element of `L` is killed by some power of `ad x`, then over a base in which the factorials
are invertible the series `exp (ad x) y = ∑ (i !)⁻¹ • (ad x)ⁱ y`, a finite sum at every `y`, is an
automorphism of `L`. Those with `ad x` nilpotent, not merely locally nilpotent, generate the group
`Int L` of inner automorphisms (`TauCeti.intLieAlgebra`), and they are the Lie-algebra shadow of
the root subgroups of a Chevalley group: for a root vector `e` of a split semisimple Lie algebra,
`exp (ad e)` is the adjoint action of `x_α(1)`.

For an element `x` of an associative `ℚ`-algebra, this shadow is identified with the actual
conjugation action of the nilpotent exponential:

```text
exp (ad x) y = exp(x) y exp(-x).
```

As an application, if `[x, y] = z` and `z` commutes with both `x` and `y`, then

```text
exp(x) exp(y) = exp(y) exp(z) exp(x).
```

This is the central-commutator case of the Chevalley commutator formula. It is the relation for an
`A₂` pair of root vectors and is also a building block for the longer rank-two formulas.

Mathlib exponentiates a nilpotent *derivation* (`LieDerivation.exp`) and knows that a root vector
is `ad`-nilpotent (`LieAlgebra.isNilpotent_ad_of_mem_rootSpace`); a nilpotent `ad x` is in
particular locally nilpotent (`IsNilpotent.exists_pow_apply_eq_zero`). This file specialises the
exponential of a locally nilpotent derivation, `LieDerivation.taylorExp`, to the inner
derivations `LieAlgebra.ad K L x`. Local nilpotence is what is available for the Chevalley
generators of a Lie algebra presented by Serre's relations, which is not known in advance to be
finite-dimensional. The file records the truncations of the exponential series that a hand
computation needs: `TauCeti.expAd_apply_of_lie_eq_zero`,
`TauCeti.expAd_apply_of_lie_lie_eq_zero` and `TauCeti.expAd_apply_of_lie_lie_lie_eq_zero` evaluate
`exp (ad x)` on a vector killed by one, two or three brackets with `x`, which is every case that
occurs inside an `sl₂` triple.

## The `ℚ`-structure hypothesis

The exponential needs to divide by factorials, so `L` must be a `ℚ`-module. Following
`LieDerivation.exp`, this is carried by an unbundled `[LieAlgebra ℚ L]` hypothesis alongside the
base ring `K`. No compatibility between the two actions is assumed, and none is needed: an additive
group carries at most one `ℚ`-module structure, so the hypothesis names a structure rather than
choosing one (`Subsingleton (LieAlgebra ℚ L)`, in `Mathlib/Algebra/Lie/Basic.lean`). Where a
computation does mix the two scalar actions it goes through the `ℕ`-action that both refine, using
`Nat.cast_smul_eq_nsmul`. Whenever `K` is itself a `ℚ`-algebra — in particular whenever it is a
field of characteristic zero — such a structure exists: `TauCeti.ratLieAlgebra` builds it by
restricting scalars along `algebraMap ℚ K`.

## Main definitions

* `TauCeti.ratLieAlgebra`: the `ℚ`-Lie-algebra structure on a Lie algebra over a `ℚ`-algebra.
* `TauCeti.expAd`: the inner automorphism `exp (ad x)` of an element `x` with locally nilpotent
  adjoint action.

## Main results

* `TauCeti.iterate_lieDerivation_ad_apply`: the iterates of the inner derivation
  `LieDerivation.ad K L x` are the powers of `ad K L x`.
* `TauCeti.expAd_eq_taylorExp`: `exp (ad x)` is the Taylor exponential
  `LieDerivation.taylorExp` of the inner derivation `ad x`.
* `TauCeti.expAd_apply_eq_sum`: `exp (ad x)` is the truncated exponential series, truncated at any
  length that already annihilates the vector it is applied to.
* `TauCeti.expAd_apply_of_lie_eq_zero`, `TauCeti.expAd_apply_of_lie_lie_eq_zero`,
  `TauCeti.expAd_apply_of_lie_lie_lie_eq_zero`: the resulting one-, two- and three-term formulas.
* `TauCeti.expAd_apply_mem`: `exp (ad x)` preserves every Lie subalgebra that contains `x`.
* `TauCeti.expAd_apply_self`: `exp (ad x)` fixes `x`.
* `TauCeti.expAd_symm`: the inverse of `exp (ad x)` is `exp (ad (-x))`.
* `LieHom.map_expAd`: a Lie homomorphism `f` carries `exp (ad x)` to `exp (ad (f x))`.
* `LieHom.map_aevalOfPowEqZero_ad`: for nilpotent `ad x` and `ad (f x)`, a Lie homomorphism `f`
  carries `φ (ad x)` to `φ (ad (f x))` for every power series `φ`.
* `TauCeti.expAd_apply_eq_exp_mul_exp_neg`: on an associative algebra, `exp (ad x)` is
  conjugation by `exp x`.
* `TauCeti.exp_mul_exp_mul_exp_neg_eq_exp_expAd`: conjugation carries `exp y` to the
  exponential of `expAd x y`.
* `TauCeti.exp_mul_exp_eq_exp_mul_exp_mul_of_lie_eq_of_commute`: the exponential relation for a
  central commutator.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §2.3,
  where `Int L` is introduced.
* [R. W. Carter, *Simple Groups of Lie Type*][carter1972], §4.1.
-/

public section

namespace TauCeti

open Finset LieAlgebra

/-- The `ℚ`-Lie-algebra structure on a Lie algebra `L` over a `ℚ`-algebra `K`, obtained by
restricting scalars along `algebraMap ℚ K`. A field of characteristic zero is such a `K`.

This is deliberately a `def` and not an `instance`: `K` cannot be recovered from the goal
`LieAlgebra ℚ L`, so instance search could never use it. It is what a consumer supplies with
`letI := TauCeti.ratLieAlgebra K L` in order to apply `TauCeti.expAd` and everything built on it,
and because `LieAlgebra ℚ L` is a subsingleton the choice is harmless. -/
@[instance_reducible]
noncomputable def ratLieAlgebra (K L : Type*) [CommRing K] [Algebra ℚ K] [LieRing L]
    [LieAlgebra K L] : LieAlgebra ℚ L :=
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  -- by construction `q • y` *is* `algebraMap ℚ K q • y`, so `lie_smul` over `K` is the axiom asked
  { lie_smul := fun q x y ↦ lie_smul (algebraMap ℚ K q) x y }

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The iterates of the inner derivation `LieDerivation.ad K L x` are the powers of the
endomorphism `ad K L x`. -/
theorem iterate_lieDerivation_ad_apply (x : L) (n : ℕ) (y : L) :
    (LieDerivation.ad K L x)^[n] y = ((ad K L x) ^ n) y := by
  have hc : ⇑(LieDerivation.ad K L x) = ⇑(ad K L x) := funext fun z ↦ by simp
  rw [hc, pow_apply_eq_iterate]

/-- If `ad x` is locally nilpotent, then so is the inner derivation `LieDerivation.ad K L x`, in the
form which `LieDerivation.taylorExp` asks for. -/
theorem exists_iterate_lieDerivation_ad_apply_eq_zero {x : L}
    (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) (y : L) :
    ∃ n, (LieDerivation.ad K L x)^[n] y = 0 := by
  simpa only [iterate_lieDerivation_ad_apply] using hx y

/-- **Power series in `ad x` are natural in Lie homomorphisms**: a Lie homomorphism `f` carries
`φ (ad x) y` to `φ (ad (f x)) (f y)` for every power series `φ`. The nilpotence of `ad (f x)` is a
hypothesis, since `f` need not be surjective, and the two exponents may differ. -/
theorem _root_.LieHom.map_aevalOfPowEqZero_ad {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (f : L →ₗ⁅K⁆ L') {x : L} {m n : ℕ} (hx : ad K L x ^ m = 0) (hfx : ad K L' (f x) ^ n = 0)
    (φ : PowerSeries K) (y : L) :
    f (PowerSeries.aevalOfPowEqZero (ad K L x) hx φ y) =
      PowerSeries.aevalOfPowEqZero (ad K L' (f x)) hfx φ (f y) :=
  (LinearMap.congr_fun (PowerSeries.aevalOfPowEqZero_comp_of_comp_eq (l := f.toLinearMap)
    (LinearMap.ext fun z ↦ by simp) hx hfx φ) y).symm

variable [LieAlgebra ℚ L]

/-- The inner automorphism `exp (ad x)` attached to an element `x` with locally nilpotent adjoint
action. It is `LieDerivation.taylorExp` applied to the inner derivation `ad x`. -/
noncomputable def expAd (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) : L ≃ₗ⁅K⁆ L :=
  (LieDerivation.ad K L x).taylorExp (exists_iterate_lieDerivation_ad_apply_eq_zero hx)

/-- `exp (ad x)` is the Taylor exponential of the inner derivation `ad x`. -/
theorem expAd_eq_taylorExp (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) :
    expAd x hx =
      (LieDerivation.ad K L x).taylorExp (exists_iterate_lieDerivation_ad_apply_eq_zero hx) :=
  (rfl)

/-- The exponential series for `exp (ad x)`, truncated at any length `k` for which `(ad x) ^ k`
already annihilates the vector `y`. -/
lemma expAd_apply_eq_sum {x : L} (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) {k : ℕ} {y : L}
    (hy : ((ad K L x) ^ k) y = 0) :
    expAd x hx y = ∑ i ∈ range k, ((i.factorial : ℚ)⁻¹) • ((ad K L x) ^ i) y := by
  rw [expAd, LieDerivation.taylorExp_apply_eq_sum _ _ (n := k)
    (by rwa [iterate_lieDerivation_ad_apply])]
  simp only [iterate_lieDerivation_ad_apply]

/-- For an element with nilpotent adjoint action, `TauCeti.expAd` is the exponential of
`LieAlgebra.ad x`. -/
lemma expAd_apply (x : L) (hn : IsNilpotent (ad K L x)) (y : L) :
    expAd x hn.exists_pow_apply_eq_zero y = IsNilpotent.exp (ad K L x) y := by
  obtain ⟨k, hk⟩ := hn.exists_pow_apply_eq_zero y
  rw [expAd_apply_eq_sum _ hk]
  exact (IsNilpotent.exp_smul_eq_sum (M := L) hk hn).symm

/-- If `x` lies in a Lie subalgebra `S`, then `exp (ad x)` maps `S` into itself. -/
lemma expAd_apply_mem [Algebra ℚ K] {S : LieSubalgebra K L} {x y : L}
    (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0) (hxS : x ∈ S) (hy : y ∈ S) : expAd x hx y ∈ S := by
  obtain ⟨n, hn⟩ := hx y
  have hpow (i : ℕ) : ((ad K L x) ^ i) y ∈ S :=
    Module.End.pow_apply_mem_of_forall_mem (p := S.toSubmodule) i
      (fun _ hz ↦ S.lie_mem hxS hz) y hy
  rw [expAd_apply_eq_sum hx hn]
  exact sum_mem fun i _ ↦ S.toSubmodule.smul_of_tower_mem _ (hpow i)

/-- An element centralised by `x` is fixed by `exp (ad x)`. -/
lemma expAd_apply_of_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, y⁆ = 0) :
    expAd x hx y = y := by
  rw [expAd_apply_eq_sum (k := 1) hx (by simpa using hy)]
  simp

/-- `exp (ad x)` fixes `x`. -/
@[simp]
lemma expAd_apply_self (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) : expAd x hx x = x :=
  expAd_apply_of_lie_eq_zero hx (lie_self x)

/-- **The inverse of `exp (ad x)` is `exp (ad (-x))`.** -/
@[simp]
theorem expAd_symm (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) :
    (expAd x hx).symm =
      expAd (-x) fun y ↦ (hx y).imp fun _ ↦ ad_neg_pow_apply_eq_zero_iff.mpr := by
  ext y
  simp only [expAd, LieDerivation.taylorExp_symm, map_neg]

/-- **`exp (ad x)` is natural in Lie homomorphisms**: a Lie homomorphism `f` carries
`exp (ad x) y` to `exp (ad (f x)) (f y)`. The local nilpotence of `ad (f x)` is a hypothesis, since
`f` need not be surjective; for a surjective `f` and a nilpotent `ad x` it follows from
`LieHom.isNilpotent_ad_of_surjective`. -/
theorem _root_.LieHom.map_expAd {L' : Type*} [LieRing L'] [LieAlgebra K L'] [LieAlgebra ℚ L']
    (f : L →ₗ⁅K⁆ L') {x : L} (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0)
    (hfx : ∀ y, ∃ k, ((ad K L' (f x)) ^ k) y = 0) (y : L) :
    f (expAd x hx y) = expAd (f x) hfx (f y) := by
  simp only [expAd, LieDerivation.taylorExp_apply_eq_locallyNilpotentExp]
  exact Module.End.map_locallyNilpotentExp _ _ _ f (fun z ↦ by
    simp only [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply, LieHom.map_lie]) y

/-- The two-term truncation of `exp (ad x)`, valid on a vector killed by two brackets with `x`. -/
lemma expAd_apply_of_lie_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, ⁅x, y⁆⁆ = 0) :
    expAd x hx y = y + ⁅x, y⁆ := by
  rw [expAd_apply_eq_sum (k := 2) hx (by simpa [pow_succ] using hy)]
  simp [Finset.sum_range_succ]

/-- The three-term truncation of `exp (ad x)`, valid on a vector killed by three brackets with
`x`. -/
lemma expAd_apply_of_lie_lie_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    expAd x hx y = y + ⁅x, y⁆ + (2⁻¹ : ℚ) • ⁅x, ⁅x, y⁆⁆ := by
  rw [expAd_apply_eq_sum (k := 3) hx (by simpa [pow_succ] using hy)]
  simp [Finset.sum_range_succ, pow_succ]

/-- The four-term truncation of `exp (ad x)`, valid on a vector killed by four brackets with
`x`. -/
lemma expAd_apply_of_lie_lie_lie_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, ⁅x, ⁅x, ⁅x, y⁆⁆⁆⁆ = 0) :
    expAd x hx y = y + ⁅x, y⁆ + (2⁻¹ : ℚ) • ⁅x, ⁅x, y⁆⁆ +
      (6⁻¹ : ℚ) • ⁅x, ⁅x, ⁅x, y⁆⁆⁆ := by
  rw [expAd_apply_eq_sum (k := 4) hx (by simpa [pow_succ] using hy)]
  norm_num [Finset.sum_range_succ, pow_succ, Nat.factorial]

/-! ## Conjugation by nilpotent exponentials -/

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

section Conjugation

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra K A]

/-- In an associative `ℚ`-algebra, the inner automorphism `exp (ad x)` over any base ring `K`
acting on the algebra is conjugation by the nilpotent exponential `exp x`.

The inverse of `exp x` is written explicitly as `exp (-x)`. This form is the bridge between the
Lie-algebra automorphisms above and root subgroup elements in a Chevalley group. -/
@[simp]
theorem expAd_apply_eq_exp_mul_exp_neg {x y : A} (hx : IsNilpotent x) :
    expAd (K := K) x (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx).exists_pow_apply_eq_zero y =
      IsNilpotent.exp x * y * IsNilpotent.exp (-x) := by
  rw [expAd_apply _ (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx),
    LieAlgebra.ad_eq_lmul_left_sub_lmul_right (R := K)]
  have hleft : IsNilpotent (LinearMap.mulLeft K x) := by
    rwa [LinearMap.isNilpotent_mulLeft_iff]
  have hright : IsNilpotent (LinearMap.mulRight K x) := by
    rwa [LinearMap.isNilpotent_mulRight_iff]
  rw [Pi.sub_apply, sub_eq_add_neg, IsNilpotent.exp_add_of_commute
    ((LinearMap.commute_mulLeft_right x x).neg_right) hleft hright.neg]
  have hnegRight : -(LinearMap.mulRight K x) = LinearMap.mulRight K (-x) := by
    ext a
    simp
  rw [mul_apply_eq_comp, hnegRight, hx.neg.exp_mulRight_apply, hx.exp_mulLeft_apply]
  exact (mul_assoc _ _ _).symm

/-- Conjugating `exp y` by the exponential of a nilpotent element `x` gives the exponential
of `exp (ad x) y`. When `y` is not nilpotent, both sides use the zero value of the finite
exponential. -/
theorem exp_mul_exp_mul_exp_neg_eq_exp_expAd {x y : A} (hx : IsNilpotent x) :
    IsNilpotent.exp x * IsNilpotent.exp y * IsNilpotent.exp (-x) =
      IsNilpotent.exp
        (expAd (K := K) x
          (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx).exists_pow_apply_eq_zero y) := by
  let u := ConjAct.toConjAct (nilpotentExpUnit hx)
  have he : u • IsNilpotent.exp y = IsNilpotent.exp (u • y) := by
    by_cases hy : IsNilpotent y
    · exact (IsNilpotent.exp_smul u hy).symm
    · have huy : ¬ IsNilpotent (u • y) := fun h => hy (by
        simpa only [MulSemiringAction.toRingHom_apply, inv_smul_smul] using
          h.map (MulSemiringAction.toRingHom _ A u⁻¹))
      rw [IsNilpotent.exp_eq_zero_of_not_isNilpotent hy, smul_zero,
        IsNilpotent.exp_eq_zero_of_not_isNilpotent huy]
  rw [expAd_apply_eq_exp_mul_exp_neg (K := K) hx]
  simpa only [u, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_nilpotentExpUnit,
    coe_inv_nilpotentExpUnit] using he

end Conjugation

variable {A : Type*} [Ring A] [Module ℚ A]

/-- **The central-commutator exponential relation.** If `[x, y] = z`, the element `z` commutes
with `x` and `y`, then `exp(x) exp(y) = exp(y) exp(z) exp(x)`. If either `x` or `y` is not
nilpotent, both sides are zero by the convention for the finite exponential.

For root vectors whose roots form an `A₂` pair, this is the Chevalley commutator relation. The
additive group of the ring need only be a `ℚ`-module. -/
theorem exp_mul_exp_eq_exp_mul_exp_mul_of_lie_eq_of_commute {x y z : A}
    (hxy : ⁅x, y⁆ = z) (hxz : Commute x z) (hyz : Commute y z) :
    IsNilpotent.exp x * IsNilpotent.exp y =
      IsNilpotent.exp y * IsNilpotent.exp z * IsNilpotent.exp x := by
  by_cases hx : IsNilpotent x
  case neg => simp only [IsNilpotent.exp_eq_zero_of_not_isNilpotent hx, zero_mul, mul_zero]
  by_cases hy : IsNilpotent y
  case neg => simp only [IsNilpotent.exp_eq_zero_of_not_isNilpotent hy, zero_mul, mul_zero]
  let : Algebra ℚ A := .ofModule smul_mul_assoc mul_smul_comm
  let : HasUniqueDiv A := .of_module_rat A
  have hz := Associative.isNilpotent_of_commutator_eq (lie_eq_iff_mul_eq_mul_add.mp hxy) hyz hx
  have hconj : IsNilpotent.exp x * IsNilpotent.exp y * IsNilpotent.exp (-x) =
      IsNilpotent.exp y * IsNilpotent.exp z := by
    rw [exp_mul_exp_mul_exp_neg_eq_exp_expAd (K := ℚ) hx,
      expAd_apply_of_lie_lie_eq_zero
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hx).exists_pow_apply_eq_zero
        (by rw [hxy]; exact hxz.lie_eq),
      hxy, IsNilpotent.exp_add_of_commute hyz hy hz]
  calc
    IsNilpotent.exp x * IsNilpotent.exp y =
        (IsNilpotent.exp x * IsNilpotent.exp y * IsNilpotent.exp (-x)) *
          IsNilpotent.exp x := by
            rw [mul_assoc, IsNilpotent.exp_neg_mul_exp_self hx, mul_one]
    _ = IsNilpotent.exp y * IsNilpotent.exp z * IsNilpotent.exp x := by rw [hconj]

end Associative

end TauCeti
