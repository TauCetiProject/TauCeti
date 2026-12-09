/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.CayleyDickson.Artin
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Schafer derivations of the double of the quaternions

The **Schafer derivation** `D_{a,b}(x) = [[a, b], x] + 3 • (a, x, b)` is a derivation of any
alternative algebra; for the Cayley–Dickson double of the quaternions over a commutative ring `R`,
these derivations span the whole derivation algebra.

The Leibniz rule `D_{a,b}(x y) = D_{a,b}(x) · y + x · D_{a,b}(y)` decomposes into two identities:

1. The **commutator Leibniz error** of `c` satisfies
   `[c, x y] − [c, x] y − x [c, y] = −3 • (c, x, y)` in any alternative algebra, because the
   associator is alternating.

2. The **Schafer identity** `(a, x y, b) − (a, x, b) y − x (a, y, b) = ([a, b], x, y)` holds
   by the Teichmüller identity; in an alternative algebra the right-hand side is `−(1/3)` times
   the commutator Leibniz error, so the two contributions cancel.

## Main definitions

* `TauCeti.CayleyDickson.schaferEnd`: the linear endomorphism
  `x ↦ [[a, b], x] + 3 • (a, x, b)`.
* `TauCeti.CayleyDickson.schaferDerivation`: the Schafer derivation bundled as an element of
  `derivationLieAlgebra R (CayleyDickson ℍ[R])`.

## Main results

* `TauCeti.CayleyDickson.comm_leibniz_eq_neg_three_smul_associator`: the commutator Leibniz error
  of an element `c` equals `−3 • (c, x, y)`.
* `TauCeti.CayleyDickson.schafer_identity`: the associator-derivation identity
  `(a, x y, b) − (a, x, b) y − x (a, y, b) = ([a, b], x, y)`.
* `TauCeti.CayleyDickson.schaferEnd_mem`: the Schafer endomorphism is a derivation.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press (1966), Ch. III §3.
-/

public section

open scoped Quaternion

namespace TauCeti

namespace CayleyDickson

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### The commutator Leibniz error -/

/-- **In any nonassociative algebra**, the Leibniz error of left multiplication by `c` (applied to
a product `x * y`) decomposes into three associators.  This is a purely formal identity; it holds
without any alternativity hypothesis. -/
private theorem comm_leibniz_decomp (c x y : CayleyDickson ℍ[R]) :
    ⁅c, x * y⁆ - ⁅c, x⁆ * y - x * ⁅c, y⁆ =
      -associator c x y + associator x c y - associator x y c := by
  simp only [Ring.lie_def, associator_apply, sub_mul, mul_sub]
  abel

/-- **The commutator Leibniz error is `−3 • (c, x, y)`** in the double of the quaternions, because
the associator is alternating: `(x, c, y) = −(c, x, y)` by `associator_swap_left`, and
`(x, y, c) = (c, x, y)` by the two swap lemmas. -/
theorem comm_leibniz_eq_neg_three_smul_associator (c x y : CayleyDickson ℍ[R]) :
    ⁅c, x * y⁆ - ⁅c, x⁆ * y - x * ⁅c, y⁆ = -(3 : R) • associator c x y := by
  have hs₁ : associator x c y = -associator c x y := associator_swap_left c x y
  have hs₂ : associator x y c = associator c x y := by
    rw [associator_swap_right x c y, hs₁, neg_neg]
  rw [comm_leibniz_decomp, hs₁, hs₂]
  module

/-! ### The Schafer identity -/

/-- Tactic macro that expands a CayleyDickson-over-quaternion goal to an `R`-polynomial and closes
it with `ring`.  Each scalar component of the octonion identity is a polynomial in 32 `R`-variables
(four quaternion components per each of four octonion variables), so `ring` can handle one component
within the heartbeat budget but not all eight at once.  Hence `schafer_identity` is split into eight
helper lemmas, one per `R`-component. -/
local macro "schafer_simp" : tactic =>
  `(tactic| (simp only [associator_apply, sub_fst, sub_snd, mul_fst, mul_snd, star_fst, star_snd,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]; ring))

private theorem schafer_identity_fst_re (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).fst.re =
      (associator (a * b - b * a) x y).fst.re := by schafer_simp

private theorem schafer_identity_fst_imI (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).fst.imI =
      (associator (a * b - b * a) x y).fst.imI := by schafer_simp

private theorem schafer_identity_fst_imJ (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).fst.imJ =
      (associator (a * b - b * a) x y).fst.imJ := by schafer_simp

private theorem schafer_identity_fst_imK (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).fst.imK =
      (associator (a * b - b * a) x y).fst.imK := by schafer_simp

private theorem schafer_identity_snd_re (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).snd.re =
      (associator (a * b - b * a) x y).snd.re := by schafer_simp

private theorem schafer_identity_snd_imI (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).snd.imI =
      (associator (a * b - b * a) x y).snd.imI := by schafer_simp

private theorem schafer_identity_snd_imJ (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).snd.imJ =
      (associator (a * b - b * a) x y).snd.imJ := by schafer_simp

private theorem schafer_identity_snd_imK (a b x y : CayleyDickson ℍ[R]) :
    (associator a (x * y) b - associator a x b * y - x * associator a y b).snd.imK =
      (associator (a * b - b * a) x y).snd.imK := by schafer_simp

/-- **The Schafer identity**: in the double of the quaternions,
`(a, x y, b) − (a, x, b) y − x (a, y, b) = ([a, b], x, y)`.

This says that the map `z ↦ (a, z, b)` almost satisfies the Leibniz rule, with error given by an
associator whose first argument is the commutator `[a, b]`. Combined with the commutator Leibniz
error above, it shows that `D_{a,b} = [[a,b], ·] + 3 (a, ·, b)` is a derivation.

The proof reduces to eight `R`-polynomial identities (one per real component of the octonion),
each closed by `ring`.  The heartbeat budget prevents closing all eight in a single declaration,
so each component is proved as a separate private lemma and assembled here via `ext`. -/
theorem schafer_identity (a b x y : CayleyDickson ℍ[R]) :
    associator a (x * y) b - associator a x b * y - x * associator a y b =
      associator (a * b - b * a) x y :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext
      (schafer_identity_fst_re a b x y)
      (schafer_identity_fst_imI a b x y)
      (schafer_identity_fst_imJ a b x y)
      (schafer_identity_fst_imK a b x y))
    (QuaternionAlgebra.ext
      (schafer_identity_snd_re a b x y)
      (schafer_identity_snd_imI a b x y)
      (schafer_identity_snd_imJ a b x y)
      (schafer_identity_snd_imK a b x y))

/-! ### The Schafer derivation -/

/-- The underlying endomorphism of `TauCeti.CayleyDickson.schaferDerivation`: the linear map
`x ↦ [[a, b], x] + 3 • (a, x, b)`, written without the Lie bracket notation as
`x ↦ (a * b − b * a) * x − x * (a * b − b * a) + 3 • (a, x, b)`. -/
def schaferEnd (a b : CayleyDickson ℍ[R]) : Module.End R (CayleyDickson ℍ[R]) where
  toFun x := (a * b - b * a) * x - x * (a * b - b * a) + (3 : R) • associator a x b
  map_add' x y := by
    simp only [associator_add_middle, mul_add, add_mul]
    module
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [associator_smul_middle, smul_mul_assoc, mul_smul_comm, smul_comm (3 : R) r,
      ← smul_sub, ← smul_add]

@[simp]
theorem schaferEnd_apply (a b x : CayleyDickson ℍ[R]) :
    schaferEnd a b x =
      (a * b - b * a) * x - x * (a * b - b * a) + (3 : R) • associator a x b := (rfl)

/-- `TauCeti.CayleyDickson.schaferEnd` written with the Lie bracket. -/
theorem schaferEnd_eq_lie (a b x : CayleyDickson ℍ[R]) :
    schaferEnd a b x = ⁅a * b - b * a, x⁆ + (3 : R) • associator a x b := by
  simp only [schaferEnd_apply, Ring.lie_def]

/-- **The Schafer endomorphism satisfies the Leibniz rule.**  Combining the commutator Leibniz error
`[c, x y] − [c, x] y − x [c, y] = −3 • (c, x, y)` at `c = [a, b]` with the Schafer identity
`(a, x y, b) − (a, x, b) y − x (a, y, b) = ([a, b], x, y)`, the error
`D(x y) − D(x) y − x D(y)` is `−3 • ([a,b], x, y) + 3 • ([a,b], x, y) = 0`. -/
theorem schaferEnd_mem (a b : CayleyDickson ℍ[R]) :
    schaferEnd a b ∈ derivationLieAlgebra R (CayleyDickson ℍ[R]) := by
  rw [mem_derivationLieAlgebra]
  intro x y
  set c := a * b - b * a with hc_def
  have h₁ := comm_leibniz_eq_neg_three_smul_associator c x y
  have h₂ := schafer_identity a b x y
  -- Express the difference D(xy) - D(x)y - xD(y) as two parts:
  -- the commutator Leibniz error and the scaled associator Leibniz error.
  suffices key : schaferEnd a b (x * y) - (schaferEnd a b x * y + x * schaferEnd a b y) = 0 by
    exact sub_eq_zero.mp key
  -- Decompose the difference
  have expand :
      schaferEnd a b (x * y) - (schaferEnd a b x * y + x * schaferEnd a b y) =
      (⁅c, x * y⁆ - ⁅c, x⁆ * y - x * ⁅c, y⁆) +
      (3 : R) • (associator a (x * y) b - associator a x b * y - x * associator a y b) := by
    simp only [schaferEnd_eq_lie, ← hc_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_sub]
    abel
  rw [expand, h₁, h₂, hc_def]
  module

/-- The **Schafer derivation** `D_{a,b}` of the double of the quaternions: a derivation bundled from
the linear endomorphism `TauCeti.CayleyDickson.schaferEnd`.  It maps
`x ↦ [[a, b], x] + 3 • (a, x, b)`. -/
def schaferDerivation (a b : CayleyDickson ℍ[R]) :
    derivationLieAlgebra R (CayleyDickson ℍ[R]) :=
  ⟨schaferEnd a b, schaferEnd_mem a b⟩

end CayleyDickson

end TauCeti
