/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.CoordChange
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
-- Proof-only: the examples use Kummer irreducibility and the degree of a rational function.
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Smooth hyperelliptic models

A Weierstrass model `y² + h(x) y = f(x)` of genus `g` over a commutative ring `R` is *smooth*
(`Model.IsSmooth`) when its discriminant `Δ` is a unit of `R`, exactly as Mathlib's
`WeierstrassCurve.IsElliptic` asks of a Weierstrass curve; over a field this says `Δ ≠ 0`. This is
the hypothesis under which a model defines a curve: a hyperelliptic curve is a smooth model with
`g ≥ 2`.

The notion is checked fibre by fibre: `Δ` is a unit exactly when its image in the residue field of
every prime ideal of `R` is nonzero, so a model is smooth exactly when its reduction at every prime
is (`Model.isSmooth_iff_forall_isSmooth_map_residueField`). Over a field in which `2 ≠ 0` it is the
classical condition on the Weierstrass form `G = 4f + h²`: viewed as a binary form of degree
`2g + 2`, `G` must have `2g + 2` distinct roots on the projective line, that is, `G` is separable
of degree `2g + 1` or `2g + 2` (`Model.isSmooth_iff_separable`). Separability, not
squarefreeness, is the right condition over an imperfect field: over `𝔽₅(t)` the polynomial
`x⁵ - t` is irreducible, hence squarefree, while the model `y² = x⁵ - t` is not smooth.

In characteristic `2` the Weierstrass form is `h²`, which is never separable of positive degree,
while the model `y² + y = x⁵` is smooth over `𝔽₂`; there the hypothesis `2 ≠ 0` cannot be dropped.

## Main definitions

* `TauCeti.HyperellipticCurve.Model.IsSmooth`: the discriminant of the model is a unit.

## Main results

* `Model.isSmooth_iff_Δ_ne_zero`: over a field, a model is smooth exactly when `Δ ≠ 0`.
* `Model.isSmooth_iff_forall_isSmooth_map_residueField`: smoothness is fibrewise smoothness.
* `CoordChange.isSmooth_smul_iff`: changes of coordinates preserve smoothness.
* `Model.isSmooth_iff_separable`: over a field with `2 ≠ 0`, a model is smooth exactly when its
  Weierstrass form is separable of degree at least `2g + 1`.
* `Model.separable_weierstrassForm`, `Model.squarefree_weierstrassForm` and
  `Model.two_mul_add_one_le_natDegree_weierstrassForm`: the two halves of this criterion for a
  smooth model.
* `Model.isSmooth_iff_separable_of_h_eq_zero`: the same for `y² = f(x)` in terms of `f`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342
  (1994), §1.
* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.2.
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}

/-- A model `y² + h(x) y = f(x)` is **smooth** when its discriminant `Δ` is a unit. Over a field
this is `Δ ≠ 0` (`Model.isSmooth_iff_Δ_ne_zero`), and away from characteristic `2` it says that the
Weierstrass form `4f + h²` is separable of degree at least `2g + 1`
(`Model.isSmooth_iff_separable`). -/
@[mk_iff]
protected class IsSmooth (W : Model R g) : Prop where
  isUnit : IsUnit W.Δ

/-- The discriminant of a smooth model is a unit. -/
theorem isUnit_Δ (W : Model R g) [W.IsSmooth] : IsUnit W.Δ :=
  IsSmooth.isUnit

/-- Smoothness is preserved by every ring homomorphism, in particular by base change and by
reduction. -/
instance (W : Model R g) [W.IsSmooth] (φ : R →+* S) : (W.map φ).IsSmooth := by
  rw [isSmooth_iff, map_Δ]
  exact W.isUnit_Δ.map φ

/-- Over a field, a model is smooth exactly when its discriminant is nonzero. -/
theorem isSmooth_iff_Δ_ne_zero {k : Type*} [Field k] (W : Model k g) : W.IsSmooth ↔ W.Δ ≠ 0 := by
  rw [isSmooth_iff, isUnit_iff_ne_zero]

/-- **Smoothness is fibrewise smoothness.** A model over `R` is smooth exactly when its reduction
to the residue field of every prime ideal of `R` is smooth. -/
theorem isSmooth_iff_forall_isSmooth_map_residueField (W : Model R g) :
    W.IsSmooth ↔
      ∀ (p : Ideal R) [p.IsPrime], (W.map (algebraMap R p.ResidueField)).IsSmooth := by
  simp only [isSmooth_iff_Δ_ne_zero, map_Δ, ne_eq, Ideal.algebraMap_residueField_eq_zero]
  refine ⟨fun hW p hp hmem ↦ hp.ne_top (Ideal.eq_top_of_isUnit_mem p hmem hW.isUnit),
    fun h ↦ ⟨?_⟩⟩
  by_contra hu
  obtain ⟨p, hp, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hu)
  have := hp.isPrime
  exact h p hmem

/-- **The smoothness criterion away from characteristic `2`.** Over a field in which `2 ≠ 0`, a
model is smooth exactly when its Weierstrass form `4f + h²` is separable of degree at least
`2g + 1`: as a binary form of degree `2g + 2` it has `2g + 2` distinct roots on the projective
line over an algebraic closure, one of them at infinity when the degree is `2g + 1`. Separability
cannot be weakened to squarefreeness over an imperfect field, and the hypothesis `2 ≠ 0` cannot be
dropped, since in characteristic `2` the Weierstrass form `h²` is never separable of positive
degree. -/
theorem isSmooth_iff_separable {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (W : Model k g) :
    W.IsSmooth ↔ W.weierstrassForm.Separable ∧ 2 * g + 1 ≤ W.weierstrassForm.natDegree := by
  rw [isSmooth_iff_Δ_ne_zero, ← mul_ne_zero_iff_left (pow_ne_zero (4 * (g + 1)) h2),
    two_pow_mul_Δ, formDiscr_ne_zero_iff (by omega) W.natDegree_weierstrassForm_le,
    show 2 * g + 2 - 1 = 2 * g + 1 by omega]

/-- Away from characteristic `2`, the Weierstrass form `4f + h²` of a smooth model is separable. -/
theorem separable_weierstrassForm {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (W : Model k g)
    [W.IsSmooth] : W.weierstrassForm.Separable :=
  ((isSmooth_iff_separable h2 W).1 ‹_›).1

/-- Away from characteristic `2`, the Weierstrass form `4f + h²` of a smooth model is
squarefree. -/
theorem squarefree_weierstrassForm {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (W : Model k g)
    [W.IsSmooth] : Squarefree W.weierstrassForm :=
  (W.separable_weierstrassForm h2).squarefree

/-- Away from characteristic `2`, the Weierstrass form `4f + h²` of a smooth model has degree at
least `2g + 1`. -/
theorem two_mul_add_one_le_natDegree_weierstrassForm {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (W : Model k g) [W.IsSmooth] : 2 * g + 1 ≤ W.weierstrassForm.natDegree :=
  ((isSmooth_iff_separable h2 W).1 ‹_›).2

/-- **The smoothness criterion for `y² = f(x)`.** Over a field in which `2 ≠ 0`, a model with
`h = 0` is smooth exactly when `f` is separable of degree `2g + 1` or `2g + 2`. -/
theorem isSmooth_iff_separable_of_h_eq_zero {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {W : Model k g} (hW : W.h = 0) :
    W.IsSmooth ↔ W.f.Separable ∧ 2 * g + 1 ≤ W.f.natDegree := by
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hG : W.weierstrassForm = C 4 * W.f := by
    rw [weierstrassForm_def, hW, zero_pow two_ne_zero, add_zero, C_ofNat]
  rw [isSmooth_iff_separable h2, hG, natDegree_C_mul h4]
  exact and_congr_left' (associated_unit_mul_left W.f _ (isUnit_C.mpr h4.isUnit)).separable_iff

end Model

namespace CoordChange

variable {R : Type*} [CommRing R] {g : ℕ}

/-- A change of coordinates preserves smoothness. -/
@[simp]
theorem isSmooth_smul_iff (γ : CoordChange R g) (W : Model R g) :
    (γ • W).IsSmooth ↔ W.IsSmooth := by
  simp only [Model.isSmooth_iff, isUnit_Δ_smul_iff]

/-- A change of coordinates sends a smooth model to a smooth model. -/
instance (γ : CoordChange R g) (W : Model R g) [W.IsSmooth] : (γ • W).IsSmooth :=
  (isSmooth_smul_iff γ W).mpr ‹_›

end CoordChange

/-! ### Examples -/

section Examples

open Model

/-- The genus-two model `y² = x⁵ - 1` over `ℚ` is smooth: `x⁵ - 1` is separable of degree `5`. -/
example : (⟨X ^ 5 - 1, 0, by compute_degree!, by simp⟩ : Model ℚ 2).IsSmooth := by
  refine (isSmooth_iff_separable_of_h_eq_zero two_ne_zero rfl).mpr ⟨?_, ?_⟩
  · simpa using separable_X_pow_sub_C (n := 5) (1 : ℚ) (by norm_num) one_ne_zero
  · have h5 : (X ^ 5 - 1 : ℚ[X]).natDegree = 5 := by compute_degree!
    simp [h5]

/-- Over `𝔽₅(t)`, the polynomial `x⁵ - t` is irreducible, hence squarefree, but the genus-two
model `y² = x⁵ - t` is not smooth: `x⁵ - t` is inseparable, its derivative `5x⁴` being zero. The
instance argument only records that `5` is prime, which makes `ZMod 5` a field. -/
example [Fact (Nat.Prime 5)] :
    Squarefree (X ^ 5 - C (RatFunc.X : RatFunc (ZMod 5))) ∧
      ¬ (⟨X ^ 5 - C RatFunc.X, 0, by compute_degree!, by simp⟩ :
        Model (RatFunc (ZMod 5)) 2).IsSmooth := by
  have h2 : (2 : RatFunc (ZMod 5)) ≠ 0 := by
    have h := (algebraMap (ZMod 5) (RatFunc (ZMod 5))).injective.ne
      (show (2 : ZMod 5) ≠ 0 by decide +revert)
    rwa [map_ofNat, map_zero] at h
  refine ⟨(irreducible_X_pow_sub_C_of_prime Nat.prime_five fun b hb ↦ ?_).squarefree, ?_⟩
  · -- A fifth power has degree divisible by `5`, while `t` has degree `1`.
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact RatFunc.X_ne_zero (by simpa using hb.symm)
    have hdeg := congrArg RatFunc.intDegree hb
    simp [pow_succ, RatFunc.intDegree_mul, hb0] at hdeg
    omega
  · rw [isSmooth_iff_separable_of_h_eq_zero h2 rfl]
    rintro ⟨hsep, -⟩
    have h5 : ((5 : ℕ) : RatFunc (ZMod 5)) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 5) (RatFunc (ZMod 5))), ZMod.natCast_self, map_zero]
    have hder : derivative (X ^ 5 - C (RatFunc.X : RatFunc (ZMod 5))) = 0 := by
      rw [derivative_sub, derivative_X_pow, derivative_C, h5]
      simp
    have hunit := (separable_def _).mp hsep
    rw [hder, isCoprime_zero_right] at hunit
    have := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_X_pow_sub_C] at this
    omega

end Examples

end TauCeti.HyperellipticCurve
