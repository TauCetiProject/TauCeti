/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence

/-!
# Abelian three-cocycles and their quadratic maps

An abelian `3`-cocycle on an additive commutative monoid `I` with values in `Rˣ` is a normalized
`3`-cocycle `ω` together with a function `braid : I → I → Rˣ` satisfying the scalar forms of the
two hexagon axioms. These are the data of a braiding on `I`-graded objects with associator twisted
by `ω`, acting on homogeneous objects of degrees `i` and `j` by `braid i j`.

When `I` is a group, the self-braiding `i ↦ braid i i` is a quadratic map from `I` to `Rˣ`, whose
polar form is the double braiding `braid i j * braid j i`. It depends only on the gauge class of the
abelian cocycle. In particular `braid (-i) (-i) = braid i i`, and `QuadraticMap.polarBilin` gives
the symmetric bicharacter of the braiding.

## Main definitions

* `TauCeti.GradedObject.AbelianThreeCocycle I R`: a normalized `3`-cocycle with a scalar braiding.
* `TauCeti.GradedObject.AbelianThreeCocycle.Gauge c d`: a normalized `2`-cochain carrying the
  associator and the braiding of `c` to those of `d`.
* `TauCeti.GradedObject.AbelianThreeCocycle.q`: the quadratic map of an abelian `3`-cocycle.

## Main statements

* `TauCeti.GradedObject.AbelianThreeCocycle.polar_q`: the polar form of `q` is the double braiding.
* `TauCeti.GradedObject.AbelianThreeCocycle.Gauge.q_eq`: gauge equivalent abelian `3`-cocycles have
  the same quadratic map.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
-/

public section

namespace TauCeti.GradedObject

/-- An abelian `3`-cocycle on an additive commutative monoid `I` with values in the units of `R`:
a normalized `3`-cocycle `ω` and a scalar braiding satisfying the two hexagon equations. The
equations are those of `CategoryTheory.BraidedCategory`, with the inverses cleared. -/
@[ext]
structure AbelianThreeCocycle (I : Type*) [AddCommMonoid I] (R : Type*) [CommMonoid R] extends
    TwistingCocycle I R where
  /-- The scalar by which the braiding acts in bidegree `(i, j)`. -/
  braid : I → I → Rˣ
  /-- The hexagon equation for braiding `i` past `j + k`. -/
  hexagon_forward (i j k : I) :
    ω i j k * braid i (j + k) * ω j k i = braid i j * ω j i k * braid i k
  /-- The hexagon equation for braiding `i + j` past `k`. -/
  hexagon_reverse (i j k : I) :
    braid (i + j) k * ω i k j = ω i j k * ω k i j * braid j k * braid i k

namespace AbelianThreeCocycle

section Monoid

variable {I R : Type*} [AddCommMonoid I] [CommMonoid R] (c d : AbelianThreeCocycle I R)

/-- Braiding with the unit degree on the left is trivial. -/
@[simp]
lemma braid_zero_left (i : I) : c.braid 0 i = 1 := by
  simpa using c.hexagon_reverse 0 0 i

/-- Braiding with the unit degree on the right is trivial. -/
@[simp]
lemma braid_zero_right (i : I) : c.braid i 0 = 1 := by
  simpa using c.hexagon_forward i 0 0

/-- The double braiding is multiplicative in the first variable. -/
lemma braid_mul_braid_add_left (i j k : I) :
    c.braid (i + j) k * c.braid k (i + j) =
      (c.braid i k * c.braid k i) * (c.braid j k * c.braid k j) := by
  have h₁ := congrArg Additive.ofMul (c.hexagon_reverse i j k)
  have h₂ := congrArg Additive.ofMul (c.hexagon_forward k i j)
  apply Additive.ofMul.injective
  simp only [ofMul_mul] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₁ + h₂

/-- The self-braiding of a sum differs from the product of the self-braidings by the double
braiding. -/
lemma braid_add_self (i j : I) :
    c.braid (i + j) (i + j) =
      c.braid i i * c.braid j j * (c.braid i j * c.braid j i) := by
  have h₁ := congrArg Additive.ofMul (c.hexagon_reverse i j (i + j))
  have h₂ := congrArg Additive.ofMul (c.hexagon_forward j i j)
  have h₃ := congrArg Additive.ofMul (c.hexagon_forward i i j)
  have h₄ := congrArg Additive.ofMul (c.cocycle i j i j)
  rw [add_comm j i] at h₄
  apply Additive.ofMul.injective
  simp only [ofMul_mul] at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄

/-- The trivial abelian `3`-cocycle. -/
instance : One (AbelianThreeCocycle I R) where
  one :=
    { ω := 1
      braid := 1
      cocycle := by simp
      ω_zero := by simp
      hexagon_forward := by simp
      hexagon_reverse := by simp }

/-- The trivial abelian `3`-cocycle has trivial associator. -/
@[simp]
lemma one_ω (i j k : I) : (1 : AbelianThreeCocycle I R).ω i j k = 1 := (rfl)

/-- The trivial abelian `3`-cocycle has trivial braiding. -/
@[simp]
lemma one_braid (i j : I) : (1 : AbelianThreeCocycle I R).braid i j = 1 := (rfl)

/-- Abelian `3`-cocycles are divided pointwise. -/
instance : Div (AbelianThreeCocycle I R) where
  div c d :=
    { ω i j k := c.ω i j k / d.ω i j k
      braid i j := c.braid i j / d.braid i j
      cocycle i j k l := by
        simp only [div_mul_div_comm, c.cocycle, d.cocycle]
      ω_zero := by simp
      hexagon_forward i j k := by
        simp only [div_mul_div_comm, c.hexagon_forward, d.hexagon_forward]
      hexagon_reverse i j k := by
        simp only [div_mul_div_comm, c.hexagon_reverse, d.hexagon_reverse] }

/-- The associator of a quotient of abelian `3`-cocycles is the quotient of the associators. -/
@[simp]
lemma div_ω (i j k : I) : (c / d).ω i j k = c.ω i j k / d.ω i j k := (rfl)

/-- The braiding of a quotient of abelian `3`-cocycles is the quotient of the braidings. -/
@[simp]
lemma div_braid (i j : I) : (c / d).braid i j = c.braid i j / d.braid i j := (rfl)

/-- A gauge equivalence of abelian `3`-cocycles: a gauge of the underlying twisting cocycles whose
scalar tensorator also carries the braiding of `c` to the braiding of `d`. -/
@[ext]
structure Gauge (c d : AbelianThreeCocycle I R) extends
    TwistingCocycle.Gauge c.toTwistingCocycle d.toTwistingCocycle where
  /-- Compatibility of the tensorator with the braidings. -/
  braid_comm (i j : I) : u i j * c.braid i j = d.braid i j * u j i

namespace Gauge

variable {c d}

/-- The identity gauge of an abelian `3`-cocycle. -/
def refl (c : AbelianThreeCocycle I R) : Gauge c c where
  toGauge := .refl _
  braid_comm := by simp

/-- Inverting the `2`-cochain reverses a gauge of abelian `3`-cocycles. -/
def symm (g : Gauge c d) : Gauge d c where
  toGauge := g.toGauge.symm
  braid_comm i j := by
    rw [TwistingCocycle.Gauge.symm_u, TwistingCocycle.Gauge.symm_u, inv_mul_eq_iff_eq_mul,
      ← mul_assoc, g.braid_comm, mul_inv_cancel_right]

/-- The identity gauge has the identity as underlying gauge of twisting cocycles. -/
@[simp]
lemma refl_toGauge (c : AbelianThreeCocycle I R) : (refl c).toGauge = .refl _ := (rfl)

/-- The reversed gauge has the reverse as underlying gauge of twisting cocycles. -/
@[simp]
lemma symm_toGauge (g : Gauge c d) : g.symm.toGauge = g.toGauge.symm := (rfl)

/-- Trivializing the quotient of two abelian `3`-cocycles gives a gauge between them. -/
def ofDiv (g : Gauge (c / d) 1) : Gauge c d where
  u := g.u
  u_zero_left := g.u_zero_left
  u_zero_right := g.u_zero_right
  coherence i j k := by
    have h := g.coherence i j k
    rw [div_ω, one_ω, one_mul, ← mul_div_assoc, div_eq_iff_eq_mul] at h
    rw [h, mul_comm _ (d.ω i j k), mul_assoc]
  braid_comm i j := by
    have h := g.braid_comm i j
    rw [div_braid, one_braid, one_mul, ← mul_div_assoc, div_eq_iff_eq_mul] at h
    rw [h, mul_comm]

/-- The gauge obtained from a trivialization of the quotient has the same `2`-cochain. -/
@[simp]
lemma ofDiv_u (g : Gauge (c / d) 1) (i j : I) : (ofDiv g).u i j = g.u i j := (rfl)

/-- A gauge preserves the self-braiding. -/
lemma braid_self_eq (g : Gauge c d) (i : I) : c.braid i i = d.braid i i :=
  mul_left_cancel ((g.braid_comm i i).trans (mul_comm _ _))

end Gauge

end Monoid

section Group

variable {I R : Type*} [AddCommGroup I] [CommMonoid R] (c : AbelianThreeCocycle I R)

/-- The polar form of the self-braiding is the double braiding. -/
private lemma polar_braid (i j : I) :
    QuadraticMap.polar (fun i ↦ Additive.ofMul (c.braid i i)) i j =
      Additive.ofMul (c.braid i j * c.braid j i) := by
  simp only [QuadraticMap.polar, c.braid_add_self i j, ofMul_mul]
  abel

/-- The double braiding as a homomorphism in the first variable. -/
private def doubleBraid (j : I) : I →+ Additive Rˣ where
  toFun i := Additive.ofMul (c.braid i j * c.braid j i)
  map_zero' := by simp
  map_add' i i' := by rw [c.braid_mul_braid_add_left, ofMul_mul]

private lemma braid_zsmul_self (n : ℤ) (i : I) :
    Additive.ofMul (c.braid (n • i) (n • i)) = (n * n) • Additive.ofMul (c.braid i i) := by
  have step (m : ℤ) : Additive.ofMul (c.braid ((m + 1) • i) ((m + 1) • i)) =
      Additive.ofMul (c.braid (m • i) (m • i)) + (2 * m + 1) • Additive.ofMul (c.braid i i) := by
    have h : Additive.ofMul (c.braid (m • i) i * c.braid i (m • i)) =
        m • Additive.ofMul (c.braid i i * c.braid i i) := map_zsmul (c.doubleBraid i) m i
    rw [add_smul, one_smul, c.braid_add_self, ofMul_mul, ofMul_mul, h, ofMul_mul]
    module
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]; module
  | pred n ih =>
    have h := step (-n - 1)
    rw [sub_add_cancel, ih] at h
    rw [← sub_eq_iff_eq_add] at h
    rw [← h]
    module

/-- The quadratic map of an abelian `3`-cocycle on a group: its value at `i` is the scalar
`braid i i` by which the braiding acts on the square of a homogeneous object of degree `i`. -/
def q : QuadraticMap ℤ I (Additive Rˣ) :=
  .ofPolar (fun i ↦ Additive.ofMul (c.braid i i)) c.braid_zsmul_self
    (fun i i' j ↦ by
      simp only [polar_braid]
      exact map_add (c.doubleBraid j) i i')
    (fun n i j ↦ by
      simp only [polar_braid]
      exact map_zsmul (c.doubleBraid j) n i)

/-- The quadratic map of an abelian `3`-cocycle is its self-braiding. -/
@[simp]
lemma q_apply (i : I) : c.q i = Additive.ofMul (c.braid i i) := (rfl)

/-- The self-braiding is invariant under negation of the degree. -/
@[simp]
lemma braid_neg_self (i : I) : c.braid (-i) (-i) = c.braid i i :=
  Additive.ofMul.injective (c.q.map_neg i)

/-- The polar form of the quadratic map of an abelian `3`-cocycle is the double braiding. -/
@[simp]
lemma polar_q (i j : I) :
    QuadraticMap.polar c.q i j = Additive.ofMul (c.braid i j * c.braid j i) :=
  c.polar_braid i j

/-- Gauge equivalent abelian `3`-cocycles have the same quadratic map. -/
lemma Gauge.q_eq {c d : AbelianThreeCocycle I R} (g : Gauge c d) : c.q = d.q := by
  ext i
  simp [g.braid_self_eq i]

end Group

end AbelianThreeCocycle

end TauCeti.GradedObject
