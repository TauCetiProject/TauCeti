/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.Comap
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Abelian three-cocycles and their quadratic maps

An abelian `3`-cocycle on an additive commutative monoid `I` with values in `Rˣ` is a normalized
`3`-cocycle `ω` together with a function `braid : I → I → Rˣ` satisfying the scalar forms of the
two hexagon axioms. These are the scalars twisting the braided monoidal structure of `I`-graded
objects in a braided linear category `C`: on homogeneous objects of degrees `i` and `j`, the twisted
braiding is `braid i j` times the braiding of `C`. On the rank one objects `δ_i` and `δ_j` of graded
modules it is multiplication by `braid i j`.

When `I` is a group, the self-braiding `i ↦ braid i i` is a quadratic map from `I` to `Rˣ`, whose
polar form is the double braiding `braid i j * braid j i`. It depends only on the gauge class of the
abelian cocycle. In particular `braid (-i) (-i) = braid i i`, and `QuadraticMap.polarBilin` gives
the symmetric bicharacter of the braiding.

## Main definitions

* `TauCeti.GradedObject.AbelianThreeCocycle I R`: a normalized `3`-cocycle with a scalar braiding.
  These form a commutative group under pointwise multiplication.
* `TauCeti.GradedObject.AbelianThreeCocycle.Gauge c d`: a normalized `2`-cochain carrying the
  associator and the braiding of `c` to those of `d`.
* `TauCeti.GradedObject.AbelianThreeCocycle.comap`: the pullback along an additive homomorphism,
  bundled as a group homomorphism in `comapHom`.
* `TauCeti.GradedObject.AbelianThreeCocycle.q`: the quadratic map of an abelian `3`-cocycle,
  bundled as a group homomorphism in `qHom`.

## Main statements

* `TauCeti.GradedObject.AbelianThreeCocycle.polar_q`: the polar form of `q` is the double braiding.
* `TauCeti.GradedObject.AbelianThreeCocycle.Gauge.q_eq`: gauge equivalent abelian `3`-cocycles have
  the same quadratic map.
* `TauCeti.GradedObject.AbelianThreeCocycle.nonempty_gauge_iff_nonempty_gauge_div_one`: gauge
  equivalence is triviality of the quotient up to gauge.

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
  /-- The scalar multiplying the braiding of the base category in bidegree `(i, j)`. -/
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

/-- Abelian `3`-cocycles are multiplied pointwise. -/
instance : Mul (AbelianThreeCocycle I R) where
  mul c d :=
    { ω i j k := c.ω i j k * d.ω i j k
      braid i j := c.braid i j * d.braid i j
      cocycle i j k l := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          congrArg₂ (· * ·) (c.cocycle i j k l) (d.cocycle i j k l)
      ω_zero := by simp
      hexagon_forward i j k := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          congrArg₂ (· * ·) (c.hexagon_forward i j k) (d.hexagon_forward i j k)
      hexagon_reverse i j k := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          congrArg₂ (· * ·) (c.hexagon_reverse i j k) (d.hexagon_reverse i j k) }

/-- The associator of a product of abelian `3`-cocycles is the product of the associators. -/
@[simp]
lemma mul_ω (i j k : I) : (c * d).ω i j k = c.ω i j k * d.ω i j k := (rfl)

/-- The braiding of a product of abelian `3`-cocycles is the product of the braidings. -/
@[simp]
lemma mul_braid (i j : I) : (c * d).braid i j = c.braid i j * d.braid i j := (rfl)

/-- Abelian `3`-cocycles are inverted pointwise. -/
instance : Inv (AbelianThreeCocycle I R) where
  inv c :=
    { ω i j k := (c.ω i j k)⁻¹
      braid i j := (c.braid i j)⁻¹
      cocycle i j k l := by simpa only [mul_inv] using congrArg (·⁻¹) (c.cocycle i j k l)
      ω_zero := by simp
      hexagon_forward i j k := by
        simpa only [mul_inv] using congrArg (·⁻¹) (c.hexagon_forward i j k)
      hexagon_reverse i j k := by
        simpa only [mul_inv] using congrArg (·⁻¹) (c.hexagon_reverse i j k) }

/-- The associator of the inverse of an abelian `3`-cocycle is the inverse of the associator. -/
@[simp]
lemma inv_ω (i j k : I) : c⁻¹.ω i j k = (c.ω i j k)⁻¹ := (rfl)

/-- The braiding of the inverse of an abelian `3`-cocycle is the inverse of the braiding. -/
@[simp]
lemma inv_braid (i j : I) : c⁻¹.braid i j = (c.braid i j)⁻¹ := (rfl)

/-- Abelian `3`-cocycles form a commutative group under pointwise multiplication. -/
instance : CommGroup (AbelianThreeCocycle I R) where
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp [mul_comm]

/-- The associator of a quotient of abelian `3`-cocycles is the quotient of the associators. -/
@[simp]
lemma div_ω (i j k : I) : (c / d).ω i j k = c.ω i j k / d.ω i j k := by
  simp only [div_eq_mul_inv, mul_ω, inv_ω]

/-- The braiding of a quotient of abelian `3`-cocycles is the quotient of the braidings. -/
@[simp]
lemma div_braid (i j : I) : (c / d).braid i j = c.braid i j / d.braid i j := by
  simp only [div_eq_mul_inv, mul_braid, inv_braid]

/-- The pullback of an abelian `3`-cocycle along an additive monoid homomorphism. -/
-- Expose the underlying twisting cocycle, so that `Gauge.comap_toGauge` is well typed.
@[expose]
def comap {J : Type*} [AddCommMonoid J] (c : AbelianThreeCocycle J R) (f : I →+ J) :
    AbelianThreeCocycle I R where
  toTwistingCocycle := c.toTwistingCocycle.comap f
  braid i j := c.braid (f i) (f j)
  hexagon_forward i j k := by simpa using c.hexagon_forward (f i) (f j) (f k)
  hexagon_reverse i j k := by simpa using c.hexagon_reverse (f i) (f j) (f k)

section Comap

variable {J K : Type*} [AddCommMonoid J] [AddCommMonoid K]

/-- The underlying twisting cocycle of a pullback is the pullback. -/
@[simp]
lemma comap_toTwistingCocycle (c : AbelianThreeCocycle J R) (f : I →+ J) :
    (c.comap f).toTwistingCocycle = c.toTwistingCocycle.comap f := (rfl)

/-- The pulled back braiding evaluates the original braiding at the images. -/
@[simp]
lemma comap_braid (c : AbelianThreeCocycle J R) (f : I →+ J) (i j : I) :
    (c.comap f).braid i j = c.braid (f i) (f j) := (rfl)

/-- Pulling back along the identity does nothing. -/
@[simp]
lemma comap_id : c.comap (.id I) = c := by
  ext <;> simp

/-- Pulling back twice is pulling back along the composite. -/
@[simp]
lemma comap_comap (c : AbelianThreeCocycle K R) (f : J →+ K) (g : I →+ J) :
    (c.comap f).comap g = c.comap (f.comp g) := by
  ext <;> simp

/-- Pulling back along an additive monoid homomorphism, as a homomorphism of groups of abelian
`3`-cocycles. -/
def comapHom (f : I →+ J) : AbelianThreeCocycle J R →* AbelianThreeCocycle I R where
  toFun c := c.comap f
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- The homomorphism `comapHom f` pulls back along `f`. -/
@[simp]
lemma comapHom_apply (f : I →+ J) (c : AbelianThreeCocycle J R) : comapHom f c = c.comap f := (rfl)

/-- Pulling back the trivial abelian `3`-cocycle gives the trivial abelian `3`-cocycle. -/
@[simp]
lemma one_comap (f : I →+ J) : (1 : AbelianThreeCocycle J R).comap f = 1 :=
  map_one (comapHom f)

/-- Pulling back a product of abelian `3`-cocycles is the product of the pullbacks. -/
@[simp]
lemma mul_comap (c d : AbelianThreeCocycle J R) (f : I →+ J) :
    (c * d).comap f = c.comap f * d.comap f :=
  map_mul (comapHom f) c d

/-- Pulling back the inverse of an abelian `3`-cocycle is the inverse of the pullback. -/
@[simp]
lemma inv_comap (c : AbelianThreeCocycle J R) (f : I →+ J) : c⁻¹.comap f = (c.comap f)⁻¹ :=
  map_inv (comapHom f) c

/-- Pulling back a quotient of abelian `3`-cocycles is the quotient of the pullbacks. -/
@[simp]
lemma div_comap (c d : AbelianThreeCocycle J R) (f : I →+ J) :
    (c / d).comap f = c.comap f / d.comap f :=
  map_div (comapHom f) c d

end Comap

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

/-- Gauges of abelian `3`-cocycles compose by multiplying their `2`-cochains. -/
def trans {e : AbelianThreeCocycle I R} (g : Gauge c d) (h : Gauge d e) : Gauge c e where
  toGauge := g.toGauge.trans h.toGauge
  braid_comm i j := by
    simp only [TwistingCocycle.Gauge.trans_u]
    calc
      _ = h.u i j * (g.u i j * c.braid i j) := by ac_rfl
      _ = h.u i j * d.braid i j * g.u j i := by rw [g.braid_comm]; ac_rfl
      _ = _ := by rw [h.braid_comm]; ac_rfl

/-- The pullback of a gauge along an additive monoid homomorphism. -/
def comap {J : Type*} [AddCommMonoid J] {c d : AbelianThreeCocycle J R} (g : Gauge c d)
    (f : I →+ J) : Gauge (c.comap f) (d.comap f) where
  toGauge := g.toGauge.comap f
  braid_comm i j := by simpa using g.braid_comm (f i) (f j)

/-- The identity gauge has the identity as underlying gauge of twisting cocycles. -/
@[simp]
lemma refl_toGauge (c : AbelianThreeCocycle I R) : (refl c).toGauge = .refl _ := (rfl)

/-- The reversed gauge has the reverse as underlying gauge of twisting cocycles. -/
@[simp]
lemma symm_toGauge (g : Gauge c d) : g.symm.toGauge = g.toGauge.symm := (rfl)

/-- The composite gauge has the composite as underlying gauge of twisting cocycles. -/
@[simp]
lemma trans_toGauge {e : AbelianThreeCocycle I R} (g : Gauge c d) (h : Gauge d e) :
    (g.trans h).toGauge = g.toGauge.trans h.toGauge := (rfl)

/-- The pulled back gauge has the pullback as underlying gauge of twisting cocycles. -/
@[simp]
lemma comap_toGauge {J : Type*} [AddCommMonoid J] {c d : AbelianThreeCocycle J R} (g : Gauge c d)
    (f : I →+ J) : (g.comap f).toGauge = g.toGauge.comap f := (rfl)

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

/-- A gauge between two abelian `3`-cocycles trivializes their quotient. -/
def toDiv (g : Gauge c d) : Gauge (c / d) 1 where
  u := g.u
  u_zero_left := g.u_zero_left
  u_zero_right := g.u_zero_right
  coherence i j k := by
    rw [div_ω, one_ω, one_mul, ← mul_div_assoc, div_eq_iff_eq_mul, g.coherence,
      mul_comm _ (d.ω i j k), mul_assoc]
  braid_comm i j := by
    rw [div_braid, one_braid, one_mul, ← mul_div_assoc, div_eq_iff_eq_mul, g.braid_comm, mul_comm]

/-- The trivialization of the quotient obtained from a gauge has the same `2`-cochain. -/
@[simp]
lemma toDiv_u (g : Gauge c d) (i j : I) : (toDiv g).u i j = g.u i j := (rfl)

/-- A gauge preserves the self-braiding. -/
lemma braid_self_eq (g : Gauge c d) (i : I) : c.braid i i = d.braid i i :=
  mul_left_cancel ((g.braid_comm i i).trans (mul_comm _ _))

end Gauge

/-- Two abelian `3`-cocycles are gauge equivalent exactly when their quotient is gauge equivalent to
the trivial one. -/
theorem nonempty_gauge_iff_nonempty_gauge_div_one :
    Nonempty (Gauge c d) ↔ Nonempty (Gauge (c / d) 1) :=
  ⟨.map .toDiv, .map .ofDiv⟩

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
  refine TauCeti.QuadraticMap.map_zsmul_of_parallelogram
    (f := fun i ↦ Additive.ofMul (c.braid i i)) (by simp) (fun x y ↦ ?_) n i
  have h : Additive.ofMul (c.braid (x - y) y * c.braid y (x - y)) =
      Additive.ofMul (c.braid x y * c.braid y x) - Additive.ofMul (c.braid y y * c.braid y y) :=
    map_sub (c.doubleBraid y) x y
  have hsub := c.polar_braid (x - y) y
  rw [h, ← polar_braid] at hsub
  simp only [QuadraticMap.polar, sub_add_cancel, ofMul_mul] at hsub ⊢
  linear_combination (norm := abel) -hsub

/-- The quadratic map of an abelian `3`-cocycle on a group: its value at `i` is the scalar
`braid i i` multiplying the self-braiding of a homogeneous object of degree `i`. -/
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

/-- The quadratic map, as a homomorphism from abelian `3`-cocycles to quadratic maps. -/
def qHom : AbelianThreeCocycle I R →* Multiplicative (QuadraticMap ℤ I (Additive Rˣ)) where
  toFun c := .ofAdd c.q
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    simp
  map_mul' c d := by
    apply Multiplicative.toAdd.injective
    ext i
    simp

/-- The homomorphism `qHom` sends an abelian `3`-cocycle to its quadratic map. -/
@[simp]
lemma qHom_apply : qHom c = .ofAdd c.q := (rfl)

/-- The trivial abelian `3`-cocycle has zero quadratic map. -/
@[simp]
lemma q_one : (1 : AbelianThreeCocycle I R).q = 0 :=
  congrArg Multiplicative.toAdd (map_one qHom)

/-- The quadratic map takes products of abelian `3`-cocycles to sums. -/
@[simp]
lemma q_mul (c d : AbelianThreeCocycle I R) : (c * d).q = c.q + d.q :=
  congrArg Multiplicative.toAdd (map_mul qHom c d)

/-- The quadratic map takes inverses of abelian `3`-cocycles to negatives. -/
@[simp]
lemma q_inv : c⁻¹.q = -c.q :=
  congrArg Multiplicative.toAdd (map_inv qHom c)

/-- The quadratic map takes quotients of abelian `3`-cocycles to differences. -/
@[simp]
lemma q_div (c d : AbelianThreeCocycle I R) : (c / d).q = c.q - d.q :=
  congrArg Multiplicative.toAdd (map_div qHom c d)

/-- The quadratic map of a pullback is the pullback of the quadratic map. -/
@[simp]
lemma q_comap {J : Type*} [AddCommGroup J] (c : AbelianThreeCocycle J R) (f : I →+ J) :
    (c.comap f).q = c.q.comp f.toIntLinearMap := by
  ext i
  simp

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
