/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic

/-!
# F-symbols of a 3-cocycle

Let `M` be a finite monoid and `ω` a normalized `3`-cocycle on `M` with values in the units of a
commutative semiring `R`, for the trivial action (`TauCeti.GradedObject.TwistingCocycle`, indexed
by `Additive M`). The group fusion rules `N_{gh}^l = [g * h = l]` have the F-symbols
`F^{ghl}_{ghl} = ω(g, h, l)⁻¹` (`TauCeti.FSymbols.ofTwistingCocycle`). The pentagon equation is the
cocycle identity, and the triangle equation is the normalization in the middle variable. For
`ω = 1` these are the F-symbols `TauCeti.FSymbols.ofMul` with all entries `1`.

A normalized `2`-cochain `u` relating two cocycles
(`TauCeti.GradedObject.TwistingCocycle.Gauge`) gives the normalized gauge acting on the fusion
space of `g, h, l` by `u(g, h)⁻¹`, and this gauge carries the F-symbols of the first cocycle to
those of the second (`TauCeti.FSymbols.gaugeOfCochain_smul_ofTwistingCocycle`). So cohomologous
cocycles have gauge equivalent F-symbols.

## Main definitions

* `TauCeti.FSymbols.ofTwistingCocycle`: the F-symbols of a normalized `3`-cocycle.
* `TauCeti.FSymbols.gaugeOfCochain`: the normalized gauge of a normalized `2`-cochain.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), Example 2.3.8 and Proposition 2.6.1.
-/

public section

namespace TauCeti.FSymbols

open GradedObject

universe u v

variable {M : Type u} [Monoid M] [Fintype M] [DecidableEq M] {R : Type v} [CommSemiring R]

/-- The **F-symbols of a normalized 3-cocycle** `ω` on a finite monoid with values in the units of
`R`: for the group fusion rules, the only entry of `F^{ghl}_{ghl}` is `ω(g, h, l)⁻¹`. -/
def ofTwistingCocycle (c : TwistingCocycle (Additive M) R) : FSymbols R (FusionRules.ofMul M) where
  F g h l _ := Matrix.of fun _ _ ↦ ((c.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹ : Rˣ)
  Finv g h l _ := Matrix.of fun _ _ ↦ (c.ω (.ofMul g) (.ofMul h) (.ofMul l) : R)
  F_mul_Finv a b c d := by
    ext ⟨e, i, j⟩ y
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    obtain rfl := FusionRules.mul_eq_of_ofMul j
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      FusionRules.sum_sum_ofMul]
    simp [Matrix.one_apply, Subsingleton.elim _ y, mul_assoc]
  Finv_mul_F a b c d := by
    ext ⟨f, k, l⟩ y
    obtain rfl := FusionRules.mul_eq_of_ofMul k
    obtain rfl := FusionRules.mul_eq_of_ofMul l
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      FusionRules.sum_sum_ofMul]
    simp [Matrix.one_apply, Subsingleton.elim _ y, mul_assoc]
  pentagon A B C D E := by
    rw [PreFSymbols.pentagonAt_iff]
    intro p q r s i₁ i₂ i₃ k m n
    obtain rfl := FusionRules.mul_eq_of_ofMul i₁
    obtain rfl := FusionRules.mul_eq_of_ofMul i₂
    obtain rfl := FusionRules.mul_eq_of_ofMul i₃
    obtain rfl := FusionRules.mul_eq_of_ofMul k
    obtain rfl := FusionRules.mul_eq_of_ofMul m
    have h := congrArg (fun x : Rˣ ↦ ((x⁻¹ : Rˣ) : R)) (c.cocycle (.ofMul A) (.ofMul B) (.ofMul C)
      (.ofMul D))
    simp only [mul_inv, Units.val_mul] at h
    rw [FusionRules.sum_sum_ofMul]
    simp only [Matrix.of_apply, ofMul_mul, h]
    simp [FusionRules.ofMul_N, mul_assoc, mul_comm]
  triangle _ _ _ j l := by simp [Subsingleton.elim j l]

/-- The entry of the F-matrix `F^{ghl}_d` of a cocycle is `ω(g, h, l)⁻¹`. -/
@[simp]
theorem ofTwistingCocycle_F (c : TwistingCocycle (Additive M) R) {g h l d : M}
    (x : (FusionRules.ofMul M).Left g h l d) (y : (FusionRules.ofMul M).Right g h l d) :
    (ofTwistingCocycle c).F g h l d x y =
      ((c.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹ : Rˣ) := (rfl)

/-- The entry of the inverse F-matrix of a cocycle is `ω(g, h, l)`. -/
@[simp]
theorem ofTwistingCocycle_Finv (c : TwistingCocycle (Additive M) R) {g h l d : M}
    (y : (FusionRules.ofMul M).Right g h l d) (x : (FusionRules.ofMul M).Left g h l d) :
    (ofTwistingCocycle c).Finv g h l d y x = c.ω (.ofMul g) (.ofMul h) (.ofMul l) := (rfl)

/-- The trivial cocycle gives the F-symbols with all entries `1`. -/
@[simp]
theorem ofTwistingCocycle_one :
    ofTwistingCocycle (1 : TwistingCocycle (Additive M) R) = ofMul R M := by
  ext g h l d x y
  simp

variable {c d : TwistingCocycle (Additive M) R}

omit [Fintype M] in
/-- The normalized gauge of a normalized `2`-cochain `u` relating two cocycles: it multiplies the
fusion space of `g, h, l` by `u(g, h)⁻¹`. -/
def gaugeOfCochain (u : TwistingCocycle.Gauge c d) : (FusionRules.ofMul M).gaugeGroup R :=
  ⟨fun g h l ↦ Matrix.GeneralLinearGroup.scalar (Fin ((FusionRules.ofMul M).N g h l))
    (u.u (.ofMul g) (.ofMul h))⁻¹, (FusionRules.mem_gaugeGroup _).mpr fun a ↦ by simp⟩

omit [Fintype M] in
/-- The matrices of the gauge of a `2`-cochain are scalar matrices. -/
@[simp]
theorem gaugeOfCochain_val_apply (u : TwistingCocycle.Gauge c d) (g h l : M) :
    (gaugeOfCochain u).val g h l =
      Matrix.GeneralLinearGroup.scalar (Fin ((FusionRules.ofMul M).N g h l))
        (u.u (.ofMul g) (.ofMul h))⁻¹ := (rfl)

/-- **Cohomologous cocycles have gauge equivalent F-symbols**: a normalized `2`-cochain relating
`c` to `d` gives a gauge carrying the F-symbols of `c` to those of `d`. -/
theorem gaugeOfCochain_smul_ofTwistingCocycle (u : TwistingCocycle.Gauge c d) :
    gaugeOfCochain u • ofTwistingCocycle c = ofTwistingCocycle d := by
  ext g h l t ⟨e, i, j⟩ ⟨f, k, m⟩
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  obtain rfl := FusionRules.mul_eq_of_ofMul j
  obtain rfl := FusionRules.mul_eq_of_ofMul k
  have hu : (u.u (.ofMul g) (.ofMul h))⁻¹ * (u.u (.ofMul (g * h)) (.ofMul l))⁻¹ *
      (c.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹ * u.u (.ofMul h) (.ofMul l) *
        u.u (.ofMul g) (.ofMul (h * l)) = (d.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ofMul_mul, ofMul_mul, u.coherence, mul_assoc, mul_assoc, mul_inv,
      inv_mul_cancel_right]
  rw [FusionRules.gaugeGroup.smul_fSymbols_F, FusionRules.gaugeGroup.change_apply,
    Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ m, Fintype.sum_subsingleton _ i,
    Fintype.sum_subsingleton _ j, ofTwistingCocycle_F, ofTwistingCocycle_F, ← hu]
  simp only [gaugeOfCochain_val_apply, Units.inv_eq_val_inv, ← map_inv, inv_inv,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Units.val_mul]

end TauCeti.FSymbols
