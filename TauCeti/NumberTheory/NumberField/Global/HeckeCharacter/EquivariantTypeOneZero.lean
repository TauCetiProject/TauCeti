/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.AbsoluteValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Exponent
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Purity
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RayPrincipal
import all TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic

/-!
# Conjugation-equivariant Hecke characters of ideal type (1,0)

For an embedding `ι` of a CM field, the principal-ideal law `φ((x)) = ι(x)` for
`x ≡ 1` modulo the conductor specifies the ideal infinity type. Equivariance means that
conjugating an ideal conjugates its value whenever both ideals are prime to the conductor.
When `K` is imaginary quadratic, these are the characters twisted in Jia's nonvanishing theorem.

The principal law alone gives the *negative* exponent at `ι` on the idelic side.
Consequently the shift is `-1/2`, giving the half-plane of convergence `Re s > 3/2`
for the primitive Euler product and the norm relation `φ(a) conj(φ(a)) = N(a)`.

## References

* H. Jia, *On L-functions of Hecke characters and anticyclotomic towers*,
  arXiv:2412.05867v1, Property 1, pp. 3–4.
-/

public section

open NumberField TauCeti.NumberField.IsCMField
open scoped nonZeroDivisors ComplexConjugate

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : K →+* ℂ} {φ : HeckeCharacter K}

open scoped Classical in
/-- The ideal law `φ((x)) = ι(x)` on the ray is equivalent
to idelic exponent `-1` at `ι` and zero at every other embedding. -/
theorem infinityType_eq_neg_single_iff :
    φ.infinityType = AlgebraicInfinityType.toContinuous (-Pi.single ι 1) ↔
      ∀ (x : Kˣ) (hx : IsCongrOne φ.conductorModulus x),
        (φ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
          ℂ) = ι x := by
  rw [infinityType_eq_toContinuous_iff_idealCharacter]
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [AlgebraicInfinityType.embeddingCharacter_neg, inv_apply, inv_inv]
  rw [← Units.val_inj, AlgebraicInfinityType.embeddingCharacter, Pi.single_comp_equiv,
    algebraicCharacter_single, pow_apply, zpow_one]
  simp

open scoped Classical in
/-- For idelic exponent `-1` at one complex embedding and zero elsewhere, the shift is `-1/2`
in the normalization by the idele class norm. -/
theorem shift_eq_of_infinityType_eq_neg_single [IsTotallyComplex K]
    (h : φ.infinityType = AlgebraicInfinityType.toContinuous (-Pi.single ι 1)) :
    φ.shift = -(1 / 2) := by
  have hne : ComplexEmbedding.conjugate ι ≠ ι :=
    ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal ι)
  have hs := intCast_add_intCast_conjugate_eq_two_mul_shift (χ := φ) (n := -Pi.single ι 1)
    (by rw [h]) (by rw [h]) ι
  simp [Pi.single_eq_of_ne hne] at hs
  linarith

variable [IsCMField K]

/-- A conjugation-equivariant Hecke character of ideal type `(1,0)` for `ι`.
The two ideal values in the conjugation law are taken on their common domain. -/
structure IsEquivariantTypeOneZero (ι : K →+* ℂ) (φ : HeckeCharacter K) : Prop where
  /-- Principal ray ideals evaluate by the specified embedding. -/
  idealCharacter_apply_toPrincipalIdeal (x : Kˣ) (hx : IsCongrOne φ.conductorModulus x) :
    (φ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ : ℂ) =
      ι x
  /-- The ideal character commutes with complex conjugation. -/
  idealCharacter_eq_conj {a b : idealsPrimeTo φ.conductorModulus}
      (hab : (b.val : FractionalIdeal (𝓞 K)⁰ K) = conjugateFractionalIdeal K a.val) :
    (φ.idealCharacter b : ℂ) = conj (φ.idealCharacter a : ℂ)

/-- The principal-ideal and conjugation laws defining equivariant characters of type `(1,0)`. -/
theorem isEquivariantTypeOneZero_iff :
    IsEquivariantTypeOneZero ι φ ↔
      (∀ (x : Kˣ) (hx : IsCongrOne φ.conductorModulus x),
        (φ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
          ℂ) = ι x) ∧
      ∀ a b : idealsPrimeTo φ.conductorModulus,
        (b.val : FractionalIdeal (𝓞 K)⁰ K) = conjugateFractionalIdeal K a.val →
          (φ.idealCharacter b : ℂ) = conj (φ.idealCharacter a : ℂ) :=
  ⟨fun h ↦ ⟨h.idealCharacter_apply_toPrincipalIdeal, fun _ _ ↦ h.idealCharacter_eq_conj⟩,
    fun h ↦ ⟨h.1, fun {_ _} ↦ h.2 _ _⟩⟩

namespace IsEquivariantTypeOneZero

open scoped Classical in
/-- The idelic infinity type has a single exponent `-1` at the chosen embedding. -/
theorem infinityType_eq (h : IsEquivariantTypeOneZero ι φ) :
    φ.infinityType = AlgebraicInfinityType.toContinuous (-Pi.single ι 1) :=
  infinityType_eq_neg_single_iff.mpr h.idealCharacter_apply_toPrincipalIdeal

/-- The shift of an equivariant character of ideal type `(1,0)` is `-1/2`. -/
theorem shift_eq (h : IsEquivariantTypeOneZero ι φ) : φ.shift = -(1 / 2) :=
  shift_eq_of_infinityType_eq_neg_single h.infinityType_eq

/-- The absolute value of an ideal value is the square root of the absolute ideal norm. -/
theorem norm_idealCharacter (h : IsEquivariantTypeOneZero ι φ)
    (a : idealsPrimeTo φ.conductorModulus) :
    ‖(φ.idealCharacter a : ℂ)‖ =
      Real.sqrt (FractionalIdeal.absNorm (a.val : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
  norm_idealCharacter_of_shift_eq_neg_half h.shift_eq a

/-- An ideal value times its complex conjugate is the absolute ideal norm. -/
theorem idealCharacter_mul_conj (h : IsEquivariantTypeOneZero ι φ)
    (a : idealsPrimeTo φ.conductorModulus) :
    (φ.idealCharacter a : ℂ) * conj (φ.idealCharacter a : ℂ) =
      (FractionalIdeal.absNorm (a.val : FractionalIdeal (𝓞 K)⁰ K) : ℂ) :=
  idealCharacter_mul_conj_of_shift_eq_neg_half h.shift_eq a

/-- Equivariant characters of ideal type `(1,0)` are algebraic. -/
theorem isAlgebraic (h : IsEquivariantTypeOneZero ι φ) : φ.IsAlgebraic := by
  classical
  exact isAlgebraic_iff.mpr ⟨-Pi.single ι 1, 0, by rw [map_zero, add_zero, h.infinityType_eq]⟩

open scoped Classical in
/-- In the ideal convention the exponent is `+1` at `ι`. -/
theorem idealInfinityType_eq (h : IsEquivariantTypeOneZero ι φ) :
    φ.idealInfinityType h.isAlgebraic = Pi.single ι 1 := by
  rw [idealInfinityType_eq_iff, h.infinityType_eq]
  exact AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mpr rfl

end IsEquivariantTypeOneZero

open scoped Classical in
/-- With the prescribed idelic type, equivariance is equivalent to the ideal character
taking the value `N(a)` on `a * ā` whenever both factors are prime to the conductor.
In an imaginary quadratic field this reduces the conjugation test to rational principal
ideals. -/
theorem isEquivariantTypeOneZero_iff_idealCharacter_mul :
    IsEquivariantTypeOneZero ι φ ↔
      φ.infinityType = AlgebraicInfinityType.toContinuous (-Pi.single ι 1) ∧
      ∀ a b : idealsPrimeTo φ.conductorModulus,
        (b.val : FractionalIdeal (𝓞 K)⁰ K) = conjugateFractionalIdeal K a.val →
          (φ.idealCharacter (a * b) : ℂ) =
            (FractionalIdeal.absNorm (a.val : FractionalIdeal (𝓞 K)⁰ K) : ℂ) := by
  rw [isEquivariantTypeOneZero_iff, ← infinityType_eq_neg_single_iff]
  refine and_congr_right fun ht ↦ ?_
  have hs := shift_eq_of_infinityType_eq_neg_single ht
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [map_mul, Units.val_mul, ← idealCharacter_mul_conj_of_shift_eq_neg_half hs a,
    mul_right_inj' (φ.idealCharacter a).ne_zero]

end TauCeti.GlobalNumberFields.HeckeCharacter
