/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.UnitaryGenerator
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DivConj
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.ThetaFunctional
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# The scalars moving a hermitian space to a flipped space

Let `E` be a CM field with Weil data `(j, α, υ)` and `V` a hermitian space with an adelic frame of
signs `s` on `n`. For a unit `u` of `Ô` with `conj u · u = -1`, the flipped space of the negative
`V⁻` for the unit `-u` is `V` moved by the scalar `conj α / α` of `G_f(n)`
(`TauCeti.WeilData.op_flipMove_smul_eq_pairFlipSpace_neg`). For a modulus `𝔪` with unitary
generator `z = t / conj t` (`Modulus.unitaryGenerator`), the flip scalar of `𝔪` is
`(conj α / α) z⁻¹`. Neither scalar depends on the signs `s`.

## Main definitions

* `TauCeti.WeilData.flipMove`: the scalar `conj α / α` in `G_f(n)`.
* `TauCeti.WeilData.flipScalar`: the flip scalar `(conj α / α) z⁻¹` in `G_f(n)` for a modulus `𝔪`.

## Main results

* `TauCeti.WeilData.star_pairFlipScalar_neg_mul`: `conj (W.pairFlipScalar (-u)) · u = conj α / α`
  for a unit `u` of `Ô` with `conj u · u = -1`.
* `TauCeti.WeilData.op_flipMove_smul_eq_pairFlipSpace_neg`: `V` moved by `conj α / α` is the
  flipped space of `V⁻`.
* `TauCeti.WeilData.ofFinite_flipMove_mul_negEquiv`: the move `conj α / α` times `(g z⁻¹)⁻` is
  `g⁻` times the flip scalar.

## Attribution

Adapted from `New.Modulus.flipScalar` and the proof of `New.Exchange.exists_conj_modKernel_eq_swap`
in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open MulOpposite (op)
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

section Scalars

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The scalar `conj α / α` in `G_f(n)` moving a framed hermitian space `V` to the flipped space
of its negative `V⁻`. -/
def flipMove : finiteAdelicUnitaryGroup E n :=
  finiteAdelicUnitaryGroup.scalarFiniteIdeleDivConj E n (star W.α)

/-- `flipMove` is the element `scalar E n z` of `G_f(n)`, for the norm-one finite adele
`z = conj α / α`. -/
theorem flipMove_def :
    W.flipMove n = finiteAdelicUnitaryGroup.scalar E n
      (unitarySubgroupUnitsEquiv (finiteIdeleDivConj E (star W.α))) :=
  finiteAdelicUnitaryGroup.scalarFiniteIdeleDivConj_apply _

/-- The scalar matrix of `flipMove` is `conj α / α`. -/
@[simp]
theorem coe_flipMove :
    (W.flipMove n : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n (star W.α * W.α⁻¹) := by
  rw [flipMove, finiteAdelicUnitaryGroup.coe_scalarFiniteIdeleDivConj, star_star, div_eq_mul_inv]

/-- The **flip scalar** modulo `𝔪` on `n`: `conj α / α` times the inverse of the unitary generator
`t / conj t` of `𝔪`, a scalar element of `G_f(n)`. -/
def flipScalar (𝔪 : Modulus E) : finiteAdelicUnitaryGroup E n :=
  W.flipMove n * (finiteAdelicUnitaryGroup.scalar E n 𝔪.unitaryGenerator)⁻¹

/-- The flip scalar modulo `𝔪` is `flipMove` times the inverse of the scalar of the unitary
generator of `𝔪`. -/
theorem flipScalar_def (𝔪 : Modulus E) :
    W.flipScalar n 𝔪 =
      W.flipMove n * (finiteAdelicUnitaryGroup.scalar E n 𝔪.unitaryGenerator)⁻¹ :=
  (rfl)

/-- The scalar matrix of `flipScalar` is `(conj α / α) z⁻¹`, for the unitary generator `z` of `𝔪`.
-/
@[simp]
theorem coe_flipScalar (𝔪 : Modulus E) :
    (W.flipScalar n 𝔪 : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n
      (star W.α * W.α⁻¹ * (Unitary.toUnits 𝔪.unitaryGenerator)⁻¹) := by
  rw [flipScalar_def, Subgroup.coe_mul, InvMemClass.coe_inv, coe_flipMove,
    finiteAdelicUnitaryGroup.coe_scalar, ← map_inv, ← map_mul]

end Scalars

/-- For a unit `u` of `Ô` with `conj u · u = -1`, `conj (W.pairFlipScalar (-u)) · u = conj α / α`.
-/
theorem star_pairFlipScalar_neg_mul {u : (integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1) :
    star (W.pairFlipScalar (-u)) * ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) =
      ((star W.α * W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) := by
  rw [pairFlipScalar_def]
  simp only [Units.val_mul, Units.coe_star, Units.val_neg, star_mul', star_star, star_neg,
    NegMemClass.coe_neg]
  linear_combination -(star (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) *
    coe_star_mul_self_eq_neg_one hu

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- **The flipped space of a negative.** For a unit `u` of `Ô` with `conj u · u = -1`, the space
`V` moved by the scalar `conj α / α` is the flipped space of `V⁻` for the unit `-u`, with its signs
`-(-s)` read as `s`. -/
theorem op_flipMove_smul_eq_pairFlipSpace_neg {u : (integralAdeles (𝓞 E) E)ˣ}
    (hu : star u * u = -1) (V : FramedHermitianSpace E s) :
    op (adelicUnitaryGroup.ofFinite E s (W.flipMove n)) • V =
      (W.pairFlipSpace ((Units.star_neg_mul_neg u).trans hu)
        (V.neg (coe_star_mul_self_eq_neg_one hu))).castSigns (neg_neg s) := by
  refine FramedHermitianSpace.ext ?_ (Prod.ext ?_ (Units.ext ?_))
  · simp
  · simp
  · rw [FramedHermitianSpace.frame_smul_ofFinite_snd, coe_flipMove,
      GeneralLinearGroup.coe_mul_scalar, FramedHermitianSpace.frame_castSigns,
      val_frame_snd_pairFlipSpace, FramedHermitianSpace.val_frame_snd_neg, smul_smul,
      W.star_pairFlipScalar_neg_mul hu]

/-- On the space of signs `-s`, the move `conj α / α` times `g z⁻¹` moved from the space of signs
`s` is `g⁻` times the flip scalar of `𝔪`, where `z = t / conj t` is the unitary generator of
`𝔪`. -/
theorem ofFinite_flipMove_mul_negEquiv (𝔪 : Modulus E) (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.ofFinite E (-s) (W.flipMove n) * adelicUnitaryGroup.negEquiv E s
        (g * (adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.scalar E n 𝔪.unitaryGenerator))⁻¹) =
      adelicUnitaryGroup.negEquiv E s g *
        adelicUnitaryGroup.ofFinite E (-s) (W.flipScalar n 𝔪) := by
  simp only [map_mul, map_inv, adelicUnitaryGroup.negEquiv_ofFinite, flipScalar_def, flipMove_def]
  exact (adelicUnitaryGroup.commute_ofFinite_scalar _ _).left_comm _

end TauCeti.WeilData
