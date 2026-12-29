/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FullTorsionDivisor
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
public import TauCeti.FieldTheory.FunctionField.TameKernel.ConstantSymbols
-- Proof-only: `C · (1/C ⊗ y) = 1 ⊗ y` in `ℤ[1/C] ⊗ M`.
import TauCeti.Algebra.Module.LocalizedModule.Away.Int
-- Proof-only: `F` is the exact constant field of `F(W)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace

/-!
# Bloch's classes in `K₂` of an elliptic curve

Let `E` be an elliptic curve over a field `F`, with origin `O`, and let `C` be a natural number such
that `E` has finitely many rational points killed by `C`. For a rational point `a` with `C a = 0`,
let `f_a` be a function with divisor `C(a) - C(O)` (`WeierstrassCurve.Affine.torsionFunction`), and
let `ρ` be a function with divisor `∑_b ((O) - (b))`, the sum being over the rational points `b`
killed by `C` (`WeierstrassCurve.Affine.blochRho`). Such a `ρ` exists when `E[C] ≅ (ℤ/C)²`; when
there is none, the definitions below take `ρ = 1`. Bloch corrects the symbol `C {ρ, f_a}` by symbols
with a constant entry to a class

`S = C {ρ, f_a} + ∑_{b ≠ O} {f_b, c_b}`

in the tame kernel of the function field, where `c_b ∈ Fˣ` is the tame value of `{ρ, f_a}` at `b`.

This class depends on the choices of `ρ` and of the `f_b`. Its image in the quotient of the tame
kernel by torsion and the image of `K₂(F)` does not, and neither does it depend on the correction:
any unramified class that differs from `C {ρ, f_a}` by symbols with a constant entry has the same
image. **Bloch's class** of `a` is `1/C` times this image. As `C {ρ, f_a}` can be corrected but
`{ρ, f_a}` in general cannot, the division by `C` happens only after the correction, in the tensor
product with `ℤ[1/C]`.

The class `S` itself, without the factor `1/C`, is the one in Bloch's address to the International
Congress; `WeierstrassCurve.Affine.nsmul_blochClass` compares the two.

## Main definitions

* `WeierstrassCurve.Affine.blochConstant`: the constants `c_b`.
* `WeierstrassCurve.Affine.blochCandidate`: the corrected symbol `C {ρ, f_a} + ∑_{b ≠ O} {f_b, c_b}`
  for the chosen functions `ρ` and `f_b`.
* `WeierstrassCurve.Affine.blochIntegralClass`: the class `S` in the tame kernel, for the chosen
  functions `ρ` and `f_b`.
* `WeierstrassCurve.Affine.blochClassLift`: `1/C ⊗ S`, in the tensor product of `ℤ[1/C]` with the
  tame kernel. It depends on the choices.
* `WeierstrassCurve.Affine.blochClass`: Bloch's class, the image of `blochClassLift` in the tensor
  product of `ℤ[1/C]` with the quotient of the tame kernel by torsion and the image of `K₂(F)`.

## Main results

* `WeierstrassCurve.Affine.tame_blochCandidate_eq_one`: the corrected symbol has tame value one at
  every place.
* `WeierstrassCurve.Affine.blochClass_eq_tmul_mk`: **Bloch's class is well defined.** It is
  `1/C ⊗ y` for every unramified `y` that differs from `C {ρ, f}` by symbols with a constant entry,
  where `ρ` and `f` are any functions with the divisors above.
* `WeierstrassCurve.Affine.nsmul_blochClass`: `C` times Bloch's class is the image of `y`.
* `WeierstrassCurve.Affine.blochClass_zero`: Bloch's class of the origin is zero.

When `K₂(F)` is torsion, for instance for a number field `F`, the quotient is by torsion only
(`TauCeti.tameKernel.constantsSupTorsion_eq_torsion`).

## References

* S. Bloch, *Algebraic K-theory and zeta functions of elliptic curves*, Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), vol. 2, 1980, p. 514.
* M. Young, *K₂ and L-series of elliptic curves over real quadratic fields*, Lemma 3.1.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry SymbolCandidate TensorProduct

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [DecidableEq F] [W.IsElliptic]
  (C : ℕ) [Fintype (AddSubgroup.torsionBy W.Point (C : ℤ))]

/-- The constant `c_b ∈ Fˣ` which is the tame value of `{ρ, f_a}` at the rational point `b`. -/
noncomputable def blochConstant (a b : AddSubgroup.torsionBy W.Point (C : ℤ)) : Fˣ :=
  (Place.exists_eq_map_algebraMap_of_degree_eq_one (W.pointEquivDegreeOnePlace b).property
    ((W.pointEquivDegreeOnePlace b).val.tameValue (W.blochRho C) (W.torsionFunction C a))).choose

variable {C} in
/-- The defining property of `blochConstant`: its image in the residue field at `b` is the tame
value of `{ρ, f_a}`. -/
theorem map_blochConstant (a b : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    Units.map (algebraMap F (W.pointEquivDegreeOnePlace b).val.ResidueField :
        F →* (W.pointEquivDegreeOnePlace b).val.ResidueField) (W.blochConstant C a b) =
      (W.pointEquivDegreeOnePlace b).val.tameValue (W.blochRho C) (W.torsionFunction C a) := by
  rw [blochConstant]
  exact (Place.exists_eq_map_algebraMap_of_degree_eq_one
    (W.pointEquivDegreeOnePlace b).property _).choose_spec.symm

open scoped Classical in
/-- **Bloch's corrected symbol** `C {ρ, f_a} + ∑_{b ≠ O} {f_b, c_b}`, with `c_b ∈ Fˣ` the tame value
of `{ρ, f_a}` at `b`, for the chosen functions `ρ = W.blochRho C` and `f_b = W.torsionFunction C b`.
It has tame value one at every place (`tame_blochCandidate_eq_one`), and it differs from
`C {ρ, f_a}` by symbols with a constant entry
(`blochIntegralClass_sub_mem_constantEntrySymbols`). -/
noncomputable def blochCandidate (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    SymbolCandidate W.FunctionField :=
  blochCorrection C (W.blochRho C) (W.torsionFunction C a)
    {b : AddSubgroup.torsionBy W.Point (C : ℤ) | b ≠ 0}
    (fun b ↦ W.torsionFunction C b) (W.blochConstant C a)

open scoped Classical in
variable {C} in
/-- The defining formula for `blochCandidate`. -/
theorem blochCandidate_def (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    W.blochCandidate C a = blochCorrection C (W.blochRho C) (W.torsionFunction C a)
      {b : AddSubgroup.torsionBy W.Point (C : ℤ) | b ≠ 0}
      (fun b ↦ W.torsionFunction C b) (W.blochConstant C a) :=
  (rfl)

variable {C}

/-- **Bloch's corrected symbol has tame value one at every place.** -/
theorem tame_blochCandidate_eq_one (a : AddSubgroup.torsionBy W.Point (C : ℤ))
    (Q : Place F W.FunctionField) : tame Q (W.blochCandidate C a) = 1 := by
  have htor (b : AddSubgroup.torsionBy W.Point (C : ℤ)) : (C : ℤ) • (b : W.Point) = 0 :=
    (natCast_zsmul _ C).trans (AddSubgroup.torsionBy.nsmul_iff.1 b.property)
  rw [blochCandidate_def]
  refine tame_blochCorrection_eq_one W.isFunctionField (O := Place.infinity W)
    (P := fun b : AddSubgroup.torsionBy W.Point (C : ℤ) ↦ (W.pointEquivDegreeOnePlace b).val)
    Place.degree_infinity (Subtype.val_injective.comp
      (W.pointEquivDegreeOnePlace.injective.comp Subtype.val_injective)).injOn
    (fun Q hQ ↦ ?_) (fun b _ ↦ principal_torsionFunction (htor b))
    (fun b _ ↦ (W.map_blochConstant a b).symm) Q
  by_contra! h
  obtain ⟨hO, h⟩ := h
  have hne (b : AddSubgroup.torsionBy W.Point (C : ℤ)) :
      Q ≠ (W.pointEquivDegreeOnePlace b).val := by
    rcases eq_or_ne b 0 with rfl | hb
    · simpa [Point.zero_def] using hO
    · exact h b (by simpa using hb)
  exact hQ.elim (fun h ↦ h (ord_blochRho_eq_zero hne))
    fun h ↦ h (ord_torsionFunction_eq_zero (hne a) hO)

variable (C) in
/-- **Bloch's integral class**: the class of `C {ρ, f_a} + ∑_{b ≠ O} {f_b, c_b}` in the tame kernel.
It depends on the choice of `ρ` and of the functions `f_b`; `mk_blochIntegralClass_eq` says that its
image modulo torsion and `K₂(F)` does not. -/
noncomputable def blochIntegralClass (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    tameKernel F W.FunctionField :=
  ⟨toK2 (W.blochCandidate C a), toK2_mem_tameKernel_iff.2 (W.tame_blochCandidate_eq_one a)⟩

/-- Bloch's integral class is the class of `blochCandidate` in `K₂` of the function field. -/
@[simp]
theorem coe_blochIntegralClass (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    (W.blochIntegralClass C a : MilnorK.degree W.FunctionField 2) = toK2 (W.blochCandidate C a) :=
  (rfl)

/-- Bloch's integral class differs from `C {ρ, f_a}` by symbols with a constant entry. -/
theorem blochIntegralClass_sub_mem_constantEntrySymbols
    (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    (W.blochIntegralClass C a : MilnorK.degree W.FunctionField 2) -
        toK2 (Finsupp.single (W.blochRho C, W.torsionFunction C a) C) ∈
      constantEntrySymbols F W.FunctionField := by
  rw [coe_blochIntegralClass, blochCandidate_def]
  exact toK2_blochCorrection_sub_mem_constantEntrySymbols ..

/-- **The image of Bloch's integral class does not depend on the choices.** Let `ρ` and `f` be any
functions with divisors `∑_b ((O) - (b))` and `C(a) - C(O)`, and let `y` be any unramified class
that differs from `C {ρ, f}` by symbols with a constant entry. Then `y` and the integral class of
`a` have the same image modulo torsion and `K₂(F)`. -/
theorem mk_blochIntegralClass_eq {a : AddSubgroup.torsionBy W.Point (C : ℤ)}
    {ρ f : W.FunctionFieldˣ}
    (hρ : Divisor.principal W.isFunctionField ρ =
      ∑ b : AddSubgroup.torsionBy W.Point (C : ℤ),
        (WeilDivisor.ofPoint (Place.infinity W) -
          WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace b).val))
    (hf : Divisor.principal W.isFunctionField f =
      (C : ℤ) • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace a).val -
        WeilDivisor.ofPoint (Place.infinity W)))
    {y : tameKernel F W.FunctionField}
    (hy : (y : MilnorK.degree W.FunctionField 2) - toK2 (Finsupp.single (ρ, f) C) ∈
      constantEntrySymbols F W.FunctionField) :
    (W.blochIntegralClass C a :
      tameKernel F W.FunctionField ⧸ tameKernel.constantsSupTorsion F W.FunctionField) = y :=
  tameKernel.mk_eq_mk_of_principal_eq W.isFunctionField W.isIntegrallyClosedIn_functionField
    ((principal_blochRho_of_principal_eq hρ).trans hρ.symm)
    ((principal_torsionFunction
      ((natCast_zsmul _ C).trans (AddSubgroup.torsionBy.nsmul_iff.1 a.property))).trans hf.symm)
    (W.blochIntegralClass_sub_mem_constantEntrySymbols a) hy

variable (C) in
/-- **The lift of Bloch's class**: `1/C` times Bloch's integral class, in the tensor product of
`ℤ[1/C]` with the tame kernel. It depends on the choice of `ρ` and of the functions `f_b`. -/
noncomputable def blochClassLift (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    Localization.Away (C : ℤ) ⊗[ℤ] tameKernel F W.FunctionField :=
  IsLocalization.Away.invSelf (C : ℤ) ⊗ₜ W.blochIntegralClass C a

/-- The defining formula for `blochClassLift`. -/
theorem blochClassLift_def (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    W.blochClassLift C a =
      IsLocalization.Away.invSelf (C : ℤ) ⊗ₜ W.blochIntegralClass C a :=
  (rfl)

/-- `C` times the lift is Bloch's integral class. -/
theorem nsmul_blochClassLift (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    C • W.blochClassLift C a = 1 ⊗ₜ W.blochIntegralClass C a := by
  rw [blochClassLift_def, ← natCast_zsmul, zsmul_invSelf_tmul]

variable (C) in
/-- **Bloch's class** of a rational point `a` killed by `C`: the image of `blochClassLift` in the
tensor product of `ℤ[1/C]` with the quotient of the tame kernel by torsion and the image of `K₂(F)`.
It is `1/C` times the class of `C {ρ, f_a}`, corrected to be unramified by symbols with a constant
entry, and it does not depend on `ρ`, `f_a` or the correction (`blochClass_eq_tmul_mk`). -/
noncomputable def blochClass (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    Localization.Away (C : ℤ) ⊗[ℤ]
      (tameKernel F W.FunctionField ⧸ tameKernel.constantsSupTorsion F W.FunctionField) :=
  (QuotientAddGroup.mk' (tameKernel.constantsSupTorsion F W.FunctionField)).toIntLinearMap.lTensor
    _ (W.blochClassLift C a)

/-- The defining formula for `blochClass`. -/
theorem blochClass_def (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    W.blochClass C a = (QuotientAddGroup.mk'
      (tameKernel.constantsSupTorsion F W.FunctionField)).toIntLinearMap.lTensor
        _ (W.blochClassLift C a) :=
  (rfl)

/-- Bloch's class is `1/C` times the image of the integral class. -/
theorem blochClass_eq_tmul_mk_blochIntegralClass (a : AddSubgroup.torsionBy W.Point (C : ℤ)) :
    W.blochClass C a = IsLocalization.Away.invSelf (C : ℤ) ⊗ₜ
      (W.blochIntegralClass C a :
        tameKernel F W.FunctionField ⧸ tameKernel.constantsSupTorsion F W.FunctionField) := by
  rw [blochClass_def, blochClassLift_def, LinearMap.lTensor_tmul]
  simp

/-- **Bloch's class is well defined.** Let `ρ` and `f` be any functions with divisors
`∑_b ((O) - (b))` and `C(a) - C(O)`, and let `y` be any unramified class that differs from
`C {ρ, f}` by symbols with a constant entry. Then Bloch's class of `a` is `1/C ⊗ y`. -/
theorem blochClass_eq_tmul_mk {a : AddSubgroup.torsionBy W.Point (C : ℤ)} {ρ f : W.FunctionFieldˣ}
    (hρ : Divisor.principal W.isFunctionField ρ =
      ∑ b : AddSubgroup.torsionBy W.Point (C : ℤ),
        (WeilDivisor.ofPoint (Place.infinity W) -
          WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace b).val))
    (hf : Divisor.principal W.isFunctionField f =
      (C : ℤ) • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace a).val -
        WeilDivisor.ofPoint (Place.infinity W)))
    {y : tameKernel F W.FunctionField}
    (hy : (y : MilnorK.degree W.FunctionField 2) - toK2 (Finsupp.single (ρ, f) C) ∈
      constantEntrySymbols F W.FunctionField) :
    W.blochClass C a = IsLocalization.Away.invSelf (C : ℤ) ⊗ₜ (y :
      tameKernel F W.FunctionField ⧸ tameKernel.constantsSupTorsion F W.FunctionField) := by
  rw [blochClass_eq_tmul_mk_blochIntegralClass, W.mk_blochIntegralClass_eq hρ hf hy]

/-- **Comparison with Bloch's normalisation**: `C` times Bloch's class of `a` is the image of any
unramified class `y` that differs from `C {ρ, f}` by symbols with a constant entry. Such a `y`,
without a factor `1/C`, is the class that Bloch attaches to `a` (Helsinki, 1978, p. 514). -/
theorem nsmul_blochClass {a : AddSubgroup.torsionBy W.Point (C : ℤ)} {ρ f : W.FunctionFieldˣ}
    (hρ : Divisor.principal W.isFunctionField ρ =
      ∑ b : AddSubgroup.torsionBy W.Point (C : ℤ),
        (WeilDivisor.ofPoint (Place.infinity W) -
          WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace b).val))
    (hf : Divisor.principal W.isFunctionField f =
      (C : ℤ) • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace a).val -
        WeilDivisor.ofPoint (Place.infinity W)))
    {y : tameKernel F W.FunctionField}
    (hy : (y : MilnorK.degree W.FunctionField 2) - toK2 (Finsupp.single (ρ, f) C) ∈
      constantEntrySymbols F W.FunctionField) :
    C • W.blochClass C a = 1 ⊗ₜ (y :
      tameKernel F W.FunctionField ⧸ tameKernel.constantsSupTorsion F W.FunctionField) := by
  rw [W.blochClass_eq_tmul_mk hρ hf hy, ← natCast_zsmul, zsmul_invSelf_tmul]

/-- Bloch's class of `a` is zero if `C {ρ, f_a}` is a combination of symbols with a constant
entry. -/
theorem blochClass_eq_zero_of_mem_constantEntrySymbols
    {a : AddSubgroup.torsionBy W.Point (C : ℤ)}
    (h : toK2 (Finsupp.single (W.blochRho C, W.torsionFunction C a) C) ∈
      constantEntrySymbols F W.FunctionField) :
    W.blochClass C a = 0 := by
  rw [blochClass_eq_tmul_mk_blochIntegralClass, tameKernel.mk_eq_mk_of_sub_mem_constantEntrySymbols
    W.isFunctionField W.isIntegrallyClosedIn_functionField (y := 0), QuotientAddGroup.mk_zero,
    TensorProduct.tmul_zero]
  simpa using add_mem (W.blochIntegralClass_sub_mem_constantEntrySymbols a) h

/-- Bloch's class of the origin is zero, since `f_O` is a constant. -/
@[simp]
theorem blochClass_zero : W.blochClass C 0 = 0 := by
  -- `f_O` has trivial divisor, so it is a constant
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq W.isFunctionField
    W.isIntegrallyClosedIn_functionField (y := W.torsionFunction C 0) (z := 1) (by
      rw [principal_torsionFunction (smul_zero _), Point.zero_def,
        coe_pointEquivDegreeOnePlace_zero, sub_self, smul_zero, Divisor.principal_one])
  have hc' : W.torsionFunction C 0 =
      Units.map (algebraMap F W.FunctionField : F →* W.FunctionField) c :=
    Units.ext (by simpa using hc)
  refine W.blochClass_eq_zero_of_mem_constantEntrySymbols ?_
  rw [ZeroMemClass.coe_zero, hc']
  exact toK2_single_map_algebraMap_right_mem_constantEntrySymbols _ c C

end WeierstrassCurve.Affine
