/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.KummerCharacter
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisorPullback
-- Proof-only: the divisors `n(T) - n(O)` and `(P + Q) - (P) - (Q) + (O)` are principal.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
-- Proof-only: `F` is integrally closed in `F(W)`, so functions with equal divisors differ by a
-- constant.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
-- Proof-only: the functions fixed by the `N`-torsion translations are the pullbacks along `[N]`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
-- Proof-only: `τ_P^*` moves the place of `Q` to that of `Q - P`, and `div (τ_P^* g) = τ_P • div g`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism

/-!
# The Weil pairing

Let `W` be an elliptic curve over a separably closed field `F` and `N` a positive integer
invertible in `F`. For `T ∈ E[N]` the divisor `[N]^* (T) - [N]^* (O)` is principal
(`TauCeti.Isogeny.exists_principal_eq_weilPairingDivisor`); let `g_T` be a function
with that divisor. Its `N`-th power has divisor `[N]^* (N (T) - N (O))`, the pullback of a principal
divisor, so `g_T ^ N` is itself a pullback along `[N]`. The translations by the `N`-torsion fix
every pullback, so they move `g_T` by `N`-th roots of unity, and these are constants: the Kummer
character of `g_T` (`TauCeti.Isogeny.kummerCharacter`). The **Weil pairing** is

    e_N(S, T) = τ_S g_T / g_T,

independent of the choice of `g_T`, since two choices differ by a constant. It is additive in `S`
because the Kummer character is a homomorphism, and additive in `T` because
`g_{T₁} g_{T₂} [N]^* h`, with `h` a function of divisor `(T₁ + T₂) - (T₁) - (T₂) + (O)`, is a choice
of `g_{T₁ + T₂}` and the Kummer character of the pullback `[N]^* h` is trivial. It is
nondegenerate in `T`: if `e_N(·, T)` is trivial then `g_T` is fixed by the `N`-torsion
translations, hence a pullback `[N]^* h`, and `div h = (T) - (O)` forces `T = O`.

It is alternating: `e_N(T, T) = 1`. Together with bilinearity, this gives skew-symmetry and,
using nondegeneracy in `T`, nondegeneracy in `S`. Thus distinct points `S ∈ E[N]` give
distinct characters `T ↦ e_N(S, T)`.
In `TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity`,
`WeierstrassCurve.weilPairing_apply_surjective_iff` shows that the character `e_N(S, ·)` is onto
`μ_N` exactly when `S` has order `N`.

This is the construction of Silverman III.8.1, with the proofs of its parts (a)–(c). It is a
divisor construction, and its inputs are the divisor calculus of the function field and the fibre
of `[N]`; it does not use Weil reciprocity, which the alternative construction through evaluation
of functions on divisors requires.

## Main definitions

* `TauCeti.Isogeny.weilPairing`: the pairing `E[N] →+ E[N] →+ μ_N`, additive in both variables.

## Main results

* `TauCeti.Isogeny.algebraMap_weilPairing`: `e_N(S, T) = τ_S g / g` for every `g` with divisor
  `[N]^* (T) - [N]^* (O)`.
* `TauCeti.Isogeny.weilPairing_mul_eq_of_valuation_sub_lt_one`: `e_N(S, T) = g(P + S) / g(P)`, in
  terms of the values of such a `g` at two points.
* `TauCeti.Isogeny.weilPairing_eq_zero_iff`: `e_N(S, T) = 1` exactly when translation by `S` fixes
  a function with divisor `[N]^* (T) - [N]^* (O)`.
* `TauCeti.Isogeny.eq_zero_of_forall_weilPairing_eq_zero`: the pairing is nondegenerate in its
  second variable.
* `TauCeti.Isogeny.weilPairing_self` and `TauCeti.Isogeny.neg_weilPairing`: the pairing is
  alternating, hence skew-symmetric.
* `TauCeti.Isogeny.weilPairing_nondegenerate`: the pairing is nondegenerate in
  its first variable.
* `WeierstrassCurve.weilPairing_injective`: the character `e_N(S, ·)` determines `S`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain

namespace TauCeti.Isogeny

open AlgebraicGeometry

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]

attribute [local instance] isIntegrallyClosedIn_functionField

/-- **A function with divisor `[n]^* (T) - [n]^* (O)` has its `n`-th power pulled back along
`[n]`**, at an `n`-torsion point `T`: that power has divisor `[n]^* (n (T) - n (O))`, the pullback
of a principal divisor. -/
theorem zpow_mem_fieldRange_mulByIntIsogeny {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    {T : W.toAffine.Point} (hT : n • T = 0) {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hn T) :
    (g : W.toAffine.FunctionField) ^ n ∈
      (mulByIntIsogeny W (hn)).fieldPullback.fieldRange := by
  let _ := (mulByIntIsogeny W (hn)).fieldPullback.toAlgebra
  obtain ⟨f, hf⟩ := W.toAffine.exists_principal_eq_zsmul_ofPoint_sub_infinity hT
  have hdiv : Divisor.principal W.toAffine.isFunctionField (g ^ n) =
      Divisor.principal W.toAffine.isFunctionField
        (Units.map (algebraMap W.toAffine.FunctionField W.toAffine.FunctionField : _ →* _) f) := by
    rw [← divisorPullback_principal _ (fun _ ↦ rfl), hf, map_zsmul, map_sub,
      ← weilPairingDivisor_def W hn T, ← hg, Divisor.principal_zpow]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq _
    (isIntegrallyClosedIn_functionField W.toAffine) hdiv
  rw [← Units.val_zpow_eq_zpow_val, hc]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) ⟨f, rfl⟩

-- The divisor of `∏_{i < m} τ_{i R₀}^* g` is the sum of the divisors of the translates.
private theorem principal_prod_translation (R₀ : W.toAffine.Point) (g : W.toAffine.FunctionFieldˣ)
    (m : ℕ) :
    Divisor.principal W.toAffine.isFunctionField (∏ i ∈ Finset.range m,
        Units.map (translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) :
          W.toAffine.FunctionField →* W.toAffine.FunctionField) g) =
      ∑ i ∈ Finset.range m, translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) •
        Divisor.principal W.toAffine.isFunctionField g := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, Divisor.principal_mul, ih,
      Divisor.principal_smul]

section Pairing

variable [IsSepClosed F] (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)

-- The invertibility of `N` in the form the `[n]` API takes it, `n` being an integer there.
omit [DecidableEq F] [IsSepClosed F] [NeZero N] in
include hN in
private theorem intCast_natCast_ne_zero : ((N : ℤ) : F) ≠ 0 := by
  rwa [Int.cast_natCast]

omit [DecidableEq F] [W.IsElliptic] [IsSepClosed F] [NeZero N] in
include hN in
private theorem psiFunctionField_natCast_ne_zero : psiFunctionField W (N : ℤ) ≠ 0 :=
  psiFunctionField_ne_zero W (intCast_natCast_ne_zero N hN)

-- `E[N]` inside `ker [N]`, through the identification of the points of `W` and of `W⁄F`.
private noncomputable def torsionToKer :
    Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).ker :=
  AddMonoidHom.codRestrict (((Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom).comp
    (Submodule.subtype _).toAddMonoidHom) _ fun S ↦ by
      rw [mem_ker_mulByIntIsogeny_iff]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
        LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype]
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp S.property, map_zero]

omit [NeZero N] in
-- A function `g_T` with divisor `[N]^* (T) - [N]^* (O)`, the stable term that `weilPairingAux`
-- chooses from.
private theorem exists_principal_eq_weilPairingDivisor_torsion
    (T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    ∃ g : W.toAffine.FunctionFieldˣ, Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) T :=
  exists_principal_eq_weilPairingDivisor W (intCast_natCast_ne_zero N hN)
    ((Submodule.mem_torsionBy_iff _ _).mp T.property)

omit [IsSepClosed F] [NeZero N] in
-- The `N`-th power of `g_T` is a pullback along `[N]`.
private theorem pow_mem_fieldRange_of_principal_eq_weilPairingDivisor
    {T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)} {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) T) :
    (g : W.toAffine.FunctionField) ^ N ∈
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.fieldRange := by
  have := zpow_mem_fieldRange_mulByIntIsogeny W _
    ((Submodule.mem_torsionBy_iff _ _).mp T.property) hg
  rwa [zpow_natCast] at this

-- `S ↦ e_N(S, T)`, through a chosen function `g_T`.
private noncomputable def weilPairingAux (T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+ Additive (rootsOfUnity N F) :=
  MonoidHom.toAdditiveRight
    (((mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).kummerCharacter N
    (exists_principal_eq_weilPairingDivisor_torsion W N hN T).choose
    (pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN
      (exists_principal_eq_weilPairingDivisor_torsion W N hN T).choose_spec)).comp
      (AddMonoidHom.toMultiplicative (torsionToKer W N hN)))

-- The choice of `g_T` does not matter.
private theorem weilPairingAux_eq {T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) T) :
    weilPairingAux W N hN T = MonoidHom.toAdditiveRight
      (((mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).kummerCharacter N g
      (pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg)).comp
        (AddMonoidHom.toMultiplicative (torsionToKer W N hN))) := by
  rw [weilPairingAux, kummerCharacter_eq_of_principal_eq _
    ((exists_principal_eq_weilPairingDivisor_torsion W N hN T).choose_spec.trans hg.symm)]

-- Additivity in `T`: `g_{T₁} g_{T₂} [N]^* h` is a choice of `g_{T₁ + T₂}`, for `h` a function of
-- divisor `(T₁ + T₂) - (T₁) - (T₂) + (O)`, and the Kummer character of `[N]^* h` is trivial.
private theorem weilPairingAux_add (T₁ T₂ : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairingAux W N hN (T₁ + T₂) = weilPairingAux W N hN T₁ + weilPairingAux W N hN T₂ := by
  let _ := (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.toAlgebra
  obtain ⟨h, hh⟩ := W.toAffine.exists_principal_eq_ofPoint_add_sub (T₁ : W.toAffine.Point) T₂
  have hg₁ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₁).choose_spec
  have hg₂ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₂).choose_spec
  set g₁ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₁).choose
  set g₂ := (exists_principal_eq_weilPairingDivisor_torsion W N hN T₂).choose
  let h' := Units.map (algebraMap W.toAffine.FunctionField W.toAffine.FunctionField :
    W.toAffine.FunctionField →* W.toAffine.FunctionField) h
  have hh' : Divisor.principal W.toAffine.isFunctionField h' =
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).divisorPullback (fun _ ↦ rfl)
        (Divisor.principal W.toAffine.isFunctionField h) :=
    (divisorPullback_principal _ (fun _ ↦ rfl) h).symm
  have hprod : Divisor.principal W.toAffine.isFunctionField (g₁ * g₂ * h') =
      weilPairingDivisor W (psiFunctionField_natCast_ne_zero W N hN) (T₁ + T₂ :) := by
    rw [Divisor.principal_mul, Divisor.principal_mul, hg₁, hg₂, hh', hh, weilPairingDivisor_def,
      weilPairingDivisor_def, weilPairingDivisor_def]
    simp only [map_sub, Submodule.coe_add]
    abel
  have hp₁ := pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg₁
  have hp₂ := pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg₂
  have hmem : (h' : W.toAffine.FunctionField) ∈
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.fieldRange :=
    ⟨h, rfl⟩
  have hp₁₂ : ((g₁ * g₂ : W.toAffine.FunctionFieldˣ) : W.toAffine.FunctionField) ^ N ∈
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.fieldRange := by
    rw [Units.val_mul, mul_pow]
    exact mul_mem hp₁ hp₂
  rw [weilPairingAux_eq W N hN hprod, weilPairingAux, weilPairingAux,
    kummerCharacter_mul hp₁₂ (pow_mem hmem N), kummerCharacter_mul hp₁ hp₂,
    kummerCharacter_eq_one_of_mem_fieldRange hmem, mul_one, MonoidHom.mul_comp]
  exact AddMonoidHom.ext fun _ ↦ ofMul_mul _ _

/-- **The Weil pairing** `e_N(S, T) = τ_S g_T / g_T` (Silverman III.8.1), over a separably closed
field in which `N` is invertible, additive in both variables. -/
noncomputable def weilPairing :
    Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+
      Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) →+ Additive (rootsOfUnity N F) :=
  (AddMonoidHom.mk' (weilPairingAux W N hN) (weilPairingAux_add W N hN)).flip

/-- **The value of the Weil pairing**: `e_N(S, T) = τ_S g / g` for every function `g` with divisor
`[N]^* (T) - [N]^* (O)`. -/
theorem algebraMap_weilPairing {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    algebraMap F W.toAffine.FunctionField ((weilPairing W N hN S T).toMul : Fˣ) =
      translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S) g / g := by
  rw [weilPairing, AddMonoidHom.flip_apply, AddMonoidHom.mk'_apply, weilPairingAux_eq W N hN hg]
  exact algebraMap_kummerCharacter
    (pow_mem_fieldRange_of_principal_eq_weilPairingDivisor W N hN hg)
    (Multiplicative.ofAdd (torsionToKer W N hN S))

/-- **The Weil pairing as a ratio of values** `e_N(S, T) = g(P + S) / g(P)`: let `g` be a function
with divisor `[N]^* (T) - [N]^* (O)` that takes the finite values `c` at a point `P` and `c'` at
`P + S`. Then `e_N(S, T) c = c'`. -/
theorem weilPairing_mul_eq_of_valuation_sub_lt_one
    {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T)
    {P : W.toAffine.Point} {c c' : F}
    (hc : (pointEquivDegreeOnePlace W.toAffine P).val.valuation
      (g - algebraMap F W.toAffine.FunctionField c) < 1)
    (hc' : (pointEquivDegreeOnePlace W.toAffine (P + S)).val.valuation
      (g - algebraMap F W.toAffine.FunctionField c') < 1) :
    (((weilPairing W N hN S T).toMul : Fˣ) : F) * c = c' := by
  set e := (((weilPairing W N hN S T).toMul : Fˣ) : F)
  have he : algebraMap F W.toAffine.FunctionField e * g =
      translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S) g := by
    rw [algebraMap_weilPairing W N hN hg, div_mul_cancel₀ _ g.ne_zero]
  -- `τ_S g` takes at `P` the value of `g` at `P + S`, and also `e_N(S, T)` times that at `P`
  refine (pointEquivDegreeOnePlace W.toAffine P).val.eq_of_valuation_sub_lt_one
    (f := translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S) g) ?_ ?_
  · rw [← he, map_mul, ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ e)).trans_lt
      hc
  · rwa [← add_sub_cancel_right P (S : W.toAffine.Point),
      ← translation_smul_pointEquivDegreeOnePlace,
      ← (translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S)).commutes c', ← map_sub,
      Place.valuation_smul_apply]

/-- **The vanishing criterion for the Weil pairing**: `e_N(S, T) = 1` exactly when translation by
`S` fixes a function `g` with divisor `[N]^* (T) - [N]^* (O)`. -/
theorem weilPairing_eq_zero_iff {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    weilPairing W N hN S T = 0 ↔
      translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S) g = g := by
  rw [← div_eq_one_iff_eq g.ne_zero, ← algebraMap_weilPairing W N hN hg,
    (algebraMap F W.toAffine.FunctionField).injective.eq_iff' (map_one _), Units.val_eq_one,
    OneMemClass.coe_eq_one, toMul_eq_one]

/-- **The Weil pairing is nondegenerate in its second variable**: if `e_N(S, T) = 1` for every
`S`, then `T = O`. -/
theorem eq_zero_of_forall_weilPairing_eq_zero
    {T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)} (hT : ∀ S, weilPairing W N hN S T = 0) :
    T = 0 := by
  let _ := (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)).fieldPullback.toAlgebra
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor_torsion W N hN T
  -- `g` is fixed by the `N`-torsion translations, hence a pullback `[N]^* h`
  obtain ⟨h, hh⟩ := AlgHom.mem_fieldRange.mp
    ((mem_fieldRange_mulByIntIsogeny_iff W.toAffine (intCast_natCast_ne_zero N hN)).mpr
      fun P hP ↦ by
        -- `P` is the image of an `N`-torsion point `S` of `W`
        let S : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) :=
          ⟨(Point.equivBaseChangeSelf W.toAffine).symm P, (Submodule.mem_torsionBy_iff _ _).mpr
            (by rw [← map_zsmul, hP, map_zero])⟩
        simpa [S] using (weilPairing_eq_zero_iff W N hN (S := S) hg).mp (hT S))
  have h0 : h ≠ 0 := by
    rintro rfl
    exact g.ne_zero (by rw [← hh, map_zero])
  -- `div g` is the pullback of `div h`, so `div h = (T) - (O)`
  have hdiv : Divisor.principal W.toAffine.isFunctionField (Units.mk0 h h0) =
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).val -
        WeilDivisor.ofPoint (Place.infinity W.toAffine) := by
    refine divisorPullback_injective
      (mulByIntIsogeny W (psiFunctionField_natCast_ne_zero W N hN)) (fun _ ↦ rfl) ?_
    rw [divisorPullback_principal, map_sub, ← weilPairingDivisor_def W _ T, ← hg]
    congr 1
    exact Units.ext hh
  have hσ := W.toAffine.divisorSum_eq_zero_iff
    (D := ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree T 0⟩)
  rw [divisorSum_ofPoint_sub_ofPoint, sub_zero] at hσ
  refine Subtype.ext (hσ.mpr ⟨Units.mk0 h h0, ?_⟩)
  rw [hdiv]
  exact congrArg (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine T).val -
    WeilDivisor.ofPoint ·) (coe_pointEquivDegreeOnePlace_zero _).symm

omit [NeZero N] in
include hN in
-- With `N • R₀ = T` and `div g = [N]^* (T) - [N]^* (O)`, the divisors of the translates
-- `τ_{i R₀}^* g`, for `i < N`, sum to zero: the divisor of `τ_{i R₀}^* g` is `a i - a (i + 1)`
-- with `a i = ∑_{N • S = O} (R₀ + S - i R₀)`, and `a N = a 0` because `S ↦ S - T` permutes the
-- `N`-torsion.
private theorem sum_translation_smul_principal_eq_zero {T R₀ : W.toAffine.Point}
    (hT : (N : ℤ) • T = 0) (hR₀ : (N : ℤ) • R₀ = T) {g : W.toAffine.FunctionFieldˣ}
    {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    ∑ i ∈ Finset.range N, translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) •
      Divisor.principal W.toAffine.isFunctionField g = 0 := by
  have hchar := intCast_natCast_ne_zero N hN
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset with hs₀
  let a : ℕ → Divisor F W.toAffine.FunctionField := fun i ↦
    ∑ S ∈ s₀, WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine (R₀ + S - i • R₀)).val
  have ha : ∀ i, translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) •
      Divisor.principal W.toAffine.isFunctionField g = a i - a (i + 1) := by
    intro i
    rw [hg, weilPairingDivisor_eq_sum W hchar hR₀, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_sub, WeilDivisor.smul_ofPoint, WeilDivisor.smul_ofPoint,
      translation_smul_pointEquivDegreeOnePlace, translation_smul_pointEquivDegreeOnePlace,
      succ_nsmul,
      -- Put the translated point in the form used by the next term of the telescoping sum.
      show R₀ + S - (i • R₀ + R₀) = S - i • R₀ by abel]
  have hNR₀ : N • R₀ = T := by rw [← natCast_zsmul, hR₀]
  have haN : a N = a 0 := by
    simp only [a, zero_smul, sub_zero, hNR₀]
    refine Finset.sum_nbij' (· - T) (· + T) (fun S hS ↦ ?_) (fun S hS ↦ ?_)
      (fun S _ ↦ sub_add_cancel S T) (fun S _ ↦ add_sub_cancel_right S T)
      (fun S _ ↦ by rw [add_sub_assoc])
    · rw [hs₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS ⊢
      rw [smul_sub, hS, hT, sub_zero]
    · rw [hs₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS ⊢
      rw [smul_add, hS, hT, add_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ ha i, Finset.sum_range_sub', haN, sub_self]

omit [NeZero N] in
include hN in
-- Translation by an `N`-torsion point `T` fixes a function `g` with divisor
-- `[N]^* (T) - [N]^* (O)`. With `N • R₀ = T`, the product `∏_{i < N} τ_{i R₀}^* g` has divisor
-- zero, so it is a constant, and `τ_{R₀}^*` fixes it; since `τ_{R₀}^*` moves each factor
-- `τ_{i R₀}^* g` to the next, this gives `τ_{N R₀}^* g = g`.
private theorem translation_apply_eq_self_of_principal_eq_weilPairingDivisor {T : W.toAffine.Point}
    (hT : (N : ℤ) • T = 0) {g : W.toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    translation W.toAffine (Point.equivBaseChangeSelf W.toAffine T) g = g := by
  obtain ⟨R₀, hR₀⟩ :=
    W.toAffine.exists_point_zsmul_eq_of_zsmul_eq_zero (intCast_natCast_ne_zero N hN) hT
  -- `h i = τ_{i R₀}^* g`
  let h : ℕ → W.toAffine.FunctionField := fun i ↦
    translation W.toAffine (Point.equivBaseChangeSelf W.toAffine (i • R₀)) g
  -- the product of the `h i` over `i < N` is a constant
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff W.toAffine.isFunctionField
    (isIntegrallyClosedIn_functionField W.toAffine) _).mp
      ((principal_prod_translation W R₀ g N).trans
        (sum_translation_smul_principal_eq_zero W N hN hT hR₀ hg))
  rw [Units.coe_prod] at hc
  -- so it is fixed by `τ_{R₀}^*`, which moves `h i` to `h (i + 1)`
  have hshift : ∏ i ∈ Finset.range N, h (i + 1) = ∏ i ∈ Finset.range N, h i := by
    have hfix := (translation W.toAffine (Point.equivBaseChangeSelf W.toAffine R₀)).commutes c
    rw [hc, map_prod] at hfix
    refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) hfix
    simp only [h, succ_nsmul, map_add, translation_add, AlgEquiv.trans_apply, Units.coe_map,
      MonoidHom.coe_ofClass]
  have hne : ∏ i ∈ Finset.range N, h i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [h]
  have htel := Finset.prod_range_succ h N
  rw [Finset.prod_range_succ', hshift, mul_right_inj' hne] at htel
  have hNR₀ : Point.equivBaseChangeSelf W.toAffine (N • R₀) =
      Point.equivBaseChangeSelf W.toAffine T := by
    rw [← natCast_zsmul, hR₀]
  simpa only [h, hNR₀, zero_smul, map_zero, translation_zero, AlgEquiv.one_apply] using
    htel.symm

/-- **The Weil pairing is alternating**: `e_N(T, T) = 1` (Silverman III.8.1(b)). -/
@[simp]
theorem weilPairing_self (T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairing W N hN T T = 0 := by
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor_torsion W N hN T
  exact (weilPairing_eq_zero_iff W N hN hg).mpr
    (translation_apply_eq_self_of_principal_eq_weilPairingDivisor W N hN
      ((Submodule.mem_torsionBy_iff _ _).mp T.property) hg)

/-- **The Weil pairing is skew-symmetric**: `e_N(S, T)⁻¹ = e_N(T, S)`. -/
theorem neg_weilPairing (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    -weilPairing W N hN S T = weilPairing W N hN T S := by
  have h := weilPairing_self W N hN (S + T)
  simp only [map_add, add_apply, weilPairing_self, zero_add, add_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- **The Weil pairing is nondegenerate in its first variable**: if `e_N(S, T) = 1` for every
`T`, then `S = O`. -/
theorem weilPairing_nondegenerate
    {S : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)} (hS : ∀ T, weilPairing W N hN S T = 0) :
    S = 0 :=
  eq_zero_of_forall_weilPairing_eq_zero W N hN fun T ↦ by
    rw [← neg_weilPairing, hS, neg_zero]

/-- Over a separably closed field in which `N` is invertible, the Weil character
`T ↦ e_N(S, T)` determines the point `S ∈ E[N]`. -/
theorem _root_.WeierstrassCurve.weilPairing_injective : Function.Injective (weilPairing W N hN) :=
  (injective_iff_map_eq_zero _).mpr fun _ h ↦
    weilPairing_nondegenerate W N hN fun T ↦ by rw [h, zero_apply]

end Pairing

end TauCeti.Isogeny

end
