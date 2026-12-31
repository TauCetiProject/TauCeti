/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction.ResidueAction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.RingTheory.Valuation.Basic

/-!
# The Weil pairing commutes with good reduction

Let `F` be a separably closed field with a valuation `v`, with valuation ring `O` and residue field
`κ`, and let `W` be an elliptic curve over `F` with good reduction at `v`: an integral model over
`O` whose reduction `W_κ` is again elliptic. For `N` invertible in `κ`, reduction of points is a
bijection `W[N] → W_κ[N]` (`WeierstrassCurve.torsionReduction_bijective`), and it is symplectic:
the values of the Weil pairing on `W`, roots of unity in `F`, lie in `O`, and their residues are
the values of the Weil pairing on `W_κ` at the reductions (Silverman III.8.1 and VII.3.1). Writing
`S'` for the reduction of a point `S`,

    res (e_N(S, T)) = e_N(S', T').

Reduction is injective on `W[N]`, as a nonzero `N`-torsion point has integral coordinates, and
both groups have `N²` elements. For the pairing, let `R₀` satisfy `N R₀ = T`. The divisor
`∑_{N S = O} ((R₀ + S) - (S))` of points of `W` has degree zero and sum `N² R₀ = N T = O`, so
it and its reduction are the divisors of functions `g` on `W` and `g'` on `W_κ` with `g` reducing
to `g'` (`WeierstrassCurve.Affine.exists_principal_eq_pushforward_reducesTo`). These are the
divisors `[N]^* (T) - [N]^* (O)` and `[N]^* (T') - [N]^* (O)`, as reduction maps the `N`-torsion of
`W` onto that of `W_κ`. So `e_N(S, T) = g(P + S) / g(P)` and
`e_N(S', T') = g'(P' + S') / g'(P')` for a point `P` whose reduction avoids the finitely many points
where `g` may fail to reduce to `g'`, and the residues of the values of `g` are the values of `g'`.

## Main results

* `WeierstrassCurve.residue_weilPairing`: **the Weil pairing commutes with good reduction**.
* `WeierstrassCurve.coe_weilPairing_torsionSpecialization`: the same for reduction followed by an
  embedding of the residue field, on a curve whose reduction is a base change.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1, VII.2.1 and VII.3.1.
-/

public section

open TauCeti TauCeti.Isogeny AlgebraicGeometry IsLocalRing Filter
open scoped WeierstrassCurve

namespace WeierstrassCurve

open WeierstrassCurve.Affine

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  (W : WeierstrassCurve F) [IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]
  [DecidableEq F] [DecidableEq (ResidueField v.valuationSubring)]

local notation "O" => v.valuationSubring
local notation "κ" => ResidueField v.valuationSubring
local notation "W_κ" =>
  (WeierstrassCurve.map (integralModel v.valuationSubring W) (residue v.valuationSubring))

variable [IsSepClosed F] [W.IsElliptic]

omit [IsIntegral v.valuationSubring W] [(integralModel v.valuationSubring W).IsElliptic]
  [DecidableEq (ResidueField v.valuationSubring)] in
/-- **The values of the Weil pairing are integral**: they are roots of unity. -/
theorem coe_weilPairing_mem_valuationSubring (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    (((weilPairing W N hN S T).toMul : Fˣ) : F) ∈ v.valuationSubring := by
  have h := ((weilPairing W N hN S T).toMul : rootsOfUnity N F).property
  rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at h
  exact (v.mem_valuationSubring_iff _).mpr (v.map_eq_one_of_pow_eq_one (NeZero.ne N) h).le

-- Evaluating at a point with generic reduction: if `g` reduces to `g'`, and their divisors are
-- those of the Weil pairing at `T` and at its reduction, then the Weil pairings agree.
private theorem residue_weilPairing_of_reducesTo (N : ℕ) [NeZero N] (hN : (N : κ) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) {g : W.toAffine.FunctionFieldˣ}
    {g' : (W_κ).toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    {hψ' : psiFunctionField (W_κ) N ≠ 0}
    (hgT : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T)
    (hgT' : Divisor.principal (W_κ).toAffine.isFunctionField g' =
      weilPairingDivisor (W_κ) hψ' (W.torsionReduction v N T))
    (hred : Affine.ReducesTo v W.toAffine g g') :
    residue O ⟨((weilPairing W N
        (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hN) S T).toMul : Fˣ),
      coe_weilPairing_mem_valuationSubring v W N
        (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hN) S T⟩ =
      ((weilPairing (W_κ) N hN (W.torsionReduction v N S) (W.torsionReduction v N T)).toMul :
        κˣ) := by
  have hN' : (N : F) ≠ 0 := IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hN
  have := (ValuationRing.isStrictlyHenselianLocalRing (V := O) F).toHenselianLocalRing
  rw [reducesTo_iff] at hred
  -- evaluate at a point `P` whose reduction is generic
  have hshift := (add_left_injective
    (W.torsionReduction v N S : (W_κ).toAffine.Point)).tendsto_cofinite.eventually hred
  obtain ⟨Q, hQ, hQS⟩ := (hred.and hshift).exists
  obtain ⟨P, rfl⟩ := Point.reductionHom_surjective v Q
  obtain ⟨c, hc, hd⟩ := hQ P rfl
  obtain ⟨c', hc', hd'⟩ := hQS (P + S) (by simp)
  have key := weilPairing_mul_eq_of_valuation_sub_lt_one W N hN' hgT hc hc'
  have key' := weilPairing_mul_eq_of_valuation_sub_lt_one (W_κ) N hN hgT' hd hd'
  refine mul_right_cancel₀ (c.isUnit.map (residue O)).ne_zero ?_
  rw [key', ← map_mul]
  exact congrArg _ (Subtype.ext (by rw [MulMemClass.coe_mul, key]))

/-- **The Weil pairing commutes with good reduction** (Silverman III.8.1 and VII.3.1). Let `F` be
separably closed with a valuation `v`, let `W` have good reduction at `v`, and let `N` be invertible
in the residue field `κ`. Then the residue of `e_N(S, T)` is `e_N(S', T')`, the Weil pairing on the
reduced curve at the reductions of `S` and `T`. -/
theorem residue_weilPairing (N : ℕ) [NeZero N] (hN : (N : κ) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    residue O ⟨((weilPairing W N
        (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hN) S T).toMul : Fˣ),
      coe_weilPairing_mem_valuationSubring v W N
        (IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hN) S T⟩ =
      ((weilPairing (W_κ) N hN (W.torsionReduction v N S) (W.torsionReduction v N T)).toMul :
        κˣ) := by
  have hN' : (N : F) ≠ 0 := IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero hN
  have hNF : ((N : ℤ) : F) ≠ 0 := by simpa using hN'
  have hNκ : ((N : ℤ) : κ) ≠ 0 := by simpa using hN
  have hT := (Submodule.mem_torsionBy_iff _ _).mp T.property
  obtain ⟨R₀, hR₀⟩ := W.toAffine.exists_point_zsmul_eq_of_zsmul_eq_zero hNF hT
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hNF) 0).toFinset with hs₀
  -- the divisor `[N]^* (T) - [N]^* (O)`, on points
  let D : WeilDivisor W.toAffine.Point := ∑ S ∈ s₀, (.ofPoint (R₀ + S) - .ofPoint S)
  have hdeg : D.degree = 0 := by simp [D]
  have hsum : Finsupp.linearCombination ℤ (id : W.toAffine.Point → W.toAffine.Point) D = 0 := by
    simp only [D, map_sum, map_sub, WeilDivisor.linearCombination_ofPoint, add_sub_cancel_right,
      Finset.sum_const]
    rw [hs₀, ← Nat.card_eq_card_finite_toFinset,
      W.toAffine.natCard_setOf_zsmul_eq_zero_nsmul hNF, hR₀, hT]
  obtain ⟨g, g', hg, hg', hred⟩ :=
    exists_principal_eq_pushforward_reducesTo v (W := W.toAffine) hdeg hsum
  have hgT : Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_ne_zero W hNF) T := by
    rw [hg, weilPairingDivisor_eq_sum W hNF hR₀]
    simp [D, hs₀, map_sum]
  have hgT' : Divisor.principal (W_κ).toAffine.isFunctionField g' =
      weilPairingDivisor (W_κ) (psiFunctionField_ne_zero (W_κ) hNκ) (W.torsionReduction v N T) := by
    rw [hg', coe_torsionReduction_apply, weilPairingDivisor_map_eq_sum W (W_κ) hNF hNκ
      (Point.reductionHom v) (W.torsionReduction_bijective v hNκ)
      (W.coe_torsionReduction_apply v N) hR₀]
    simp [D, hs₀, map_sum]
  exact residue_weilPairing_of_reducesTo v W N hN S T hgT hgT' hred

/-- **Specialization of torsion is compatible with the Weil pairings**: for a curve `W` whose
reduction is the base change of a curve `C` over a ring `k`, and a `k`-embedding `ψ` of the residue
field into a separably closed field `Ω`, the pairing of the specializations of `P` and `Q` is the
image under `ψ` of the residue of `e_N(P, Q)`. -/
theorem coe_weilPairing_torsionSpecialization {k Ω : Type*} [CommRing k] [Field Ω] [Algebra k κ]
    [Algebra k Ω] [DecidableEq Ω] [IsSepClosed Ω] {C : WeierstrassCurve k} [(C⁄Ω).IsElliptic]
    (hC : W_κ = C.baseChange κ) (ψ : κ →ₐ[k] Ω) (N : ℕ) [NeZero N] (hF : (N : F) ≠ 0)
    (hΩ : (N : Ω) ≠ 0) (P Q : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :
    ((weilPairing (C⁄Ω) N hΩ (W.torsionSpecialization v hC ψ N P)
      (W.torsionSpecialization v hC ψ N Q)).toMul : Ωˣ) =
    ψ (residue O ⟨((weilPairing W N hF P Q).toMul : Fˣ),
      coe_weilPairing_mem_valuationSubring v W N hF P Q⟩) := by
  have : (C.baseChange κ).IsElliptic := hC ▸ inferInstance
  have hN : (N : κ) ≠ 0 := by rwa [← map_natCast ψ, _root_.map_ne_zero] at hΩ
  -- the first two lemmas are on `Submodule.torsionBy ℤ`, which is read as `AddSubgroup.torsionBy`
  -- as in the definition of `torsionSpecialization`
  rw [residue_weilPairing v W N hN, ← weilPairing_torsionByCongr_cast hC N hN,
    torsionSpecialization_apply, torsionSpecialization_apply,
    C.coe_weilPairing_torsionBaseChange ψ N hN hΩ]

end WeierstrassCurve
