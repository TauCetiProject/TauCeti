/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.RingTheory.Henselian.IntegrallyClosed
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

## Main definitions

* `WeierstrassCurve.torsionReduction`: reduction of points, restricted to the `N`-torsion.

## Main results

* `WeierstrassCurve.torsionReduction_bijective`: over a separably closed field, reduction is a
  bijection from `W[N]` onto `W_κ[N]` for `N` invertible in `κ`.
* `WeierstrassCurve.residue_weilPairing`: **the Weil pairing commutes with good reduction**.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1, VII.2.1 and VII.3.1.
-/

public section

open TauCeti TauCeti.Isogeny AlgebraicGeometry IsLocalRing Filter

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

omit [DecidableEq F] [DecidableEq (ResidueField v.valuationSubring)] in
-- An integer invertible in the residue field has valuation `1`.
private theorem valuation_natCast_eq_one {N : ℕ} (hN : (N : κ) ≠ 0) : v N = 1 := by
  rw [← map_natCast (residue O), residue_ne_zero_iff_isUnit] at hN
  simpa using (Valuation.integer.integers v).one_of_isUnit hN

omit [DecidableEq F] [DecidableEq (ResidueField v.valuationSubring)] in
/-- An integer invertible in the residue field is invertible in `F`. -/
theorem natCast_ne_zero_of_residue {N : ℕ} (hN : (N : κ) ≠ 0) : (N : F) ≠ 0 :=
  v.ne_zero_iff.mp ((valuation_natCast_eq_one v hN).symm ▸ one_ne_zero)

/-- **Reduction on the `N`-torsion**, at good reduction: the restriction of the reduction
homomorphism `W(F) →+ W_κ(κ)` to the points of order dividing `N`. -/
noncomputable def torsionReduction (N : ℤ) :
    Submodule.torsionBy ℤ W.toAffine.Point N →+
      Submodule.torsionBy ℤ (W_κ).toAffine.Point N :=
  (torsionByMap N (Point.reductionHom v (W := W.toAffine)).toIntLinearMap).toAddMonoidHom

/-- `WeierstrassCurve.torsionReduction` sends a point to its reduction. -/
@[simp]
theorem coe_torsionReduction_apply (N : ℤ) (P : Submodule.torsionBy ℤ W.toAffine.Point N) :
    (torsionReduction v W N P : (W_κ).toAffine.Point) =
      Point.reductionHom v (P : W.toAffine.Point) :=
  coe_torsionByMap_apply _ _ _

/-- **Reduction is a bijection on the `N`-torsion** over a separably closed field, at good
reduction and for `N` invertible in the residue field: it is injective, and both groups have `N²`
elements. -/
theorem torsionReduction_bijective [IsSepClosed F] [W.IsElliptic] {N : ℕ} (hN : (N : κ) ≠ 0) :
    Function.Bijective (torsionReduction v W N) := by
  have hv : v ((N : ℤ) : F) = 1 := by simpa using valuation_natCast_eq_one v hN
  have hNκ : ((N : ℤ) : κ) ≠ 0 := by simpa using hN
  have : Finite (Submodule.torsionBy ℤ (W_κ).toAffine.Point (N : ℤ)) :=
    (W_κ).finite_torsionBy (by rintro h; simp [h] at hNκ)
  refine Function.Injective.bijective_of_nat_card_le (fun P Q hPQ ↦ Subtype.ext ?_)
    (((W_κ).natCard_torsionBy_le_natAbs_sq hNκ).trans_eq ?_)
  · exact Point.injOn_reductionHom_torsionBy_of_valuation_eq_one v hv P.property Q.property
      (by simpa using congrArg Subtype.val hPQ)
  · symm
    convert W.natCard_torsionBy (n := N) (v.ne_zero_iff.mp (hv ▸ one_ne_zero)) with P
    simp only [Submodule.mem_torsionBy_iff, AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup]
    convert Iff.rfl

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

variable [IsSepClosed (ResidueField v.valuationSubring)]

-- Evaluating at a point with generic reduction: if `g` reduces to `g'`, and their divisors are
-- those of the Weil pairing at `T` and at its reduction, then the Weil pairings agree.
private theorem residue_weilPairing_of_reducesTo (N : ℕ) [NeZero N] (hN : (N : κ) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) {g : W.toAffine.FunctionFieldˣ}
    {g' : (W_κ).toAffine.FunctionFieldˣ} {hψ : psiFunctionField W N ≠ 0}
    {hψ' : psiFunctionField (W_κ) N ≠ 0}
    (hgT : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T)
    (hgT' : Divisor.principal (W_κ).toAffine.isFunctionField g' =
      weilPairingDivisor (W_κ) hψ' (torsionReduction v W N T))
    [HenselianLocalRing O] (hred : Affine.ReducesTo v W.toAffine g g') :
    residue O ⟨((weilPairing W N (natCast_ne_zero_of_residue v hN) S T).toMul : Fˣ),
      coe_weilPairing_mem_valuationSubring v W N (natCast_ne_zero_of_residue v hN) S T⟩ =
      ((weilPairing (W_κ) N hN (torsionReduction v W N S) (torsionReduction v W N T)).toMul :
        κˣ) := by
  have hN' := natCast_ne_zero_of_residue v hN
  rw [reducesTo_iff] at hred
  -- evaluate at a point `P` whose reduction is generic
  have hshift := (add_left_injective
    (torsionReduction v W N S : (W_κ).toAffine.Point)).tendsto_cofinite.eventually hred
  obtain ⟨Q, hQ, hQS⟩ := (hred.and hshift).exists
  obtain ⟨P, rfl⟩ := Point.reductionHom_surjective v Q
  obtain ⟨c, hc, hd⟩ := hQ P rfl
  obtain ⟨c', hc', hd'⟩ := hQS (P + S) (by simp)
  have key := weilPairing_mul_eq_of_valuation_sub_lt_one W N hN' hgT hc hc'
  have key' := weilPairing_mul_eq_of_valuation_sub_lt_one (W_κ) N hN hgT' hd hd'
  refine mul_right_cancel₀ (c.isUnit.map (residue O)).ne_zero ?_
  rw [key', ← map_mul]
  exact congrArg _ (Subtype.ext key)


/-- **The Weil pairing commutes with good reduction** (Silverman III.8.1 and VII.3.1). Let `F` be
separably closed with a valuation `v`, let `W` have good reduction at `v`, and let `N` be invertible
in the residue field `κ`. Then the residue of `e_N(S, T)` is `e_N(S', T')`, the Weil pairing on the
reduced curve at the reductions of `S` and `T`. -/
theorem residue_weilPairing (N : ℕ) [NeZero N] (hN : (N : κ) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    residue O ⟨((weilPairing W N (natCast_ne_zero_of_residue v hN) S T).toMul : Fˣ),
      coe_weilPairing_mem_valuationSubring v W N (natCast_ne_zero_of_residue v hN) S T⟩ =
      ((weilPairing (W_κ) N hN (torsionReduction v W N S) (torsionReduction v W N T)).toMul :
        κˣ) := by
  have hN' := natCast_ne_zero_of_residue v hN
  have := (ValuationRing.isStrictlyHenselianLocalRing (V := O) F).toHenselianLocalRing
  have : Infinite (W_κ).toAffine.Point := inferInstance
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
    rw [hs₀, ← Nat.card_eq_card_finite_toFinset, W.toAffine.natCard_setOf_zsmul_eq_zero hNF,
      ← natCast_zsmul, Nat.cast_pow, Int.natAbs_sq, sq, mul_smul, hR₀, hT]
  obtain ⟨g, g', hg, hg', hred⟩ :=
    exists_principal_eq_pushforward_reducesTo v (W := W.toAffine) hdeg hsum
  have hgT : Divisor.principal W.toAffine.isFunctionField g =
      weilPairingDivisor W (psiFunctionField_ne_zero W hNF) T := by
    rw [hg, weilPairingDivisor_eq_sum W hNF hR₀]
    simp [D, hs₀, map_sum]
  have hgT' : Divisor.principal (W_κ).toAffine.isFunctionField g' =
      weilPairingDivisor (W_κ) (psiFunctionField_ne_zero (W_κ) hNκ) (torsionReduction v W N T) := by
    rw [hg', weilPairingDivisor_eq_sum (W_κ) hNκ (R₀ := Point.reductionHom v R₀)
      (by rw [← map_zsmul, hR₀, coe_torsionReduction_apply])]
    simp only [D, map_sum, map_sub, WeilDivisor.pushforward_ofPoint, map_add]
    refine Finset.sum_nbij (Point.reductionHom v) (fun P hP ↦ ?_) (fun P hP Q hQ hPQ ↦ ?_)
      (fun P' hP' ↦ ?_) fun _ _ ↦ rfl
    · simp only [hs₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
      rw [← map_zsmul, hP, map_zero]
    · simp only [hs₀, Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hP hQ
      exact Point.injOn_reductionHom_torsionBy_of_valuation_eq_one v
        (by simpa using valuation_natCast_eq_one v hN) hP hQ hPQ
    · simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hP'
      obtain ⟨P, hP⟩ := (torsionReduction_bijective v W hN).2
        ⟨P', (Submodule.mem_torsionBy_iff _ _).mpr hP'⟩
      exact ⟨P, by
        rw [Set.Finite.coe_toFinset]; exact (Submodule.mem_torsionBy_iff _ _).mp P.property,
        by simpa using congrArg Subtype.val hP⟩
  exact residue_weilPairing_of_reducesTo v W N hN S T hgT hgT' hred

end WeierstrassCurve
