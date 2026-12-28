/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX.CharThree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Cocycle
import TauCeti.FieldTheory.Finite.GaloisField

/-!
# The group `G₂₄` of `y² = x³ - x` over `𝔽₉`

Let `C` be the supersingular curve `y² = x³ - x` over `𝔽₃` and `C₉` its base change to `𝔽₉`. Its
twelve automorphisms, the changes of variables `(u, r, 0, 0)` with `u⁴ = 1` and `r ∈ 𝔽₃`, are
permuted by `Gal(𝔽₉/𝔽₃)` acting on their coefficients, and the semidirect product

  `G₂₄ = Aut(C₉) ⋊ Gal(𝔽₉/𝔽₃)`,

with product `(α, σ) (β, τ) = (α * σ(β), σ τ)`, is a group of order `24`. The Frobenius `x ↦ x³`
fixes `r ∈ 𝔽₃` and sends a fourth root of unity `u` to `u³ = u⁻¹`, so it acts on `Aut(C₉)` by
`(u, r, 0, 0) ↦ (u⁻¹, r, 0, 0)`, as it does over every algebraic extension of `𝔽₃`. In particular
it carries `(ι, 0, 0, 0)`, where `ι² = -1`, to `(-ι, 0, 0, 0)`, and `G₂₄` is not commutative.

Through `WeierstrassCurve.semilinearAutToFormalGroupSemilinearAutGroup` (in
`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.SemilinearAut`), `(α, σ) ↦ (α̂, σ)` embeds
`G₂₄` in the group of semilinear automorphisms of the formal group `Ê_{C₉}`, the extended Morava
stabilizer group `𝔾(𝔽₉, Ê_{C₉})` of the height-two formal group of `C₉`
(`WeierstrassCurve.semilinearAutToFormalGroupSemilinearAutGroup_injective`). This is the finite
group whose
homotopy fixed points on the Morava `E`-theory of `(𝔽₉, Ê_{C₉})` give the `K(2)`-localization of
topological modular forms at the prime `3`.

## Main definitions

* `TauCeti.CurveX3SubX.G₂₄`: the group `Aut(C₉) ⋊ Gal(𝔽₉/𝔽₃)`.

## Main results

* `TauCeti.CurveX3SubX.card_G₂₄`: `G₂₄` has order `24`.
* `TauCeti.CurveX3SubX.frobenius_smul_autCoeff`: over an algebraic extension `L` of `𝔽₃`, the
  Frobenius acts on the automorphisms of `y² = x³ - x` over `L` by
  `(u, r, 0, 0) ↦ (u⁻¹, r, 0, 0)`; for `L = 𝔽₉` this is its action on `Aut(C₉)`.
* `TauCeti.CurveX3SubX.exists_mul_ne_mul_G₂₄`: `G₂₄` is not commutative.

## References

* P. Goerss, H.-W. Henn, M. Mahowald, C. Rezk, *A resolution of the `K(2)`-local sphere at the
  prime 3*, Ann. of Math. 162 (2005), §1.
* M. Behrens, *A modular description of the `K(2)`-local sphere at the prime 3*, Topology 45
  (2006), §1.
-/

public section

noncomputable section

open WeierstrassCurve

namespace TauCeti.CurveX3SubX

/-- **The group `G₂₄ = Aut(C₉) ⋊ Gal(𝔽₉/𝔽₃)`** of `𝔽₃`-semilinear automorphisms of the curve
`C₉ : y² = x³ - x` over `𝔽₉`, where the Galois group acts on the automorphisms of `C₉` through
their coefficients. It has order `24` (`TauCeti.CurveX3SubX.card_G₂₄`). -/
abbrev G₂₄ : Type :=
  (curve (ZMod 3)).SemilinearAut (GaloisField 3 2)

/-- **`G₂₄` has order `24`**: `Aut(C₉)` has twelve elements and `Gal(𝔽₉/𝔽₃)` has two. -/
theorem card_G₂₄ : Nat.card G₂₄ = 24 := by
  have h : Nat.card ((curve (ZMod 3)).AutCoeff (GaloisField 3 2)) = 12 := by
    rw [← Nat.card_congr ((curve (ZMod 3)).autCoeffEquiv (GaloisField 3 2)).toEquiv,
      baseChange_curve, card_autGroup_curve_galoisField_three_two]
  rw [SemidirectProduct.card, h, IsGalois.card_aut_eq_finrank, GaloisField.finrank 3 two_ne_zero]

section Frobenius

variable {L : Type*} [Field L] [Algebra (ZMod 3) L]

/-- An automorphism of the base change of `y² = x³ - x` from `𝔽₃` to `L` is an automorphism of
`y² = x³ - x` over `L`. -/
private lemma autCoeff_mem (a : (curve (ZMod 3)).AutCoeff L) :
    (((curve (ZMod 3)).autCoeffEquiv L).symm a).val ∈ (curve L).autGroup := by
  simpa using (((curve (ZMod 3)).autCoeffEquiv L).symm a).property

/-- **The Frobenius acts on the automorphisms of `y² = x³ - x` by inverting the scaling**: over an
algebraic extension `L` of `𝔽₃`, it sends the automorphism `(u, r, 0, 0)` to `(u⁻¹, r, 0, 0)`,
since `u³ = u⁻¹` for a fourth root of unity `u` and `r³ = r` for `r ∈ 𝔽₃`. For `L = 𝔽₉` this is
the action of `Gal(𝔽₉/𝔽₃)` on `Aut(C₉)`. -/
theorem frobenius_smul_autCoeff [Algebra.IsAlgebraic (ZMod 3) L]
    (a : (curve (ZMod 3)).AutCoeff L) :
    (((curve (ZMod 3)).autCoeffEquiv L).symm
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L • a)).val =
      ⟨(((curve (ZMod 3)).autCoeffEquiv L).symm a).val.u⁻¹,
        (((curve (ZMod 3)).autCoeffEquiv L).symm a).val.r, 0, 0⟩ := by
  have : CharP L 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  obtain ⟨hu, hr, hs, ht⟩ := mem_autGroup_curve_iff_of_char_three.mp (autCoeff_mem a)
  have hfrob (x : L) : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L x = x ^ 3 := by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  rw [autCoeffEquiv_symm_smul]
  generalize (((curve (ZMod 3)).autCoeffEquiv L).symm a).val = C at hu hr hs ht ⊢
  refine VariableChange.ext (Units.ext ?_) ?_ ?_ ?_
  · have h : C.u ^ 3 = C.u⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu])
    simp [hfrob, ← h]
  · simp [hfrob, hr]
  · simp [hs]
  · simp [ht]

end Frobenius

/-- **`G₂₄` is not commutative**: the Frobenius does not commute with the automorphism
`(ι, 0, 0, 0)` of `C₉`, where `ι² = -1`, which it conjugates to `(-ι, 0, 0, 0)`. -/
theorem exists_mul_ne_mul_G₂₄ : ∃ g h : G₂₄, g * h ≠ h * g := by
  obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_galoisField_three_two
  have hι0 : ι ≠ 0 := by
    rintro rfl
    simp at hι
  let ι' : (GaloisField 3 2)ˣ := Units.mk0 ι hι0
  have hι4 : ι' ^ 4 = 1 := Units.ext <| by
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ι']
    linear_combination (1 - ι * ι) * hι
  let a : (curve (ZMod 3)).AutCoeff (GaloisField 3 2) := (curve (ZMod 3)).autCoeffEquiv _
    ⟨⟨ι', 0, 0, 0⟩, by
      rw [baseChange_curve, mem_autGroup_curve_iff_of_char_three]
      exact ⟨hι4, by simp, rfl, rfl⟩⟩
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 2)
  refine ⟨.inr σ, .inl a, fun hcomm ↦ ?_⟩
  -- Commuting with `σ` would make `a` fixed by `σ`, so that `ι⁻¹ = ι`.
  have hfix : σ • a = a := by
    have h := SemidirectProduct.inl_aut (φ := MulDistribMulAction.toMulAut _ _) σ a
    rw [hcomm, map_inv, mul_inv_cancel_right, SemidirectProduct.inl_inj] at h
    exact h
  have hu := congrArg (fun C ↦ (C.u : GaloisField 3 2))
    ((frobenius_smul_autCoeff a).symm.trans (congrArg (fun b ↦
      (((curve (ZMod 3)).autCoeffEquiv (GaloisField 3 2)).symm b).val) hfix))
  simp only [a, ι', MulEquiv.symm_apply_apply, Units.val_inv_eq_inv_val, Units.val_mk0] at hu
  -- Then `-1 = ι² = ι ι⁻¹ = 1`, which is false in characteristic three.
  have h1 : (-1 : GaloisField 3 2) = 1 :=
    calc (-1 : GaloisField 3 2) = ι * ι := hι
      _ = ι * ι⁻¹ := by rw [hu]
      _ = 1 := mul_inv_cancel₀ hι0
  have h3 : (3 : GaloisField 3 2) = 0 := CharP.ofNat_eq_zero _ 3
  exact one_ne_zero (by linear_combination h1 + h3 : (1 : GaloisField 3 2) = 0)

end TauCeti.CurveX3SubX
