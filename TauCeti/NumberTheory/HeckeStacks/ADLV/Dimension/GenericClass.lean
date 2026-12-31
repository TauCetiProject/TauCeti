/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.ReductionPath
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Cordial
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.GenericNewtonPoint
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension
import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Iwahori
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The dimension of affine Deligne–Lusztig varieties at the generic class

Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k` of characteristic `p`, let `σ` be a nontrivial power
of the Witt vector Frobenius, and let `X_w(b)` be the affine Deligne–Lusztig locus in the Witt
vector affine flag variety (`TauCeti.ADLV.wittIwahoriLocus`) for an element `w` of the Iwahori–Weyl
group. The greatest `σ`-conjugacy class `[b_w]` in the Newton order which meets the Iwahori double
coset of `w` is the *generic class* of `w` (`TauCeti.ADLV.IsGenericClass`).

If `b` is `σ`-conjugate to the monomial lift `m_x` of an element `x`, then
`dim X_w(b) ≤ ℓ(w) - ⟨2ρ, ν_b⟩` for the dominant Newton point `ν_b` of `x`
(`TauCeti.ADLV.natCast_add_le_iwahoriWeylLength_of_mk_eq_of_le_dimension`). This file proves
that equality holds exactly for the generic class. So `dim X_w(b_w) = ℓ(w) - ⟨2ρ, ν_{b_w}⟩` for
every `w`.

The virtual dimension of `w` and `[b_w]` is `ℓ(w) - ⟨2ρ, ν_{b_w}⟩` exactly when `w` is cordial
(`TauCeti.ADLV.isCordial_iff_virtualDimension_eq_of_isStraight`). Hence, if the generic class of `w`
is the class of the lift of a straight element `x`, then `w` is cordial if and only if the dimension
of `X_w(b_w)` is the virtual dimension of `w` and `x`.

For the proof, every reduction path from `w` to a terminal element `y` in which no step lowers the
length by two ends in the generic class
(`TauCeti.ADLV.isGenericClass_mk_iwahoriWeylLift_of_hasReductionPath`). Such a path exists, and it
contributes `ℓ(w) - ⟨2ρ, ν_y⟩` to the dimension
(`TauCeti.ADLV.exists_dimension_wittIwahoriLocus_eq_of_hasReductionPath`). A path with a step which
lowers the length by two contributes less.

## Main results

* `TauCeti.ADLV.exists_dimension_wittIwahoriLocus_eq_iff_isGenericClass`: **the dimension of
  `X_w(b)` is `ℓ(w) - ⟨2ρ, ν_b⟩` if and only if the class of `b` is the generic class of `w`.**
* `TauCeti.ADLV.isCordial_iff_dimension_wittIwahoriLocus_eq_virtualDimension`: if the
  generic class of `w` is the class of the lift of a straight element `x`, then `w` is cordial if
  and only if the dimension of `X_w(b_w)` is the virtual dimension of `w` and `x`.
* `TauCeti.ADLV.exists_dimension_wittIwahoriLocus_iwahoriWeylLift_eq_iff`: for `x ≤ w` in the Bruhat
  order, the dimension of `X_w(m_x)` is `ℓ(w) - ⟨2ρ, ν_x⟩` if and only if the dominant Newton point
  of `x` is the greatest one among the elements below `w`.
* `TauCeti.ADLV.exists_iwahoriWeylBruhatLE_dimension_wittIwahoriLocus_eq`: for every `w` there is an
  element `x ≤ w` with this property.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 3.2 and §4.1.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50, Lemma 3.2 and Definition 3.14.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom RootPairing RootPairing.Base
  TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {n r : ℕ}
  [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component]

/-- The unit `p` of `W(A)[1/p]`. -/
local notation "ϖ" A:max => IsLocalization.Away.algebraMap_isUnit
  (S := Localization.Away (p : WittVector p A)) (p : WittVector p A)
/-- The root datum of `GL_(n+1)`. -/
local notation "𝒫" => (diagonalRootDatum (n + 1) :
  RootDatum _ ((ULift (Fin (n + 1)) : Type) →₀ ℤ) ((ULift (Fin (n + 1)) : Type) → ℤ))
/-- The standard base. -/
local notation "Δ" => (diagonalRootBase n : RootPairing.Base 𝒫)
/-- The identification of the Iwahori–Weyl group with the group of the root datum. -/
local notation "ℰ" => (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)) ≃*
    RootPairing.extendedAffineWeylGroup 𝒫)
/-- The length of an element of the Iwahori–Weyl group. -/
local notation "ℓ" => RootPairing.Base.iwahoriWeylLength Δ
/-- The pairing of `2ρ` with the dominant Newton point of an element of the Iwahori–Weyl group. -/
local notation "⟪2ρ, " x "⟫" => RootPairing.toLinearMap (RootPairing.baseChange 𝒫 ℚ)
  (twoWeylVector (RootPairing.baseChange 𝒫 ℚ) (RootPairing.Base.baseChange ℚ Δ))
  (RootPairing.Base.dominantNewtonPoint Δ (MonoidHom.id _) (ℰ x))
/-- The localization `W(A)[1/p]`. -/
local notation "𝕃" A:max => Localization.Away (p : WittVector p A)
/-- The lift of the `r`-th power of the Frobenius to `W(A)[1/p]`. -/
local notation "σ" A:max => Localization.awayNatCastMap p (WittVector.frobenius ^ r :
  WittVector p A →+* WittVector p A)
/-- The Iwahori subgroup of `GL_(n+1)(W(A)[1/p])`. -/
local notation "I" A:max => Subgroup.map (GeneralLinearGroup.map (algebraMap (WittVector p A)
  (Localization.Away (p : WittVector p A)))) (iwahori (Fin (n + 1)) (WittVector p A))

variable {k : Type u} [Field k] {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
  {w x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

section AlgClosed

variable (hr : r ≠ 0) (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K] [CharP K p]
include hr

/-- **The dimension at the generic class.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`, let `σ`
be the `r`-th power of the Frobenius, `r ≠ 0`, and let `b` be `σ`-conjugate to the monomial lift
`m_x` over an algebraically closed extension field `K` of `k` of characteristic `p`. Then
`dim X_w(b) = ℓ(w) - ⟨2ρ, ν⟩` for the dominant Newton point `ν` of `x` if and only if the class of
`b` is the generic class of `w`, the greatest class over `K` which meets `I m_w I`. -/
theorem exists_dimension_wittIwahoriLocus_eq_iff_isGenericClass
    (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit x)) :
    letI := IsFractionRing.toField (WittVector p K) (K := 𝕃 K)
    (∃ d : ℕ, dimension (wittIwahoriLocus.{w} r b w).toFunctor = d ∧
        (d : ℚ) = ℓ (ℰ w) - ⟪2ρ, x⟫) ↔
      IsGenericClass (σ K) ((ϖ K).unit : 𝕃 K) (I K) (iwahoriWeylLift (ϖ K).unit w)
        (.mk _ (wittMapGL K b)) := by
  let := IsFractionRing.toField (WittVector p K) (K := 𝕃 K)
  have hp : Irreducible (p : WittVector p K) := WittVector.irreducible p
  have hσ := Localization.awayNatCastMap_algebraMap p
    (WittVector.frobenius ^ r : WittVector p K →+* WittVector p K)
  have hφ := WittVector.residue_frobenius_pow (p := p) (k := K) r
  have hu : ((ϖ K).unit : 𝕃 K) = algebraMap (WittVector p K) _ p := IsUnit.unit_spec _
  constructor
  · rintro ⟨d, hd, heq⟩
    obtain ⟨m, y, hwy, hy, hby, hle⟩ :=
      (natCast_le_dimension_wittIwahoriLocus_iff_exists_hasReductionPath hr K).1 hd.ge
    rw [dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq_wittVector Δ (hby.symm.trans hb)] at hle
    have hm : ℓ (ℰ y) + m = ℓ (ℰ w) := by
      obtain ⟨j, hj⟩ := hwy.exists_length_add_eq
      have : (ℓ (ℰ w) : ℚ) ≤ ℓ (ℰ y) + m := by linarith
      have : ℓ (ℰ w) ≤ ℓ (ℰ y) + m := mod_cast this
      omega
    rw [wittFrobeniusGL_def] at hby
    rw [hby]
    exact isGenericClass_mk_iwahoriWeylLift_of_hasReductionPath hσ hr hφ hp (map_natCast _ p) hu
      hwy hy hm
  · intro h
    obtain ⟨m, Y, hwy, hy, hm, -⟩ :=
      (Δ).exists_hasReductionPath_forall_rootConeLE_dominantNewtonPoint (ℰ w)
    obtain ⟨y, rfl⟩ := (ℰ).surjective Y
    -- The end `y` of a longest reduction path lies in the generic class, which is unique.
    have hby : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit y) := by
      rw [wittFrobeniusGL_def]
      exact h.unique
        (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
          (by rwa [map_natCast]))
        (by rw [hu, TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible _ hp]; simp)
        (by simp)
        (fun _ ↦ IsLocalRing.exists_minimalPeriod_eq_of_injective
          (IsFractionRing.injective _ (𝕃 K)) hσ hr hφ)
        (isGenericClass_mk_iwahoriWeylLift_of_hasReductionPath hσ hr hφ hp (map_natCast _ p) hu
          hwy hy hm)
    rw [dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq_wittVector Δ (hb.symm.trans hby)]
    exact exists_dimension_wittIwahoriLocus_eq_of_hasReductionPath hr K hwy hy hm hby

/-- **Cordiality in terms of the dimension.** Let `x` be a straight element, let `b` be
`σ`-conjugate to the monomial lift `m_x` over an algebraically closed extension field `K` of `k` of
characteristic `p`, and let the class of `b` be the generic class of `w`. Then `w` is cordial if and
only if the dimension of `X_w(b)` is the virtual dimension of `w` and `x`. Here `σ` is the `r`-th
power of the Frobenius, `r ≠ 0`. -/
theorem isCordial_iff_dimension_wittIwahoriLocus_eq_virtualDimension
    (hx : (MonoidHom.id _).IsStraight ℓ (ℰ x))
    (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit x))
    (h : letI := IsFractionRing.toField (WittVector p K) (K := 𝕃 K)
      IsGenericClass (σ K) ((ϖ K).unit : 𝕃 K) (I K) (iwahoriWeylLift (ϖ K).unit w)
        (.mk _ (wittMapGL K b))) :
    letI := IsFractionRing.toField (WittVector p K) (K := 𝕃 K)
    IsCordial (σ K) (I K) (ϖ K).unit w ↔
      ∃ d : ℕ, dimension (wittIwahoriLocus.{w} r b w).toFunctor = d ∧
        (d : ℚ) = (Δ).virtualDimension 1 (ℰ w) (ℰ x) := by
  let := IsFractionRing.toField (WittVector p K) (K := 𝕃 K)
  have hp : Irreducible (p : WittVector p K) := WittVector.irreducible p
  have hu : ((ϖ K).unit : 𝕃 K) = algebraMap (WittVector p K) _ p := IsUnit.unit_spec _
  obtain ⟨d, hd, hdim⟩ :=
    (exists_dimension_wittIwahoriLocus_eq_iff_isGenericClass hr K hb).2 h
  rw [wittFrobeniusGL_def] at hb
  rw [isCordial_iff_virtualDimension_eq_of_isStraight
    (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible
      (Localization.awayNatCastMap_algebraMap p _) (by rwa [map_natCast]))
    (by rw [hu, TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible _ hp]; simp)
    (by simp) hx (hb ▸ h), ← hdim]
  refine ⟨fun h ↦ ⟨d, hd, h.symm⟩, fun ⟨d', hd', h'⟩ ↦ ?_⟩
  rw [hd] at hd'
  have : d = d' := mod_cast hd'
  rw [← h', this]

end AlgClosed

/-- **The dimension and the greatest Newton point.** Let `k` be a field of characteristic `p`, let
`σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `x ≤ w` in the Bruhat order. Then
`dim X_w(m_x) = ℓ(w) - ⟨2ρ, ν⟩` for the dominant Newton point `ν` of `x` if and only if the dominant
Newton points of all `y ≤ w` lie below `ν` in the dominance order. -/
theorem exists_dimension_wittIwahoriLocus_iwahoriWeylLift_eq_iff [CharP k p] (hr : r ≠ 0)
    (hxw : (Δ).IwahoriWeylBruhatLE (ℰ x) (ℰ w)) :
    (∃ d : ℕ, dimension (wittIwahoriLocus.{u} r (iwahoriWeylLift (ϖ k).unit x) w).toFunctor = d ∧
        (d : ℚ) = ℓ (ℰ w) - ⟪2ρ, x⟫) ↔
      ∀ y, (Δ).IwahoriWeylBruhatLE y (ℰ w) →
        (RootPairing.baseChange (RootPairing.flip 𝒫) ℚ).rootConeLE
          (RootPairing.Base.baseChange ℚ (RootPairing.Base.flip Δ))
          ((Δ).dominantNewtonPoint (.id _) y) ((Δ).dominantNewtonPoint (.id _) (ℰ x)) := by
  let K := AlgebraicClosure k
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let := IsFractionRing.toField (WittVector p K) (K := 𝕃 K)
  rw [exists_dimension_wittIwahoriLocus_eq_iff_isGenericClass hr K
    (by rw [wittMapGL_iwahoriWeylLift]), wittMapGL_iwahoriWeylLift]
  exact isGenericClass_mk_iwahoriWeylLift_iff (Localization.awayNatCastMap_algebraMap p _) hr
    (WittVector.residue_frobenius_pow r) (WittVector.irreducible p) (map_natCast _ p)
    (IsUnit.unit_spec _) hxw

/-- **The dimension at the generic class, for every `w`.** Let `k` be a field of characteristic `p`,
and let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`. Then there is an element `x ≤ w` in the
Bruhat order with `dim X_w(m_x) = ℓ(w) - ⟨2ρ, ν⟩` for the dominant Newton point `ν` of `x`. By
`TauCeti.ADLV.exists_dimension_wittIwahoriLocus_iwahoriWeylLift_eq_iff` the point `ν` is the
greatest dominant Newton point of an element below `w`. -/
theorem exists_iwahoriWeylBruhatLE_dimension_wittIwahoriLocus_eq [CharP k p] (hr : r ≠ 0)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ x, (Δ).IwahoriWeylBruhatLE (ℰ x) (ℰ w) ∧
      ∃ d : ℕ, dimension (wittIwahoriLocus.{u} r (iwahoriWeylLift (ϖ k).unit x) w).toFunctor = d ∧
        (d : ℚ) = ℓ (ℰ w) - ⟪2ρ, x⟫ := by
  obtain ⟨X, hxw, hX⟩ :=
    (Δ).exists_iwahoriWeylBruhatLE_forall_rootConeLE_dominantNewtonPoint (ℰ w)
  obtain ⟨x, rfl⟩ := (ℰ).surjective X
  exact ⟨x, hxw, (exists_dimension_wittIwahoriLocus_iwahoriWeylLift_eq_iff hr hxw).2 hX⟩

end TauCeti.ADLV
