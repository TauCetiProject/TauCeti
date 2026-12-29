/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.SplitMultiplicative
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Coinvariants
public import TauCeti.NumberTheory.GaloisRepresentation.ResidualHypotheses
import TauCeti.NumberTheory.LocalField.NatCastValuation

/-!
# Inertia on the Tate module at split multiplicative reduction

Let `E` be an elliptic curve over a nonarchimedean local field `K`, given by a minimal equation
with split multiplicative reduction, and let `ℓ` be a prime different from the residue
characteristic. Every element `σ` of the inertia subgroup `I_K` of `Gal(Kᵃˡᵍ/K)` acts on the Tate
module `T_ℓ E` with `(σ - 1) ^ 2 = 0`, because by Tate's theorem `E` is a Tate curve and inertia
fixes the `ℓ`-power roots of unity. So `σ` has coinvariants `T_ℓ E / (σ - 1) T_ℓ E` free of rank one
over `ℤ_ℓ` exactly when it acts nontrivially on `E[ℓ]`.

Consequently the inertia subgroup satisfies the image condition (Im),
`Representation.HasRankOneImage`, on `T_ℓ E` exactly when `E[ℓ]` is ramified, which by the
ramification criterion for Tate curves happens exactly when `ℓ` does not divide the normalized
valuation of the minimal discriminant. This is how a prime `q ≠ p` of multiplicative reduction at
which the residual representation is ramified supplies the hypothesis (Im) in the main theorems of
Skinner and of Burungale, Castella and Skinner: for the curve `11a1` and `p = 7`, the prime `11`
has split multiplicative reduction with `v₁₁(Δ) = 5`, and `7 ∤ 5`.

## Main results

All in the namespace `WeierstrassCurve.HasSplitMultiplicativeReduction`:

* `tateModuleGaloisRepresentation_sub_one_sq_eq_zero_of_mem_inertiaSubgroup`: inertia acts on
  `T_ℓ E` with `(σ - 1) ^ 2 = 0`.
* `hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff_of_mem_inertiaSubgroup`: an inertia
  element has free rank-one coinvariants on `T_ℓ E` exactly when it acts nontrivially on `E[ℓ]`.
* `hasRankOneImage_inertiaSubgroup_iff`: inertia satisfies the image condition on `T_ℓ E` exactly
  when `ℓ ∤ v(Δ)`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, V.3 and V.5.
* C. Skinner, *Multiplicative reduction and the cyclotomic main conjecture for GL₂*,
  arXiv:1407.1093, §2.5.
* A. Burungale, F. Castella and C. Skinner, *Base change and Iwasawa main conjectures for GL₂*,
  arXiv:2405.00270, Theorem 1.1.2.
-/

public section

open ValuativeRel TauCeti

namespace WeierstrassCurve.HasSplitMultiplicativeReduction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)] {E : WeierstrassCurve K}
  [E.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Inertia acts unipotently on the Tate module at split multiplicative reduction**:
`(σ - 1) ^ 2 = 0` on `T_ℓ E` for `σ` in the inertia group and `ℓ` prime to the residue
characteristic. -/
theorem tateModuleGaloisRepresentation_sub_one_sq_eq_zero_of_mem_inertiaSubgroup
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    (E.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  refine E.tateModuleGaloisRepresentation_sub_one_sq_eq_zero σ fun n ↦ ?_
  have h := hE.torsionGaloisRepresentation_sub_one_sq_eq_zero_of_mem_inertiaSubgroup
    (hℓ.pow_left n) hσ
  -- Both operators apply `σ` to the coordinates of the points of `E[ℓ ^ n]`.
  ext P
  have hP := congrArg Subtype.val (LinearMap.congr_fun h P)
  simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    AddSubgroupClass.coe_sub, coe_torsionGaloisRepresentation_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_zero] at hP
  simpa only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
    AddSubgroupClass.coe_sub, coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.zero_apply, ZeroMemClass.coe_zero] using hP

/-- **Rank-one coinvariants of inertia at split multiplicative reduction.** For `ℓ` prime to the
residue characteristic, an element `σ` of the inertia group has coinvariants
`T_ℓ E / (σ - 1) T_ℓ E` free of rank one over `ℤ_ℓ` exactly when it acts nontrivially on
`E[ℓ]`. -/
theorem hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff_of_mem_inertiaSubgroup
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    Module.End.HasRankOneCoinvariants (E.tateModuleGaloisRepresentation ℓ σ) ↔
      E.torsionGaloisRepresentation (AlgebraicClosure K) ℓ σ ≠ 1 := by
  have hℓ' : (ℓ : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (map_ne_zero _).2 (natCast_ne_zero_of_coprime_ringChar hℓ)
  exact hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff hℓ'
    (hE.tateModuleGaloisRepresentation_sub_one_sq_eq_zero_of_mem_inertiaSubgroup hℓ hσ)

/-- **The image condition at a split multiplicative prime.** For `ℓ` prime to the residue
characteristic, some element of the inertia group acts on `T_ℓ E` with coinvariants free of rank
one over `ℤ_ℓ` exactly when `ℓ` does not divide the normalized valuation of the minimal
discriminant, that is, exactly when `E[ℓ]` is ramified. -/
theorem hasRankOneImage_inertiaSubgroup_iff
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hℓ : ℓ.Coprime (ringChar 𝓀[K])) :
    (E.tateModuleGaloisRepresentation ℓ).HasRankOneImage (inertiaSubgroup K) ↔
      ¬ (ℓ : ℤ) ∣ (normalizedValuation K E.Δ').toAdd := by
  refine Representation.hasRankOneImage_iff.trans ?_
  rw [← hE.forall_mem_inertiaSubgroup_torsionGaloisRepresentation_eq_one_iff_dvd hℓ]
  simp only [not_forall, exists_prop]
  exact exists_congr fun σ ↦ and_congr_right fun hσ ↦
    hE.hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff_of_mem_inertiaSubgroup hℓ hσ

end WeierstrassCurve.HasSplitMultiplicativeReduction
