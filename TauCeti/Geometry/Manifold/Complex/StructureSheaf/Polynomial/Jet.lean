/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Polynomial.ClosedSubspace
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Completion.Basic
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import TauCeti.RingTheory.AdicCompletion.MvPowerSeries
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Polynomial germs modulo powers of the maximal ideal

Let `z` be a point of `ℂⁿ` and let `𝔪` be the maximal ideal of the ring `𝒪_z` of holomorphic germs
at `z`. Sending a polynomial to the germ of its holomorphic function identifies the jets of
polynomials at `z` with the jets of holomorphic germs: the map `ℂ[X] → 𝒪_z ⧸ 𝔪 ^ k` is surjective
and its kernel is the `k`-th power of the ideal of polynomials vanishing at `z`. Adding the
equations of a polynomial ideal `I` on both sides, the jets of the polynomial quotient `ℂ[X] ⧸ I`
at `z` are the jets of the quotient `𝒪_z ⧸ I 𝒪_z` of the holomorphic stalk. No radical is taken,
so nilpotent equations are retained.

This is the local computation behind the comparison of the completed local rings of an affine
complex scheme and of its analytification. The input is the Taylor series of holomorphic germs
(`TauCeti.holomorphicStructureSheaf.taylorSeries`): its restriction to polynomials sends the
constants to the constants and the centred coordinates `X i - z i` to the formal variables, so the
algebraic comparison `TauCeti.comap_pow_span_range_X` applies on the polynomial side, while
`TauCeti.holomorphicStructureSheaf.comap_taylorSeries_maximalIdeal_pow` describes the powers of
`𝔪` on the analytic side.

The germs are taken in the holomorphic structure sheaf on the open set `⊤` of `ℂⁿ`, the ambient
space of the affine analytic models (`Ideal.toComplexAnalyticSpace`); the Taylor series lives on
`ℂⁿ` itself and is transported along the inclusion `⊤ → ℂⁿ`.

## Main results

* `MvPolynomial.holomorphicGerm`: the ring map sending a polynomial to the germ at `z` of its
  holomorphic function.
* `MvPolynomial.comap_holomorphicGerm_maximalIdeal_pow`: a polynomial has germ in `𝔪 ^ k` exactly
  when it lies in the `k`-th power of the ideal of `z`.
* `MvPolynomial.mk_maximalIdeal_pow_comp_holomorphicGerm_surjective`: every holomorphic germ is
  congruent to the germ of a polynomial modulo `𝔪 ^ k`.
* `MvPolynomial.stalkIdeal_toHolomorphic_eq_map_holomorphicGerm`: the ideal `I 𝒪_z` is generated
  by the germs of the polynomials in `I`.
* `MvPolynomial.comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal` and
  `MvPolynomial.quotientMap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal_bijective`: the same
  statements modulo the equations of a polynomial ideal.

## References

* A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème et définition 1.1 and its proof.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace TauCeti TauCeti.ComplexAnalyticSpace
open scoped Manifold ContDiff

variable {n : ℕ}

local notation "𝒫" => MvPolynomial (Fin n) ℂ
local notation "𝒰" => (⊤ : Opens (Fin n → ℂ))
local notation "𝒪" => TopCat.Sheaf.presheaf (C := CommRingCat)
  (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰)

namespace MvPolynomial

/-- The germ at `z` of the holomorphic function of a polynomial. -/
def holomorphicGerm (z : 𝒰) : 𝒫 →+* (𝒪).stalk z :=
  (ConcreteCategory.hom ((𝒪).Γgerm z)).comp (polynomialToHolomorphic n).toRingHom

/-- The germ of a polynomial is the germ at `z` of its holomorphic function. -/
theorem holomorphicGerm_apply (z : 𝒰) (p : 𝒫) :
    holomorphicGerm z p = (𝒪).Γgerm z (polynomialToHolomorphic n p) :=
  (rfl)

private theorem contMDiff_eval (p : 𝒫) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω (fun w ↦ eval w p) :=
  (AnalyticOnNhd.aeval_mvPolynomial (fun i ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticOnNhd _) p).contDiff
    |>.contMDiff

variable (z : (⊤ : Opens (Fin n → ℂ)))

local notation "𝒪ₓ" => TopCat.Presheaf.stalk (C := CommRingCat)
  (TopCat.Sheaf.presheaf (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ))) (Subtype.val z)

/-- Germs at `z` on `ℂⁿ` and on the open set `⊤` correspond under restriction. -/
private def topStalkEquiv : 𝒪ₓ ≃+* (𝒪).stalk z :=
  RingEquiv.ofBijective _
    (holomorphicStructureSheaf.stalkPrecomp_subtypeVal_top_bijective (I := 𝓘(ℂ, Fin n → ℂ))
      (X := Fin n → ℂ) z)

/-- The germ on `ℂⁿ` of the evaluation of a polynomial restricts to the germ of its holomorphic
function on `⊤`. -/
private theorem topStalkEquiv_germOfContMDiff (p : 𝒫) :
    topStalkEquiv z (holomorphicStructureSheaf.germOfContMDiff _ (contMDiff_eval p) z.val) =
      holomorphicGerm z p := by
  refine (holomorphicStructureSheaf.stalkPrecomp_germOfContMDiff _ _ _ _ z).trans
    (holomorphicStructureSheaf.toFilterGerm_nhds_injective z ?_)
  rw [holomorphicStructureSheaf.toFilterGerm_germOfContMDiff]
  exact (p.toFilterGerm_germ_polynomialToHolomorphic z).symm

/-- The Taylor series at `z` of polynomials. -/
private def taylorSeriesAt : 𝒫 →+* MvPowerSeries (Fin n) ℂ :=
  (holomorphicStructureSheaf.taylorSeries z.val).comp
    ((topStalkEquiv z).symm.toRingHom.comp (holomorphicGerm z))

private theorem coeff_taylorSeriesAt (p : 𝒫) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (taylorSeriesAt z p) = mvTaylorCoeff (fun w ↦ eval w p) z.val α := by
  rw [taylorSeriesAt, RingHom.comp_apply, RingHom.comp_apply, ← topStalkEquiv_germOfContMDiff,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply,
    holomorphicStructureSheaf.coeff_taylorSeries_germOfContMDiff]

private theorem taylorSeriesAt_comp_C : (taylorSeriesAt z).comp C = MvPowerSeries.C := by
  classical
  ext r α
  rw [RingHom.comp_apply, coeff_taylorSeriesAt, MvPowerSeries.coeff_C]
  simp only [eval_C]
  rw [mvTaylorCoeff_const]
  simp only [Finsupp.coe_eq_zero]

private theorem taylorSeriesAt_X_sub_C (i : Fin n) :
    taylorSeriesAt z (X i - C (z.val i)) = MvPowerSeries.X i := by
  classical
  have h : (fun w : Fin n → ℂ ↦ eval w (X i - C (z.val i))) =
      fun w ↦ ∏ j, (w j - z.val j) ^ (Pi.single i 1 : Fin n → ℕ) j := by
    ext w
    rw [Fintype.prod_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
    simp
  ext α
  rw [coeff_taylorSeriesAt, h, mvTaylorCoeff_prod_sub_pow, MvPowerSeries.coeff_X,
    ← Finsupp.single_eq_pi_single]
  simp only [DFunLike.coe_fn_eq]

private theorem mk_ker_eval_comp_C_surjective :
    Function.Surjective ((Ideal.Quotient.mk (RingHom.ker (eval z.val))).comp C) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨eval z.val p, Ideal.Quotient.eq.2 ?_⟩
  rw [RingHom.mem_ker, map_sub, eval_C, sub_self]

/-- The powers of the maximal ideal of the germs at `z` on `⊤` correspond to those on `ℂⁿ`. -/
private theorem comap_topStalkEquiv_symm_maximalIdeal_pow (k : ℕ) :
    (IsLocalRing.maximalIdeal 𝒪ₓ ^ k).comap (topStalkEquiv z).symm.toRingHom =
      IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k := by
  rw [RingEquiv.toRingHom_eq_coe, Ideal.comap_coe, Ideal.comap_symm, Ideal.map_pow,
    IsLocalRing.map_ringEquiv_maximalIdeal]

/-- The preimage of the powers of the maximal ideal under the Taylor series of polynomials. -/
private theorem comap_taylorSeriesAt_maximalIdeal_pow (k : ℕ) :
    (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) ^ k).comap (taylorSeriesAt z) =
      (IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k).comap (holomorphicGerm z) := by
  rw [taylorSeriesAt, ← Ideal.comap_comap,
    holomorphicStructureSheaf.comap_taylorSeries_maximalIdeal_pow,
    ← Ideal.comap_comap, comap_topStalkEquiv_symm_maximalIdeal_pow]

/-- **Polynomial germs in the powers of the maximal ideal.** The germ at `z` of the holomorphic
function of a polynomial lies in the `k`-th power of the maximal ideal of the holomorphic stalk
exactly when the polynomial lies in the `k`-th power of the ideal of polynomials vanishing at
`z`. -/
theorem comap_holomorphicGerm_maximalIdeal_pow (k : ℕ) :
    (IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k).comap (holomorphicGerm z) =
      RingHom.ker (eval z.val) ^ k := by
  rw [← comap_taylorSeriesAt_maximalIdeal_pow, MvPowerSeries.maximalIdeal_eq_span_range_X]
  exact TauCeti.comap_pow_span_range_X (taylorSeriesAt_comp_C z) (taylorSeriesAt_X_sub_C z)
    (ker_eval z.val).symm (mk_ker_eval_comp_C_surjective z) k

/-- **Holomorphic jets are polynomial.** Every holomorphic germ at `z` is congruent modulo the
`k`-th power of the maximal ideal to the germ of a polynomial. -/
theorem mk_maximalIdeal_pow_comp_holomorphicGerm_surjective (k : ℕ) :
    Function.Surjective
      ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k)).comp
        (holomorphicGerm z)) := by
  intro y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, rfl⟩ := (topStalkEquiv z).surjective s
  obtain ⟨p, hp⟩ := TauCeti.mk_pow_span_range_X_comp_surjective (taylorSeriesAt_comp_C z)
    (taylorSeriesAt_X_sub_C z) k
    (Ideal.Quotient.mk _ (holomorphicStructureSheaf.taylorSeries z.val t))
  rw [RingHom.comp_apply, Ideal.Quotient.eq, ← MvPowerSeries.maximalIdeal_eq_span_range_X,
    taylorSeriesAt, RingHom.comp_apply, ← map_sub, ← Ideal.mem_comap,
    holomorphicStructureSheaf.comap_taylorSeries_maximalIdeal_pow] at hp
  refine ⟨p, Ideal.Quotient.eq.2 ?_⟩
  rw [← comap_topStalkEquiv_symm_maximalIdeal_pow, Ideal.mem_comap, map_sub]
  simpa using hp

variable (I : Ideal (MvPolynomial (Fin n) ℂ))

/-- The ideal of the stalk generated by a polynomial ideal is generated by the germs of the
polynomials. -/
theorem stalkIdeal_toHolomorphic_eq_map_holomorphicGerm :
    (𝒪).stalkIdeal I.toHolomorphic z = I.map (holomorphicGerm z) := by
  rw [TopCat.Presheaf.stalkIdeal_eq_map, Ideal.toHolomorphic_def, Ideal.map_map]
  rfl

/-- **Polynomial germs modulo the equations of `I`.** The germ at `z` of the holomorphic function
of a polynomial lies in `𝔪 ^ k + I 𝒪_z` exactly when the polynomial lies in `𝔪_z ^ k + I`, where
`𝔪_z` is the ideal of polynomials vanishing at `z`. -/
theorem comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal (k : ℕ) :
    (IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k ⊔ (𝒪).stalkIdeal I.toHolomorphic z).comap
        (holomorphicGerm z) =
      RingHom.ker (eval z.val) ^ k ⊔ I := by
  -- Write `𝔪 ^ k + I 𝒪_z` as the preimage in `𝒪_z` of the image of `I` in `𝒪_z ⧸ 𝔪 ^ k`, which
  -- is reached from `ℂ[X]` surjectively.
  let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k)
  have h : IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k ⊔ I.map (holomorphicGerm z) =
      (I.map (π.comp (holomorphicGerm z))).comap π := by
    rw [← Ideal.map_map, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  rw [stalkIdeal_toHolomorphic_eq_map_holomorphicGerm, h, Ideal.comap_comap,
    Ideal.comap_map_of_surjective _ (mk_maximalIdeal_pow_comp_holomorphicGerm_surjective z k),
    ← RingHom.ker_eq_comap_bot, ← RingHom.comap_ker, Ideal.mk_ker,
    comap_holomorphicGerm_maximalIdeal_pow, sup_comm]

/-- **The jets of `ℂ[X] ⧸ I` at `z` are those of `𝒪_z ⧸ I 𝒪_z`.** The germ map induces
isomorphisms `ℂ[X] ⧸ (𝔪_z ^ k + I) ≃ 𝒪_z ⧸ (𝔪 ^ k + I 𝒪_z)` for every `k`. -/
theorem quotientMap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap
      (IsLocalRing.maximalIdeal ((𝒪).stalk z) ^ k ⊔ (𝒪).stalkIdeal I.toHolomorphic z)
      (holomorphicGerm z) (comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal z I k).ge) := by
  refine ⟨Ideal.quotientMap_injective'
    (comap_holomorphicGerm_maximalIdeal_pow_sup_stalkIdeal z I k).le, fun y ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := mk_maximalIdeal_pow_comp_holomorphicGerm_surjective z k (Ideal.Quotient.mk _ s)
  refine ⟨Ideal.Quotient.mk _ p, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  exact Ideal.mem_sup_left (Ideal.Quotient.eq.1 hp)

end MvPolynomial
