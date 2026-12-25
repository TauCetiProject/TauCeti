/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
import TauCeti.Algebra.Group.Units.Prod
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Residue units at a product of moduli

For moduli `𝔮` and `𝔣` with coprime finite parts, the Chinese remainder theorem identifies
a residue unit modulo `𝔮 * 𝔣` with its two reductions. Only the finite parts enter here.

## Main results

* `IsCoprime.finiteUnitsMulEquiv` gives the multiplicative equivalence.
* `IsCoprime.extendResidueUnit` embeds the units modulo the first factor by setting the second
  component to one. `IsCoprime.mk_eq_extendResidueUnit_iff` characterises the integral
  representatives of the image by two simultaneous congruences.
* `IsCoprime.range_extendResidueUnit`: the image of extension by one is the kernel of reduction to
  the second factor.
* `IsCoprime.finiteUnitsMap_extendResidueUnit` shows that extension by one commutes with
  reduction in the first factor. In particular this applies to the levels `(pⁿ) * 𝔣` when
  `p` is nonzero and `𝔣` has finite part coprime to `(p)`.
* `IsCoprime.exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq`:
  every residue unit modulo the first factor is the residue of a totally positive integer that is
  one modulo the second factor and generates an ideal prime to the product.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔮 𝔣 𝔯 : Modulus K}

namespace IsCoprime

/-- The Chinese remainder isomorphism on residue units. -/
def finiteUnitsMulEquiv (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ ≃* (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ :=
  (Units.mapEquiv (Ideal.quotientMulEquivQuotientProd _ _ hc).toMulEquiv).trans MulEquiv.prodUnits

variable (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)

/-- The two components of the Chinese remainder equivalence are the reduction maps. -/
theorem finiteUnitsMulEquiv_apply (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    finiteUnitsMulEquiv hc u =
      (finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 u,
       finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 u) := by
  rw [finiteUnitsMulEquiv, MulEquiv.trans_apply, ← MulEquiv.eq_symm_apply]
  apply Units.ext
  rw [Units.coe_mapEquiv, MulEquiv.val_prodUnits_symm_apply, Prod.ext_iff]
  simp

@[simp] theorem finiteUnitsMulEquiv_neg_one : hc.finiteUnitsMulEquiv (-1) = (-1, -1) := by
  simp [finiteUnitsMulEquiv_apply]

@[simp] theorem fst_finiteUnitsMulEquiv (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    (finiteUnitsMulEquiv hc u).1 = finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 u := by
  rw [finiteUnitsMulEquiv_apply]

@[simp] theorem snd_finiteUnitsMulEquiv (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    (finiteUnitsMulEquiv hc u).2 = finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 u := by
  rw [finiteUnitsMulEquiv_apply]

@[simp] theorem finiteUnitsMap_finiteUnitsMulEquiv_symm_left
    (x : (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1
      ((finiteUnitsMulEquiv hc).symm x) = x.1 := by
  rw [← hc.fst_finiteUnitsMulEquiv, MulEquiv.apply_symm_apply]

@[simp] theorem finiteUnitsMap_finiteUnitsMulEquiv_symm_right
    (x : (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1
      ((finiteUnitsMulEquiv hc).symm x) = x.2 := by
  rw [← hc.snd_finiteUnitsMulEquiv, MulEquiv.apply_symm_apply]

/-- Extend a residue unit by one at the coprime factor. -/
def extendResidueUnit :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ →* (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ :=
  (finiteUnitsMulEquiv hc).symm.toMonoidHom.comp (MonoidHom.inl _ _)

theorem extendResidueUnit_apply (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    extendResidueUnit hc u = (finiteUnitsMulEquiv hc).symm (u, 1) := by
  simp [extendResidueUnit]

@[simp] theorem finiteUnitsMap_extendResidueUnit_left (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 (hc.extendResidueUnit u) = u := by
  simp [extendResidueUnit_apply]

@[simp] theorem finiteUnitsMap_extendResidueUnit_right (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 (hc.extendResidueUnit u) = 1 := by
  simp [extendResidueUnit_apply]

/-- The two finite projections characterise extension by one. -/
theorem eq_extendResidueUnit_iff (w : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ)
    (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    w = hc.extendResidueUnit u ↔
      finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 w = u ∧
      finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 w = 1 := by
  rw [← hc.finiteUnitsMulEquiv.injective.eq_iff, extendResidueUnit_apply,
    MulEquiv.apply_symm_apply, finiteUnitsMulEquiv_apply, Prod.mk.injEq]

/-- The image of extension by one consists of the residue units that reduce to one at the second
factor. -/
theorem range_extendResidueUnit :
    hc.extendResidueUnit.range =
      (finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1).ker := by
  ext w
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    exact hc.finiteUnitsMap_extendResidueUnit_right u
  · exact fun hw ↦ ⟨_, ((hc.eq_extendResidueUnit_iff w _).mpr ⟨rfl, hw⟩).symm⟩

/-- Reduction at the first factor recovers the input, so extension by one is injective. -/
theorem extendResidueUnit_injective : Function.Injective hc.extendResidueUnit :=
  Function.LeftInverse.injective (finiteUnitsMap_extendResidueUnit_left hc)

/-- An integer represents the extension of `u` exactly when it reduces to `u` at the first
factor and to one at the second. -/
theorem mk_eq_extendResidueUnit_iff (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) (a : 𝓞 K) :
    Ideal.Quotient.mk (𝔮 * 𝔣).finitePart a = ↑(extendResidueUnit hc u) ↔
      Ideal.Quotient.mk 𝔮.finitePart a = u ∧ Ideal.Quotient.mk 𝔣.finitePart a = 1 := by
  rw [extendResidueUnit_apply, finiteUnitsMulEquiv, MulEquiv.symm_trans_apply]
  simp only [Units.mapEquiv_symm, Units.coe_mapEquiv, MulEquiv.val_prodUnits_symm_apply,
    MulEquiv.eq_symm_apply]
  rw [Prod.ext_iff, Units.val_one]
  -- The components of the Chinese remainder isomorphism are the two reductions. They apply to
  -- the class of `a` because the finite part of a product is the product of the finite parts.
  exact and_congr
    (Eq.congr_left ((Ideal.quotientMulEquivQuotientProd_fst _ _ hc _).trans
      (Ideal.Quotient.factor_mk _ _)))
    (Eq.congr_left ((Ideal.quotientMulEquivQuotientProd_snd _ _ hc _).trans
      (Ideal.Quotient.factor_mk _ _)))

include hc in
/-- **Generators with a prescribed residue exist.** If `𝔮` and `𝔣` have coprime finite parts, every
residue unit `u` of `𝔮` is the residue of some totally positive `α` in `𝓞 K` congruent to one modulo
`𝔣.finitePart` and generating a nonzero ideal prime to `𝔮 * 𝔣`. -/
theorem exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq
    (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    ∃ (J : integralIdealsPrimeTo (𝔮 * 𝔣)) (α : 𝓞 K), (J : Ideal (𝓞 K)) = Ideal.span {α} ∧
      IsTotallyPositive (α : K) ∧ α - 1 ∈ 𝔣.finitePart ∧
        Ideal.Quotient.mk 𝔮.finitePart α = u := by
  -- A nonzero totally positive representative of the extension of `u` by one.
  obtain ⟨β, hβ⟩ :=
    Ideal.Quotient.mk_surjective (hc.extendResidueUnit u : 𝓞 K ⧸ (𝔮 * 𝔣).finitePart)
  obtain ⟨α, hα0, hαβ, hpos⟩ := exists_isTotallyPositive_sub_mem (𝔮 * 𝔣).finitePart_ne_bot β
  have hα : Ideal.Quotient.mk (𝔮 * 𝔣).finitePart α = hc.extendResidueUnit u :=
    (Ideal.Quotient.eq.mpr hαβ).trans hβ
  have hprime : (𝔮 * 𝔣).IsCoprimeTo (Ideal.span {α}) :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨by rwa [Ne, Ideal.span_singleton_eq_bot],
      Ideal.Quotient.isUnit_mk_iff.mp (hα ▸ (hc.extendResidueUnit u).isUnit)⟩
  obtain ⟨hu, hα₁⟩ := (hc.mk_eq_extendResidueUnit_iff u α).mp hα
  exact ⟨⟨_, Modulus.mem_integralIdealsPrimeTo.mpr hprime⟩, α, rfl, hpos,
    (Ideal.Quotient.mk_eq_one_iff_sub_mem α).mp hα₁, hu⟩

/-- Extension by one commutes with reduction of the varying factor. -/
@[simp] theorem finiteUnitsMap_extendResidueUnit (hr : IsCoprime 𝔯.finitePart 𝔣.finitePart)
    (h : (𝔮 * 𝔣).finitePart ∣ (𝔯 * 𝔣).finitePart) (u : (𝓞 K ⧸ 𝔯.finitePart)ˣ) :
    finiteUnitsMap h (extendResidueUnit hr u) =
      extendResidueUnit (hr.of_isCoprime_of_dvd_left
        (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h))
        (finiteUnitsMap (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h) u) := by
  have d := Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h
  rw [eq_extendResidueUnit_iff]
  constructor
  · rw [finiteUnitsMap_finiteUnitsMap, ← finiteUnitsMap_finiteUnitsMap d
      (Modulus.dvd_iff.mp (𝔯.dvd_mul_right 𝔣)).1, finiteUnitsMap_extendResidueUnit_left]
  · rw [finiteUnitsMap_finiteUnitsMap, finiteUnitsMap_extendResidueUnit_right]

end IsCoprime
