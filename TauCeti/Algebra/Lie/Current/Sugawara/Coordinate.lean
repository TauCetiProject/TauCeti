/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Coordinate
public import TauCeti.Algebra.Lie.Current.NormalOrder.Coordinate
public import TauCeti.Algebra.Lie.Current.Sugawara.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Coordinate changes of the Segal--Sugawara modes and of Sugawara characters

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ_L`,
and let `Û` be the completed enveloping algebra of the residue central extension of an invariant
symmetric form `Φ` at the central value `a`. A formal coordinate `φ` acts on `Û` by substituting `φ`
for `t` in the currents. The Segal--Sugawara mode `Sₙ` corresponds to the vector field `tⁿ⁺¹ ∂`,
whose pullback along `φ` is `v ∂` with `v = φⁿ⁺¹ / φ'`. If `2` and `3` are invertible in `K`, then

`φ · Sₙ = ∑ₚ vₚ₊₁ Sₚ + C Res (v {φ, t} dt)`,

where `{φ, t}` is the Schwarzian and `C` is a constant which depends on the level. For `Φ = c κ_L`
away from the critical level, the normalised modes `Lₙ = (1 - 2 a c)⁻¹ Sₙ` satisfy this law with
`C = -c_Vir / 12`, where `c_Vir` is the Sugawara central charge. At the critical level `2 a Φ = κ_L`
the modes `Sₙ` are central, and `C = dim L / 12`.

Consequently the critical-level Segal--Sugawara field transforms as a projective connection. Let `χ`
be a character of the center of `Û` with values in `K`, continuous for the discrete topology on `K`,
and let

`q_χ = (6 / dim L) ∑ₙ χ(Sₙ) t⁻ⁿ⁻²`.

This is a Laurent series: `Sₙ` tends to zero as `n → ∞`, so that `χ(Sₙ) = 0` for large `n`. A
coordinate change `φ` sends the modules with central character `χ` to those with the central
character `χ ∘ φ⁻¹` obtained by precomposition with the inverse of the action of `φ`. The
*coordinate character equation* on the Segal--Sugawara modes is

`q_(χ ∘ φ⁻¹) = (φ')² q_χ(φ) - (1/2) {φ, t}`.

The right-hand side is the change of coordinate of the `PGL₂`-oper with canonical coordinate `q_χ`
(`TauCeti.ProjectiveGeneralLinear.operCoordChange`). For `L = sl₂` the factor is `6 / dim L = 2`.
For the coordinate `u t` the Schwarzian vanishes, and the law is the scaling of `Sₙ` by `uⁿ`
(`TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut_homothety_sugawaraMode`).

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraOperCoordinate`: the Laurent series `q_χ` of a character `χ`
  of the center at the critical level, continuous for the discrete topology on `K`.

## Main results

* `TauCeti.CurrentAlgebra.hasSum_coordinateCompletedEnvelopingAut_sugawaraMode`: the coordinate
  change of `Sₙ` for every form `Φ` and every central value.
* `TauCeti.CurrentAlgebra.hasSum_coordinateCompletedEnvelopingAut_sugawaraVirasoro`: the coordinate
  change of the normalised modes, with the central charge.
* `TauCeti.CurrentAlgebra.hasSum_coordinateCompletedEnvelopingAut_sugawaraMode_of_critical`: the
  coordinate change of `Sₙ` at the critical level.
* `TauCeti.CurrentAlgebra.sugawaraOperCoordinate_eq_iff`: `q_χ` determines the values of `χ` on the
  Segal--Sugawara modes.
* `TauCeti.CurrentAlgebra.sugawaraOperCoordinate_comp_centerCongr_symm`: the coordinate character
  equation.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.5.7, for the transformation of the
  Segal--Sugawara field and its comparison with projective connections, and §4.3 for characters of
  the center at the critical level.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §8.2.
-/

public section

noncomputable section

open scoped LaurentSeries PowerSeries TensorProduct Topology
open HahnSeries (single)
open TauCeti.LaurentSeries (lattice substAlgEquiv substFormEquiv)

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

section Modes

variable [Invertible (2 : K)]

/-- **Coordinate changes of the Segal--Sugawara modes.** Let `v ∂` be the pullback along `φ` of the
vector field `tⁿ⁺¹ ∂`. The series `∑ₚ vₚ₊₁ Sₚ` converges in `Û`, and the coordinate change along `φ`
sends `Sₙ` to its sum plus `(a / 6) (∑ᵢ Φ(xᵢ, yᵢ)) Res (v {φ, t} dt)`, where `∑ᵢ xᵢ ⊗ yᵢ` is the
Killing Casimir tensor. This holds for every invariant symmetric form and every central value. -/
theorem hasSum_coordinateCompletedEnvelopingAut_sugawaraMode (h3 : (3 : K) ≠ 0)
    (φ : FormalCoordinate K) (n : ℤ) :
    HasSum (fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) •
        sugawaraMode Φ hΦ hΦs a p)
      (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv (sugawaraMode Φ hΦ hΦs a n) -
        algebraMap K (CompletedEnveloping Φ hΦ hΦs a)
          (a * TensorProduct.lift Φ (killingForm K L).casimir / 6 *
            (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1))) := by
  simp only [sugawaraMode_def]
  exact hasSum_coordinateCompletedEnvelopingAut_lift_normalOrderedMode_schwarzian h3 φ
    (toModuleHom_casimir_killingForm_eq_zero K L) n

/-- **Coordinate changes of the normalised Segal--Sugawara Virasoro modes.** For `Φ = c κ_L`, the
coordinate change along `φ` sends `Lₙ` to `∑ₚ vₚ₊₁ Lₚ - (c_Vir / 12) Res (v {φ, t} dt)`, where `v ∂`
is the pullback of `tⁿ⁺¹ ∂` and `c_Vir` is the Sugawara central charge. At `1 - 2 a c = 0`, where
`Lₙ` and `c_Vir` are totalised to zero, both sides vanish. -/
theorem hasSum_coordinateCompletedEnvelopingAut_sugawaraVirasoro (h3 : (3 : K) ≠ 0) {c : K}
    (h : Φ = c • killingForm K L) (φ : FormalCoordinate K) (n : ℤ) :
    HasSum (fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) •
        sugawaraVirasoro Φ hΦ hΦs a c p)
      (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv
          (sugawaraVirasoro Φ hΦ hΦs a c n) +
        algebraMap K (CompletedEnveloping Φ hΦ hΦs a) (sugawaraCentralCharge K L a c / 12 *
          (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1))) := by
  have hdim : TensorProduct.lift Φ (killingForm K L).casimir = c * Module.finrank K L := by
    rw [h, TensorProduct.lift_smul, LinearMap.smul_apply, lift_killingForm_casimir_eq_finrank,
      smul_eq_mul]
  have hmode := hasSum_coordinateCompletedEnvelopingAut_sugawaraMode (Φ := Φ) (hΦ := hΦ)
    (hΦs := hΦs) (a := a) h3 φ n
  rw [hdim] at hmode
  convert hmode.const_smul (1 - 2 * a * c)⁻¹ using 1
  · simp only [sugawaraVirasoro_def, smul_comm (1 - 2 * a * c)⁻¹]
  · set r := (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1)
    have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
    have h6 : 2 * (12 : K)⁻¹ = 6⁻¹ := by
      rw [show (12 : K) = 2 * 6 by norm_num]
      field_simp
    have hr : sugawaraCentralCharge K L a c / 12 * r =
        -((1 - 2 * a * c)⁻¹ * (a * (c * Module.finrank K L) / 6 * r)) := by
      rw [sugawaraCentralCharge_def]
      linear_combination (-(a * c * (1 - 2 * a * c)⁻¹ * Module.finrank K L) * r) * h6
    simp only [sugawaraVirasoro_def, hr, map_smul, map_neg, ← sub_eq_add_neg, smul_sub,
      map_mul, ← Algebra.smul_def]

end Modes

section Critical

variable (h : (2 * a) • Φ = killingForm K L)

include h in
/-- **Coordinate changes of the Segal--Sugawara modes at the critical level** `2 a Φ = κ_L`. The
coordinate change along `φ` sends the central element `Sₙ` to
`∑ₚ vₚ₊₁ Sₚ + (dim L / 12) Res (v {φ, t} dt)`, where `v ∂` is the pullback of `tⁿ⁺¹ ∂`. -/
theorem hasSum_coordinateCompletedEnvelopingAut_sugawaraMode_of_critical [Invertible (2 : K)]
    (h3 : (3 : K) ≠ 0) (φ : FormalCoordinate K) (n : ℤ) :
    HasSum (fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) •
        sugawaraMode Φ hΦ hΦs a p)
      (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv (sugawaraMode Φ hΦ hΦs a n) -
        algebraMap K (CompletedEnveloping Φ hΦ hΦs a) (Module.finrank K L / 12 *
          (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1))) := by
  have hdim : 2 * (a * TensorProduct.lift Φ (killingForm K L).casimir) = Module.finrank K L := by
    rw [← mul_assoc, ← smul_eq_mul, ← LinearMap.smul_apply, ← TensorProduct.lift_smul, h,
      lift_killingForm_casimir_eq_finrank]
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  convert hasSum_coordinateCompletedEnvelopingAut_sugawaraMode h3 φ n using 4
  rw [← hdim, show (12 : K) = 2 * 6 by norm_num]
  field_simp

variable [TopologicalSpace K] [DiscreteTopology K]
  (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K) (hχ : Continuous χ)

/-- **The oper coordinate of a character of the center.** At the critical level `2 a Φ = κ_L`, the
Laurent series `q_χ = (6 / dim L) ∑ₙ χ(Sₙ) t⁻ⁿ⁻²` of a character `χ` of the center of `Û`,
continuous for the discrete topology on `K`. Continuity gives `χ(Sₙ) = 0` for large `n`, since `Sₙ`
tends to zero. When `2` and `dim L` are nonzero in `K`, the factor `6 / dim L` makes `q_χ` transform
under changes of coordinate as the canonical coordinate of a `PGL₂`-oper
(`TauCeti.CurrentAlgebra.sugawaraOperCoordinate_comp_centerCongr_symm`). -/
def sugawaraOperCoordinate : K⸨X⸩ :=
  HahnSeries.ofSuppBddBelow
    (fun j ↦ 6 / Module.finrank K L * χ ⟨_, sugawaraMode_mem_center h (-j - 2)⟩) <| by
    have h0 : {z | χ z = 0} ∈ 𝓝 0 := hχ.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {(0 : K)}).mem_nhds (by simp))
    obtain ⟨u, hu, hu'⟩ := mem_nhds_subtype _ _ _ |>.1 h0
    obtain ⟨N, -, hN⟩ := (hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).mem_iff.1 hu
    refine ⟨-(2 * N), fun j hj ↦ not_lt.1 fun hlt ↦ hj ?_⟩
    have hS : sugawaraMode Φ hΦ hΦs a (-j - 2) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N := by
      rw [sugawaraMode_def]
      exact lift_normalOrderedMode_mem_completedOrderLeftIdeal _ (by omega)
    have hzero : χ ⟨_, sugawaraMode_mem_center h (-j - 2)⟩ = 0 := hu' (hN hS)
    simp only [hzero, mul_zero]

/-- The coefficient of `t⁻ⁿ⁻²` in `q_χ` is `(6 / dim L) χ(Sₙ)`. -/
@[simp]
theorem coeff_sugawaraOperCoordinate (j : ℤ) :
    (sugawaraOperCoordinate h χ hχ).coeff j =
      6 / Module.finrank K L * χ ⟨_, sugawaraMode_mem_center h (-j - 2)⟩ := by
  simp [sugawaraOperCoordinate]

/-- **`q_χ` determines `χ` on the Segal--Sugawara modes.** If `6 / dim L` is nonzero in `K`, two
characters, continuous for the discrete topology on `K`, have the same oper coordinate exactly when
they agree on every `Sₙ`. -/
theorem sugawaraOperCoordinate_eq_iff (h6 : (6 : K) ≠ 0) (hL : (Module.finrank K L : K) ≠ 0)
    {χ₁ χ₂ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K}
    (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) :
    sugawaraOperCoordinate h χ₁ hχ₁ = sugawaraOperCoordinate h χ₂ hχ₂ ↔
      ∀ n, χ₁ ⟨_, sugawaraMode_mem_center h n⟩ = χ₂ ⟨_, sugawaraMode_mem_center h n⟩ := by
  simp only [HahnSeries.ext_iff, funext_iff, coeff_sugawaraOperCoordinate,
    mul_right_inj' (div_ne_zero h6 hL)]
  refine ⟨fun H n ↦ ?_, fun H j ↦ H _⟩
  have hn : -(-n - 2) - 2 = n := by ring
  simpa only [hn] using H (-n - 2)

variable {χ}

/-- In characteristic three the factor `6 / dim L` vanishes, and with it every oper coordinate. -/
private theorem sugawaraOperCoordinate_eq_zero_of_three_eq_zero (h3 : (3 : K) = 0) :
    sugawaraOperCoordinate h χ hχ = 0 := by
  ext j
  rw [coeff_sugawaraOperCoordinate, show (6 : K) = 2 * 3 by norm_num, h3]
  simp

omit [DiscreteTopology K] in
include hχ in
/-- The value of `χ` on `Sₙ` in terms of the values of `χ' = χ ∘ φ⁻¹` on the Segal--Sugawara modes:
the image under `χ'` of the coordinate change of `Sₙ`. -/
private theorem hasSum_comp_centerCongr_symm_sugawaraMode [Invertible (2 : K)]
    (h3 : (3 : K) ≠ 0) (φ : FormalCoordinate K) (n : ℤ) :
    HasSum (fun p : ℤ ↦ (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (p + 1) *
        (χ.comp (Subalgebra.centerCongr
          (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv).symm).toAlgHom)
            ⟨_, sugawaraMode_mem_center h p⟩)
      (χ ⟨_, sugawaraMode_mem_center h n⟩ - Module.finrank K L / 12 *
        (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1)) := by
  have hmode := hasSum_coordinateCompletedEnvelopingAut_sugawaraMode_of_critical (hΦ := hΦ)
    (hΦs := hΦs) h h3 φ n
  set v : K⸨X⸩ := substFormEquiv (-1) φ (single (n + 1) 1)
  set β := coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv
  set χ' := χ.comp (Subalgebra.centerCongr β.symm).toAlgHom
  let z (p : ℤ) : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) :=
    ⟨_, sugawaraMode_mem_center h p⟩
  -- The coordinate change of `Sₙ`, as an identity in the center.
  have hcenter : HasSum (fun p : ℤ ↦ v.coeff (p + 1) • z p) (Subalgebra.centerCongr β (z n) -
      algebraMap K _ (Module.finrank K L / 12 * (v * φ.schwarzian).coeff (-1))) := by
    -- Stated for `β`, since `simp` does not match the ring instances of the general lemma with
    -- those of `CompletedEnveloping`.
    have hβ (x : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
        (Subalgebra.centerCongr β x : CompletedEnveloping Φ hΦ hΦs a) = β x :=
      Subalgebra.centerCongr_apply_coe β x
    refine (Topology.IsInducing.subtypeVal.hasSum_iff
      (g := (Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)).val) _ _).1 ?_
    convert hmode using 1
    · funext p
      simp [z]
    · simp [z, hβ]
  have hz : χ' (Subalgebra.centerCongr β (z n)) = χ (z n) := by
    simp only [χ', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← Subalgebra.symm_centerCongr,
      AlgEquiv.symm_apply_apply]
  convert hcenter.map χ'
    (continuous_comp_centerCongr_coordinateCompletedEnvelopingAut_symm hχ φ.substAlgEquiv) using 1
  · exact funext fun p ↦ (χ'.toLinearMap.map_smul (v.coeff (p + 1)) (z p)).symm
  · rw [map_sub, AlgHom.commutes, hz, Algebra.algebraMap_self_apply]

/-- **The coordinate character equation on the Segal--Sugawara modes.** Let `χ` be a character of
the center of `Û` at the critical level, continuous for the discrete topology on `K`, and let `2`
and `dim L` be nonzero in `K`. The oper coordinate of the character `χ ∘ φ⁻¹`, the central character
of the modules with central character `χ` after the change of coordinate `φ`, is the change of
coordinate `(φ')² q_χ(φ) - (1/2) {φ, t}` of the `PGL₂`-oper with coordinate `q_χ`. -/
theorem sugawaraOperCoordinate_comp_centerCongr_symm [Invertible (2 : K)]
    (hL : (Module.finrank K L : K) ≠ 0) (φ : FormalCoordinate K) :
    sugawaraOperCoordinate h _
        (continuous_comp_centerCongr_coordinateCompletedEnvelopingAut_symm hχ φ.substAlgEquiv) =
      ProjectiveGeneralLinear.operCoordChange φ (sugawaraOperCoordinate h χ hχ) := by
  -- In characteristic three both sides vanish.
  by_cases h3 : (3 : K) = 0
  · rw [sugawaraOperCoordinate_eq_zero_of_three_eq_zero h _ h3,
      sugawaraOperCoordinate_eq_zero_of_three_eq_zero h hχ h3,
      ProjectiveGeneralLinear.operCoordChange_apply, φ.schwarzian_eq_zero_of_three_eq_zero h3,
      map_zero, mul_zero, sub_zero]
  set q' := sugawaraOperCoordinate h _
    (continuous_comp_centerCongr_coordinateCompletedEnvelopingAut_symm hχ φ.substAlgEquiv) with hq
  rw [← Equiv.symm_apply_eq]
  set r := (ProjectiveGeneralLinear.operCoordChange φ).symm q'
  have hr : q' + HahnSeries.C ⅟(2 : K) * φ.schwarzian = substFormEquiv 2 φ r := by
    have hrq : ProjectiveGeneralLinear.operCoordChange φ r = q' := Equiv.apply_symm_apply _ _
    rw [← hrq, ProjectiveGeneralLinear.operCoordChange_apply, sub_add_cancel]
  ext j
  set v : K⸨X⸩ := substFormEquiv (-1) φ (single (-j - 2 + 1) 1)
  -- The coefficient of `r` is a residue, which may be computed after pulling back along `φ`.
  have hrj : r.coeff j = (v * q').coeff (-1) + ⅟(2 : K) * (v * φ.schwarzian).coeff (-1) := by
    have h1 : r.coeff j = (single (-j - 2 + 1) 1 * r).coeff (-1) := by
      rw [HahnSeries.coeff_single_mul, one_mul]
      congr 1
      ring
    rw [h1, ← LaurentSeries.coeff_neg_one_substFormEquiv_mul_substFormEquiv
        (show (-1 : ℤ) + 2 = 1 by norm_num) φ, ← hr,
      HahnSeries.C_mul_eq_smul, mul_add, mul_smul_comm, HahnSeries.coeff_add,
      HahnSeries.coeff_smul, smul_eq_mul]
  -- The first residue is given by the values of `χ ∘ φ⁻¹` on the Segal--Sugawara modes.
  have hval : (v * q').coeff (-1) = 6 / Module.finrank K L *
      (χ ⟨_, sugawaraMode_mem_center h (-j - 2)⟩ -
        Module.finrank K L / 12 * (v * φ.schwarzian).coeff (-1)) := by
    refine ((Equiv.addRight (1 : ℤ)).hasSum_iff.2
      (LaurentSeries.hasSum_coeff_mul v q' (-1))).unique ?_
    convert (hasSum_comp_centerCongr_symm_sugawaraMode h hχ h3 φ (-j - 2)).mul_left
      (6 / Module.finrank K L : K) using 2 with p
    have hp : -(-1 - (p + 1)) - 2 = p := by ring
    simp only [Function.comp_apply, Equiv.coe_addRight, hq, coeff_sugawaraOperCoordinate, hp]
    ring
  have hconst : 6 / (Module.finrank K L : K) * (Module.finrank K L / 12) = ⅟(2 : K) := by
    have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
    rw [invOf_eq_inv, show (12 : K) = 2 * 3 * 2 by norm_num, show (6 : K) = 2 * 3 by norm_num]
    field_simp
  rw [hrj, hval, coeff_sugawaraOperCoordinate]
  linear_combination -(v * φ.schwarzian).coeff (-1) * hconst

end Critical

end TauCeti.CurrentAlgebra
