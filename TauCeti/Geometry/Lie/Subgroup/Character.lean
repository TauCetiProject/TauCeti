/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Geometry.Lie.Subgroup.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.Trotter

/-!
# Linear functionals induced by continuous positive real characters

Let `R` be a finite-dimensional real normed algebra and `H ≤ Rˣ` a closed subgroup. Any continuous
positive real character `φ : H →ₜ* Multiplicative ℝ` differentiates along one-parameter subgroups
`t ↦ expUnit (t • Y)` to an `ℝ`-linear functional `Subgroup.linearMapOfContinuousMonoidHom` on
`H.linearLieSubalgebra` that is `Ad(H)`-invariant and vanishes on the derived ideal `[𝔥, 𝔥]`.

## Main results

* `Subgroup.linearMapOfContinuousMonoidHom`: the induced `ℝ`-linear functional
  `Y ↦ Multiplicative.toAdd (φ (expUnitMem hH Y))` on `H.linearLieSubalgebra`.
* `Subgroup.linearMapOfContinuousMonoidHom_apply`: evaluation formula.
* `Subgroup.linearMapOfContinuousMonoidHom_conj`: `Ad(H)`-invariance.
* `Subgroup.linearMapOfContinuousMonoidHom_bracket_eq_zero`,
  `Subgroup.linearMapOfContinuousMonoidHom_eq_zero_of_mem_derivedSeries`: vanishing on Lie
  brackets and on the derived ideal `[𝔥, 𝔥]`.
-/

public section

open Manifold NormedSpace

open scoped Manifold

noncomputable section

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {H : Subgroup Rˣ}

local instance finiteDimensionalCompleteSpaceCharacter : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

private theorem toAdd_expUnit_smul (hH : IsClosed (H : Set Rˣ))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) (Y : H.linearLieSubalgebra) (t : ℝ) :
    Multiplicative.toAdd (φ (H.expUnitMem hH (t • Y))) =
      t * Multiplicative.toAdd (φ (H.expUnitMem hH Y)) := by
  let gY : ℝ →+ ℝ :=
    { toFun s := Multiplicative.toAdd (φ (H.expUnitMem hH (s • Y)))
      map_zero' := by
        have h0 : H.expUnitMem hH ((0 : ℝ) • Y) = 1 := Subtype.ext (by simp)
        rw [h0, map_one, toAdd_one]
      map_add' s u := by
        have hexp : H.expUnitMem hH ((s + u) • Y) =
            H.expUnitMem hH (s • Y) * H.expUnitMem hH (u • Y) := Subtype.ext <| by
          simpa [add_smul, SetLike.val_smul] using TauCeti.expUnit_add_smul (Y : R) s u
        rw [hexp, map_mul, toAdd_mul] }
  have hgYcont : Continuous gY :=
    (continuous_toAdd.comp φ.continuous).comp <| continuous_induced_rng.2 <| by
      simpa only [Function.comp_def, coe_expUnitMem, SetLike.val_smul] using
        TauCeti.continuous_expUnit.comp
          (continuous_smul.comp (continuous_id'.prodMk continuous_const))
  have hsmul : (gY.toRealLinearMap hgYcont) (t • 1) = t • (gY.toRealLinearMap hgYcont) 1 :=
    map_smul _ t 1
  rw [AddMonoidHom.coe_toRealLinearMap, smul_eq_mul, mul_one, smul_eq_mul] at hsmul
  simpa [gY] using hsmul

private theorem toAdd_expUnit_add (hH : IsClosed (H : Set Rˣ))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) (X₁ Y₁ : H.linearLieSubalgebra) :
    Multiplicative.toAdd (φ (H.expUnitMem hH (X₁ + Y₁))) =
      Multiplicative.toAdd (φ (H.expUnitMem hH X₁)) +
        Multiplicative.toAdd (φ (H.expUnitMem hH Y₁)) := by
  let eLie := _root_.unitsLieAlgebraEquiv (R := R)
  have htrotter := _root_.tendsto_lieExp_smul_mul_lieExp_smul_pow
    (I := 𝓘(ℝ, R)) (G := Rˣ) (eLie.symm (X₁ : R)) (eLie.symm (Y₁ : R)) 1
  have htrotter_coe : Filter.Tendsto (fun m : ℕ ↦
      (TauCeti.expUnit ((1 / (m : ℝ)) • (X₁ : R)) *
        TauCeti.expUnit ((1 / (m : ℝ)) • (Y₁ : R))) ^ m)
      Filter.atTop (nhds (TauCeti.expUnit ((X₁ : R) + (Y₁ : R)))) := by
    simpa only [← map_smul, ← map_add, _root_.lieExp_eq_expUnit, eLie,
      LinearEquiv.apply_symm_apply, one_smul] using htrotter
  have hsub : Filter.Tendsto (fun m : ℕ ↦
      (H.expUnitMem hH ((1 / (m : ℝ)) • X₁) * H.expUnitMem hH ((1 / (m : ℝ)) • Y₁)) ^ m)
      Filter.atTop (nhds (H.expUnitMem hH (X₁ + Y₁))) :=
    tendsto_subtype_rng.2 (by simpa [SetLike.val_smul] using htrotter_coe)
  have hψtendsto := ((continuous_toAdd.comp φ.continuous).tendsto _).comp hsub
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      Multiplicative.toAdd (φ ((H.expUnitMem hH ((1 / (m : ℝ)) • X₁) *
        H.expUnitMem hH ((1 / (m : ℝ)) • Y₁)) ^ m)) =
        Multiplicative.toAdd (φ (H.expUnitMem hH X₁)) +
          Multiplicative.toAdd (φ (H.expUnitMem hH Y₁)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    rw [map_pow, toAdd_pow, map_mul, toAdd_mul, nsmul_eq_mul,
      toAdd_expUnit_smul hH φ X₁ (1 / (m : ℝ)), toAdd_expUnit_smul hH φ Y₁ (1 / (m : ℝ))]
    field_simp [hm0]
  exact tendsto_nhds_unique hψtendsto (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

variable (H) in
/-- Given a closed subgroup `H ≤ Rˣ` and a continuous homomorphism `φ : H →ₜ* Multiplicative ℝ`,
the induced `ℝ`-linear functional `Y ↦ Multiplicative.toAdd (φ (expUnitMem hH Y))` on
`H.linearLieSubalgebra`. -/
def linearMapOfContinuousMonoidHom (hH : IsClosed (H : Set Rˣ))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) :
    H.linearLieSubalgebra →ₗ[ℝ] ℝ where
  toFun Y := Multiplicative.toAdd (φ (H.expUnitMem hH Y))
  map_add' := toAdd_expUnit_add hH φ
  map_smul' c Y := by
    simpa only [smul_eq_mul, RingHom.id_apply] using toAdd_expUnit_smul hH φ Y c

/-- Evaluating `H.linearMapOfContinuousMonoidHom` at `Y ∈ H.linearLieSubalgebra`. -/
@[simp]
theorem linearMapOfContinuousMonoidHom_apply (hH : IsClosed (H : Set Rˣ))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) (Y : H.linearLieSubalgebra) :
    H.linearMapOfContinuousMonoidHom hH φ Y = Multiplicative.toAdd (φ (H.expUnitMem hH Y)) := by
  rfl

/-- `H.linearMapOfContinuousMonoidHom hH φ` is `Ad(H)`-invariant. -/
theorem linearMapOfContinuousMonoidHom_conj (hH : IsClosed (H : Set Rˣ))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) {h : Rˣ} (hh : h ∈ H)
    (Y : H.linearLieSubalgebra) :
    H.linearMapOfContinuousMonoidHom hH φ
        ⟨(h : R) * Y * ((h⁻¹ : Rˣ) : R), H.conj_mem_linearLieSubalgebra hh Y.property⟩ =
      H.linearMapOfContinuousMonoidHom hH φ Y := by
  simp only [linearMapOfContinuousMonoidHom_apply]
  have hexp : H.expUnitMem hH
      ⟨(h : R) * Y * ((h⁻¹ : Rˣ) : R), H.conj_mem_linearLieSubalgebra hh Y.property⟩ =
      ⟨h, hh⟩ * H.expUnitMem hH Y * (⟨h, hh⟩ : H)⁻¹ :=
    Subtype.ext (by
      simp only [coe_expUnitMem, Subgroup.coe_mul, InvMemClass.coe_inv,
        TauCeti.expUnit_units_conj])
  rw [hexp]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  ring

/-- `H.linearMapOfContinuousMonoidHom hH φ` vanishes on Lie brackets in `H.linearLieSubalgebra`. -/
theorem linearMapOfContinuousMonoidHom_bracket_eq_zero (hH : IsClosed (H : Set Rˣ))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) (X₁ Y₁ : H.linearLieSubalgebra) :
    H.linearMapOfContinuousMonoidHom hH φ ⁅X₁, Y₁⁆ = 0 := by
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl H.linearLieSubalgebra.toSubmodule
  let L : R →ₗ[ℝ] ℝ := (H.linearMapOfContinuousMonoidHom hH φ).comp
    (H.linearLieSubalgebra.toSubmodule.projectionOnto T hcompl)
  have hL_apply (Y : H.linearLieSubalgebra) :
      L Y = H.linearMapOfContinuousMonoidHom hH φ Y :=
    congrArg (fun u : H.linearLieSubalgebra.toSubmodule ↦
      H.linearMapOfContinuousMonoidHom hH φ ⟨u.val, u.property⟩)
      (Submodule.projectionOnto_apply_left hcompl ⟨Y.val, Y.property⟩)
  have heq : L ((X₁ : R) * Y₁ - Y₁ * X₁) = 0 := by
    refine TauCeti.continuousLinearMap_commutator_eq_zero_of_conj_exp
      L.toContinuousLinearMap X₁ Y₁ fun s ↦ ?_
    have hexp_mem : TauCeti.expUnit (s • (X₁ : R)) ∈ H :=
      expUnit_mem_of_mem_linearLieSubalgebra hH (H.linearLieSubalgebra.smul_mem s X₁.property)
    have hconj_mem : NormedSpace.exp (s • (X₁ : R)) * Y₁ *
        NormedSpace.exp (s • (-X₁ : R)) ∈ H.linearLieSubalgebra := by
      simpa only [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, smul_neg] using
        H.conj_mem_linearLieSubalgebra hexp_mem Y₁.property
    have hLconj :
        L (NormedSpace.exp (s • (X₁ : R)) * Y₁ * NormedSpace.exp (s • (-X₁ : R))) =
          H.linearMapOfContinuousMonoidHom hH φ Y₁ := by
      rw [hL_apply ⟨NormedSpace.exp (s • (X₁ : R)) * Y₁ * NormedSpace.exp (s • (-X₁ : R)),
        hconj_mem⟩]
      simpa only [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, smul_neg] using
        linearMapOfContinuousMonoidHom_conj hH φ hexp_mem Y₁
    exact hLconj.trans (hL_apply Y₁).symm
  rw [← Ring.lie_def, ← LieSubalgebra.coe_bracket, hL_apply ⁅X₁, Y₁⁆] at heq
  exact heq

/-- `H.linearMapOfContinuousMonoidHom hH φ` vanishes on the derived ideal `[𝔥, 𝔥]`. -/
theorem linearMapOfContinuousMonoidHom_eq_zero_of_mem_derivedSeries
    (hH : IsClosed (H : Set Rˣ)) (φ : ContinuousMonoidHom H (Multiplicative ℝ))
    {d : H.linearLieSubalgebra} (hd : d ∈ LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1) :
    H.linearMapOfContinuousMonoidHom hH φ d = 0 := by
  let I : LieIdeal ℝ H.linearLieSubalgebra :=
    { toSubmodule := LinearMap.ker (H.linearMapOfContinuousMonoidHom hH φ)
      lie_mem := fun {x y} _ ↦ linearMapOfContinuousMonoidHom_bracket_eq_zero hH φ x y }
  have hle : LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1 ≤ I := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    exact linearMapOfContinuousMonoidHom_bracket_eq_zero hH φ a b
  exact hle hd

end Subgroup
