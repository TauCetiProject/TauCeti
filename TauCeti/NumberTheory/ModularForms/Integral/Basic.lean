/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import Mathlib.LinearAlgebra.FreeModule.PID

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Modular forms with integral `q`-expansions at every cusp

For a subring `R ⊆ ℂ` and an arithmetic subgroup `Γ` of determinant one, the forms of weight `k`
whose `q`-expansions at *every* cusp have all their coefficients in `R` form a `ℤ`-submodule
`ModularForm.integralAtCusps R Γ k` of `M_k(Γ)`. The cusp expansions are those of the translates
`f ∣ γ` for `γ ∈ SL₂(ℤ)` (`ModularForm.qExpansionAt`), so no choice of cusp representatives is
involved.

This is the integral structure of Deligne–Serre's lattice argument for the algebraicity of the
Hecke eigenvalues, which works in every weight, including weight one, where no cohomological
lattice is available. Integrality is required at all cusps, and not only at `∞`, because the
operators of that argument move the cusps: a diamond operator turns the expansion at one cusp
into the expansion at another, and so preserves the submodule; in Deligne–Serre the expansion of
`Tₚ f` at a cusp is likewise assembled from expansions of `f` at other cusps.

## Main definitions

* `TauCeti.ModularForm.integralAtCusps R Γ k`: the forms in `M_k(Γ)` whose `q`-expansions at
  every cusp have coefficients in `R`.

## Main results

* `TauCeti.ModularForm.integralAtCusps_inf`: integrality over an intersection of subrings is
  integrality over each of them.
* `TauCeti.ModularForm.mem_integralAtCusps_SL2Z_iff`,
  `TauCeti.ModularForm.mem_integralAtCusps_intCast_SL2Z_iff`: at level one (`𝒮ℒ`), cusp
  integrality reduces to `qExpansion 1` having coefficients in `R` (for `ℤ`, lying in the image of
  `ℤ⟦X⟧`).
* `TauCeti.ModularForm.mem_integralAtCusps_iff_qExpansion_coeff_mem`: on a group containing
  `Γ(N)`, integrality can be tested on the expansions of all the translates `f ∣ γ` at the
  single common period `N`.
* `TauCeti.ModularForm.restrict_mem_integralAtCusps_iff`: restriction to a smaller arithmetic
  subgroup preserves and reflects integrality at every cusp.
* `TauCeti.ModularForm.smul_mem_integralAtCusps`: the submodule is stable under scaling by `R`.
* `TauCeti.ModularForm.mul_mem_integralAtCusps`: products of integral forms are integral.
* `TauCeti.ModularForm.instFiniteIntegralAtCusps`, `TauCeti.ModularForm.instFreeIntegralAtCusps`:
  when `R` is a finitely generated abelian group, as is the ring of integers of a number field,
  the integral forms make up a finite free `ℤ`-module. Finiteness comes from the Sturm bound,
  which embeds them into finitely many copies of `R` through the first coefficients at `∞`.
* `TauCeti.ModularForm.diamondOp_mem_integralAtCusps`: on `Γ₁(N)` the integral forms are
  stable under the diamond operators.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Proposition 2.7.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularForm

variable (R : Subring ℂ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] [Γ.IsArithmetic] (k : ℤ)

/-- The modular forms of weight `k` on `Γ` whose `q`-expansions at every cusp have all their
coefficients in the subring `R` of `ℂ`, as a `ℤ`-submodule of `M_k(Γ)`. The expansion at the cusp
represented by `γ ∈ SL₂(ℤ)` is `ModularForm.qExpansionAt γ`. -/
noncomputable def integralAtCusps : Submodule ℤ (ModularForm Γ k) where
  carrier := {f | ∀ (γ : SL(2, ℤ)) (n : ℕ), (qExpansionAt γ f).coeff n ∈ R}
  add_mem' hf hg γ n := by simpa only [map_add] using R.add_mem (hf γ n) (hg γ n)
  zero_mem' γ n := by
    rw [map_zero, map_zero]
    exact R.zero_mem
  smul_mem' c f hf γ n := by
    rw [map_zsmul, map_zsmul]
    exact R.zsmul_mem (hf γ n) c

variable {R Γ k}

/-- Membership in the integral forms: every coefficient of every cusp expansion lies in `R`. -/
@[simp]
theorem mem_integralAtCusps_iff {f : ModularForm Γ k} :
    f ∈ integralAtCusps R Γ k ↔ ∀ (γ : SL(2, ℤ)) (n : ℕ), (qExpansionAt γ f).coeff n ∈ R :=
  Iff.rfl

/-- Integrality at every cusp over the intersection of two subrings of `ℂ` is integrality over
each of them. -/
@[simp]
theorem integralAtCusps_inf (R S : Subring ℂ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    [Γ.IsArithmetic] (k : ℤ) :
    integralAtCusps (R ⊓ S) Γ k = integralAtCusps R Γ k ⊓ integralAtCusps S Γ k := by
  ext f
  simp only [Submodule.mem_inf, mem_integralAtCusps_iff, Subring.mem_inf, forall_and]

/-- The coefficients at `∞` of an integral form lie in `R`. -/
theorem qExpansion_coeff_mem_of_mem_integralAtCusps {f : ModularForm Γ k}
    (hf : f ∈ integralAtCusps R Γ k) (n : ℕ) :
    (qExpansion Γ.strictWidthInfty f).coeff n ∈ R := by
  simpa only [qExpansionAt_one] using hf 1 n

/-- At level one (`Γ = 𝒮ℒ`), `SL₂(ℤ)` has a single cusp `∞` of width `1`, so a form lies in
`integralAtCusps R 𝒮ℒ k` if and only if every coefficient of `qExpansion 1 f` lies in `R`. -/
theorem mem_integralAtCusps_SL2Z_iff {f : ModularForm 𝒮ℒ k} :
    f ∈ integralAtCusps R 𝒮ℒ k ↔ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ R := by
  simp

/-- A level-one modular form is `ℤ`-integral at the cusp (`(Int.castRingHom ℂ).range`) if and only
if its `q`-expansion is the image of a formal power series in `ℤ⟦X⟧`. -/
theorem mem_integralAtCusps_intCast_SL2Z_iff {f : ModularForm 𝒮ℒ k} :
    f ∈ integralAtCusps (Int.castRingHom ℂ).range 𝒮ℒ k ↔
      ∃ P : PowerSeries ℤ, qExpansion 1 f = P.map (Int.castRingHom ℂ) := by
  rw [mem_integralAtCusps_SL2Z_iff]
  refine ⟨fun hf ↦ ⟨PowerSeries.mk fun n ↦ (hf n).choose, ?_⟩, ?_⟩
  · ext n
    simpa only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Int.coe_castRingHom] using
      (hf n).choose_spec.symm
  · rintro ⟨P, hP⟩ n
    rw [hP, PowerSeries.coeff_map]
    exact ⟨P.coeff n, rfl⟩

/-- **Integrality at a common period.** If `Γ` contains `Γ(N)`, a form is integral at every
cusp exactly when every translate `f ∣ γ` has its expansion at period `N` in `R`: at each cusp
that expansion is `qExpansionAt γ f` in a power of `q`. -/
theorem mem_integralAtCusps_iff_qExpansion_coeff_mem {N : ℕ} [NeZero N]
    (hΓ : (Γ(N) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) {f : ModularForm Γ k} :
    f ∈ integralAtCusps R Γ k ↔
      ∀ (γ : SL(2, ℤ)) (n : ℕ), (qExpansion N (translate f (mapGL ℝ γ))).coeff n ∈ R := by
  refine forall_congr' fun γ ↦ ?_
  obtain ⟨m, hm, he⟩ := exists_qExpansion_translate_eq_expand_qExpansionAt
    (Nat.pos_of_ne_zero (NeZero.ne N)) (natCast_mem_strictPeriods_conjAct_of_Gamma_le hΓ γ) f
  rw [he, PowerSeries.forall_coeff_expand_mem_iff]

section Restrict

variable {Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ'.HasDetOne] [Γ'.IsArithmetic]

/-- **Integrality at every cusp does not depend on the group.** For arithmetic subgroups
`Γ' ≤ Γ`, a form on `Γ` has all its cusp expansions in `R` exactly when its restriction to `Γ'`
does: at each cusp, the expansion for `Γ'` is the expansion for `Γ` in a power of `q`. -/
theorem restrict_mem_integralAtCusps_iff (h : Γ' ≤ Γ) {f : ModularForm Γ k} :
    ModularForm.restrict h f ∈ integralAtCusps R Γ' k ↔ f ∈ integralAtCusps R Γ k := by
  rw [mem_integralAtCusps_iff, mem_integralAtCusps_iff]
  refine forall_congr' fun γ ↦ ?_
  -- read both expansions at a common period, the integer cusp width of the conjugate of `Γ'`
  set Γ'γ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ'
  have : Γ'γ.IsArithmetic := by
    simpa [Γ'γ, ← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
      using Subgroup.IsArithmetic.conj Γ' (mapGL ℚ γ)⁻¹
  have hN := TauCeti.Subgroup.integerCuspWidth_mem_strictPeriods (𝒢 := Γ'γ)
  have hNΓ : (TauCeti.Subgroup.integerCuspWidth Γ'γ : ℝ) ∈
      (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr
      (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h (Subgroup.mem_strictPeriods_iff.mp hN))
  obtain ⟨m', hm', he'⟩ := exists_qExpansion_translate_eq_expand_qExpansionAt
    (TauCeti.Subgroup.integerCuspWidth_pos (𝒢 := Γ'γ)) hN (ModularForm.restrict h f)
  obtain ⟨m, hm, he⟩ := exists_qExpansion_translate_eq_expand_qExpansionAt
    (TauCeti.Subgroup.integerCuspWidth_pos (𝒢 := Γ'γ)) hNΓ f
  have heq : qExpansion (TauCeti.Subgroup.integerCuspWidth Γ'γ : ℝ)
      (translate (ModularForm.restrict h f) (mapGL ℝ γ)) =
        qExpansion (TauCeti.Subgroup.integerCuspWidth Γ'γ : ℝ) (translate f (mapGL ℝ γ)) := by
    rw [coe_translate, coe_translate, ModularForm.coe_restrict]
  rw [he', he] at heq
  rw [← PowerSeries.forall_coeff_expand_mem_iff hm'.ne', heq,
    PowerSeries.forall_coeff_expand_mem_iff]

end Restrict

/-- The integral forms are stable under scaling by elements of `R`. -/
theorem smul_mem_integralAtCusps {r : ℂ} (hr : r ∈ R) {f : ModularForm Γ k}
    (hf : f ∈ integralAtCusps R Γ k) : r • f ∈ integralAtCusps R Γ k := fun γ n ↦ by
  rw [map_smul, PowerSeries.coeff_smul, smul_eq_mul]
  exact R.mul_mem hr (hf γ n)

/-- The product of integral forms is integral. -/
theorem mul_mem_integralAtCusps {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    (hf : f ∈ integralAtCusps R Γ k₁) (hg : g ∈ integralAtCusps R Γ k₂) :
    f.mul g ∈ integralAtCusps R Γ (k₁ + k₂) := fun γ n ↦ by
  rw [qExpansionAt_mul, PowerSeries.coeff_mul]
  exact R.sum_mem fun x _ ↦ R.mul_mem (hf γ x.1) (hg γ x.2)

section Finite

variable (R Γ k)

/-- The first `sturmLength Γ k` coefficients at `∞` of an integral form, as elements of `R`. -/
private noncomputable def truncCoeffs : integralAtCusps R Γ k →ₗ[ℤ] Fin (sturmLength Γ k) → R where
  toFun f i := ⟨(qExpansionAt 1 (f : ModularForm Γ k)).coeff i, f.property 1 i⟩
  map_add' f g := by
    ext i
    simp [-qExpansionAt_one]
  map_smul' c f := by
    ext i
    simp [-qExpansionAt_one]

private theorem truncCoeffs_injective : Function.Injective (truncCoeffs R Γ k) :=
  fun f g h ↦ Subtype.ext <| eq_of_coeff_eq_of_lt_sturmLength _ _ fun i hi ↦ by
    simpa [truncCoeffs] using congrArg (fun F ↦ (F ⟨i, hi⟩ : ℂ)) h

/-- When `R` is a finitely generated abelian group, the integral forms make up a finitely
generated `ℤ`-module: by the Sturm bound they embed into finitely many copies of `R`. -/
instance instFiniteIntegralAtCusps [Module.Finite ℤ R] : Module.Finite ℤ (integralAtCusps R Γ k) :=
  Module.Finite.of_injective (truncCoeffs R Γ k) (truncCoeffs_injective R Γ k)

/-- When `R` is a finitely generated abelian group, the integral forms make up a free
`ℤ`-module of finite rank. -/
instance instFreeIntegralAtCusps [Module.Finite ℤ R] : Module.Free ℤ (integralAtCusps R Γ k) :=
  haveI : Module.IsTorsionFree ℤ (ModularForm Γ k) := Module.IsTorsionFree.trans ℂ
  inferInstance

end Finite

/-- On `Γ₁(N)` the integral forms are stable under the diamond operators, which permute the
cusp expansions. -/
theorem diamondOp_mem_integralAtCusps {N : ℕ} [NeZero N] (d : (ZMod N)ˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k) :
    diamondOp k d f ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k := fun γ n ↦ by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [qExpansionAt_diamondOp k d g hg]
  exact hf _ n

end TauCeti.ModularForm
