/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.NumberTheory.ModularForms.Integral.Hecke.Pairing
public import TauCeti.NumberTheory.ModularForms.Integral.Nebentypus

import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import TauCeti.RingTheory.MvPowerSeries.BaseChange
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Scalar extension of the coefficient-integral cusp lattice

The integral cusp lattice of a fixed nebentypus is full in the coefficient-rational
space over the fraction field. Its Fourier expansion extends to any coefficient algebra
and commutes with coefficient change. Over a quotient by a principal ideal, the
base-changed expansion is injective by saturation of the lattice. This applies in
particular to the residue field of a discrete valuation ring.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*,
  Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §2.6 and Proposition 2.7.
-/

public noncomputable section

open HeckeRing.GL2 CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Pointwise TensorProduct

namespace TauCeti.CuspForm

variable {N : ℕ} {K : IntermediateField ℚ ℂ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
variable (O : Subring ℂ)

/-- The positive integral Fourier coefficients at infinity determine an integral cusp form. -/
theorem charIntegral_ext {f g : charIntegral O k χ}
    (h : ∀ n : ℕ, 0 < n → (qExpansionCharIntegralₗ O k χ f).coeff n =
      (qExpansionCharIntegralₗ O k χ g).coeff n) : f = g := by
  refine qExpansionCharIntegralₗ_injective (PowerSeries.ext fun n ↦ ?_)
  obtain rfl | hn := n.eq_zero_or_pos
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_qExpansionCharIntegralₗ]
  · exact h n hn

section FractionField

variable [Algebra O K] [IsScalarTower O K ℂ]

/-- The actions of a coefficient ring and field on cusp forms agree through their embeddings
in `ℂ`. -/
scoped instance isScalarTower_subring_intermediateField :
    IsScalarTower O K (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  IsScalarTower.to₁₂₄ O K ℂ _

/-- The integral cusp lattice embeds in the coefficient-rational space when the coefficient
ring is contained in the coefficient field. -/
def charIntegralToCharDefinedOverₗ : charIntegral O k χ →ₗ[O] charDefinedOver K k χ :=
  Submodule.inclusion (show _ ≤ (charDefinedOver K k χ).restrictScalars O from fun _ hf ↦
    mem_charDefinedOver_of_mem_charIntegral (K := K) (fun z hz ↦ by
      have hr := (algebraMap O K (⟨z, hz⟩ : O)).property
      rw [← IntermediateField.algebraMap_apply, ← IsScalarTower.algebraMap_apply O K ℂ,
        Algebra.algebraMap_ofSubsemiring_apply] at hr
      exact hr) hf)

/-- Inclusion in the coefficient-rational space leaves the underlying cusp form unchanged. -/
@[simp]
theorem coe_charIntegralToCharDefinedOverₗ_apply (f : charIntegral O k χ) :
    (charIntegralToCharDefinedOverₗ (K := K) O f).val = f.val := by
  unfold charIntegralToCharDefinedOverₗ
  exact Submodule.coe_inclusion _ f

/-- The inclusion of the integral lattice into the coefficient-rational space is injective. -/
theorem charIntegralToCharDefinedOverₗ_injective :
    Function.Injective (charIntegralToCharDefinedOverₗ (K := K) (k := k) (χ := χ) O) := by
  unfold charIntegralToCharDefinedOverₗ
  exact Submodule.inclusion_injective _

/-- A coefficient-rational form is in the image of the integral lattice exactly when its
Fourier coefficients lie in `O`. -/
theorem mem_range_charIntegralToCharDefinedOverₗ_iff (f : charDefinedOver K k χ) :
    f ∈ (charIntegralToCharDefinedOverₗ O).range ↔ ∀ n, (qExpansion 1 f.val).coeff n ∈ O := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [coe_charIntegralToCharDefinedOverₗ_apply]
    exact (mem_charIntegral_iff.mp g.property).2
  · intro hf
    refine ⟨⟨f.val, mem_charIntegral_iff.mpr ⟨(mem_charDefinedOver_iff.mp f.property).2, hf⟩⟩, ?_⟩
    exact Subtype.ext (coe_charIntegralToCharDefinedOverₗ_apply O _)

/-- Including an integral form in the complex character space through the rational space
agrees with the direct inclusion. -/
@[simp]
theorem charDefinedOverInclusion_charIntegralToCharDefinedOverₗ_apply (f : charIntegral O k χ) :
    charDefinedOverInclusion K k χ (charIntegralToCharDefinedOverₗ O f) =
      charIntegralInclusion O k χ f := by
  apply Subtype.ext
  rw [coe_charDefinedOverInclusion_apply, coe_charIntegralToCharDefinedOverₗ_apply,
    coe_charIntegralInclusion_apply]

/-- The integral coefficient maps to the corresponding coefficient in the field. -/
theorem algebraMap_coeff_qExpansionCharIntegralₗ (n : ℕ) (f : charIntegral O k χ) :
    algebraMap O K ((qExpansionCharIntegralₗ O k χ f).coeff n) =
      qExpansionCoeffCharDefinedOverₗ n (charIntegralToCharDefinedOverₗ O f) := by
  apply FaithfulSMul.algebraMap_injective K ℂ
  rw [← IsScalarTower.algebraMap_apply O K ℂ, Algebra.algebraMap_ofSubsemiring_apply,
    IntermediateField.algebraMap_apply, coe_coeff_qExpansionCharIntegralₗ_apply,
    coe_qExpansionCoeffCharDefinedOverₗ_apply, coe_charIntegralToCharDefinedOverₗ_apply]

/-- The image of the integral cusp lattice spans the coefficient-rational space over the
fraction field. -/
theorem span_range_charIntegralToCharDefinedOverₗ [NeZero N] [IsFractionRing O K] :
    Submodule.span K
      ((charIntegralToCharDefinedOverₗ (K := K) (k := k) (χ := χ) O).range :
        Set (charDefinedOver K k χ)) = ⊤ := by
  refine (Submodule.span_eq_top_iff_forall_exists_smul_mem (F := K)
    (nonZeroDivisors O)).mpr fun f ↦ ?_
  obtain ⟨d, hd, hclear⟩ := exists_ne_zero_smul_qExpansionCoeffDefinedOverₗ_isInteger O
    (Submodule.inclusion charDefinedOver_le_definedOver f)
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd,
    (mem_range_charIntegralToCharDefinedOverₗ_iff O _).mpr fun n ↦ ?_⟩
  have hn : IsLocalization.IsInteger O (qExpansionCoeffCharDefinedOverₗ n (d • f)) := by
    rw [LinearMap.map_smul_of_tower, ← qExpansionCoeffDefinedOverₗ_inclusion_apply]
    exact hclear n
  obtain ⟨r, hr⟩ := hn
  rw [← coe_qExpansionCoeffCharDefinedOverₗ_apply, ← hr, ← IntermediateField.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply O K ℂ, Algebra.algebraMap_ofSubsemiring_apply]
  exact r.property

/-- A finitely generated integral cusp lattice has full image in the coefficient-rational
cusp space over the fraction field. -/
instance isFullLattice_range_charIntegralToCharDefinedOverₗ
    [NeZero N] [IsFractionRing O K] [Module.Finite O (charIntegral O k χ)] :
    (charIntegralToCharDefinedOverₗ (K := K) (k := k) (χ := χ) O).range.IsFullLattice K where
  toIsLattice := Submodule.IsLattice.of_fg K (Submodule.fg_range _)
  span_eq_top := span_range_charIntegralToCharDefinedOverₗ O

/-- Inclusion in the coefficient-rational space intertwines the integral and rational
Hecke actions. -/
@[simp]
theorem charIntegralToCharDefinedOverₗ_heckeTCharIntegral_apply [NeZero N]
    (hχ : ∀ u, (χ u : ℂ) ∈ O) (n : ℕ) (f : charIntegral O k χ) :
    charIntegralToCharDefinedOverₗ O (heckeTCharIntegral O k χ hχ n f) =
      heckeTCharDefinedOver K k χ n (charIntegralToCharDefinedOverₗ O f) := by
  apply Subtype.ext
  rw [coe_charIntegralToCharDefinedOverₗ_apply, coe_heckeTCharIntegral_apply,
    coe_heckeTCharDefinedOver_apply, charDefinedOverInclusion_charIntegralToCharDefinedOverₗ_apply]

end FractionField

section Hecke

variable [NeZero N]

/-- For coprime indices `m` and `n` with `n ≠ 0`, the `m`-th coefficient of `T_n f` is the
`(m * n)`-th coefficient of `f`. -/
theorem coeff_qExpansionCharIntegralₗ_heckeTCharIntegral_of_coprime
    (hχ : ∀ u, (χ u : ℂ) ∈ O) {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (f : charIntegral O k χ) :
    (qExpansionCharIntegralₗ O k χ (heckeTCharIntegral O k χ hχ n f)).coeff m =
      (qExpansionCharIntegralₗ O k χ f).coeff (m * n) := by
  apply Subtype.ext
  simpa only [coe_coeff_qExpansionCharIntegralₗ_apply, coe_heckeTCharIntegral_apply,
    coe_charIntegralInclusion_apply] using
    qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_of_coprime hn
      (charIntegralInclusion O k χ f) hmn

/-- The first integral coefficient of `T_n f` is the `n`-th coefficient of `f` for `n ≠ 0`. -/
theorem coeff_qExpansionCharIntegralₗ_one_heckeTCharIntegral
    (hχ : ∀ u, (χ u : ℂ) ∈ O) {n : ℕ} (hn : n ≠ 0) (f : charIntegral O k χ) :
    (qExpansionCharIntegralₗ O k χ (heckeTCharIntegral O k χ hχ n f)).coeff 1 =
      (qExpansionCharIntegralₗ O k χ f).coeff n := by
  simpa only [one_mul] using
    coeff_qExpansionCharIntegralₗ_heckeTCharIntegral_of_coprime
      O hχ hn (Nat.coprime_one_left n) f

end Hecke

section Reduction

open IsLocalRing

/-- The coefficient map to power series over an `O`-algebra, extended linearly to the
base-changed cusp lattice. For the residue field this realizes the classical reduction
as an image in formal power series. -/
def qExpansionCharBaseChangeₗ (A : Type*) [CommSemiring A] [Algebra O A] :
    A ⊗[O] charIntegral O k χ →ₗ[A] PowerSeries A :=
  (MvPowerSeries.baseChange Unit O A).toLinearMap.comp
    ((qExpansionCharIntegralₗ O k χ).baseChange A)

/-- The expansion of a pure tensor is the coefficient-changed integral expansion scaled by
the tensor's scalar. -/
theorem qExpansionCharBaseChangeₗ_tmul {A : Type*} [CommSemiring A] [Algebra O A]
    (a : A) (f : charIntegral O k χ) :
    qExpansionCharBaseChangeₗ O A (a ⊗ₜ[O] f) =
      a • PowerSeries.map (algebraMap O A) (qExpansionCharIntegralₗ O k χ f) := by
  rw [qExpansionCharBaseChangeₗ, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    AlgHom.toLinearMap_apply, MvPowerSeries.baseChange_tmul, PowerSeries.map]

/-- The coefficients of a pure tensor are the images of the integral coefficients multiplied
by the tensor's scalar. -/
@[simp]
theorem coeff_qExpansionCharBaseChangeₗ_tmul {A : Type*} [CommSemiring A] [Algebra O A]
    (a : A) (f : charIntegral O k χ) (n : ℕ) :
    (qExpansionCharBaseChangeₗ O A (a ⊗ₜ[O] f)).coeff n =
      a * algebraMap O A ((qExpansionCharIntegralₗ O k χ f).coeff n) := by
  rw [qExpansionCharBaseChangeₗ_tmul, PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul]

/-- The Fourier series of a base-changed integral cusp form has zero constant coefficient. -/
@[simp]
theorem constantCoeff_qExpansionCharBaseChangeₗ {A : Type*} [CommSemiring A] [Algebra O A]
    (x : A ⊗[O] charIntegral O k χ) :
    PowerSeries.constantCoeff (qExpansionCharBaseChangeₗ O A x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul a f => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Extending scalars on the cusp lattice maps its Fourier series coefficientwise. -/
theorem map_qExpansionCharBaseChangeₗ {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra O A] [Algebra O B] (φ : A →ₐ[O] B) (f : A ⊗[O] charIntegral O k χ) :
    PowerSeries.map (φ : A →+* B) (qExpansionCharBaseChangeₗ O A f) =
      qExpansionCharBaseChangeₗ O B (TensorProduct.map φ.toLinearMap LinearMap.id f) := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    ext n
    simp [φ.commutes]

/-- Divisibility of an integral form by a scalar in the cusp lattice is equivalent
to divisibility of all its coefficients by that scalar in the coefficient ring. -/
theorem mem_smul_top_charIntegral_iff (f : charIntegral O k χ) {r : O} :
    f ∈ r • (⊤ : Submodule O (charIntegral O k χ)) ↔
      ∀ n, r ∣ (qExpansionCharIntegralₗ O k χ f).coeff n := by
  rw [← comap_qExpansionCharIntegralₗ_smul_top, Submodule.mem_comap,
    Submodule.mem_smul_top_iff_exists, ← PowerSeries.C_dvd_iff_dvd_coeff]
  simp only [PowerSeries.smul_eq_C_mul, dvd_def, eq_comm]

/-- Reduction modulo a principal ideal embeds the quotient tensor of the cusp lattice
into formal power series over the quotient ring. -/
theorem qExpansionCharBaseChangeₗ_injective_quotient (I : Ideal O) [I.IsPrincipal] :
    Function.Injective (qExpansionCharBaseChangeₗ (k := k) (χ := χ) O (O ⧸ I)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := TensorProduct.exists_one_tmul_eq (M := charIntegral O k χ) I x
  have hdvd (n : ℕ) :
      Submodule.IsPrincipal.generator I ∣ (qExpansionCharIntegralₗ O k χ f).coeff n := by
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
    have hc := congrArg (PowerSeries.coeff n) hx
    simpa only [coeff_qExpansionCharBaseChangeₗ_tmul, one_mul, map_zero,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] using hc
  rw [← Ideal.span_singleton_generator I]
  exact (TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq _ f).mpr
    (Submodule.mem_smul_top_iff_exists.mp ((mem_smul_top_charIntegral_iff O f).mpr hdvd))

/-- Over a local coefficient ring with principal maximal ideal, the residue-field tensor
of the cusp lattice embeds into formal power series by coefficient reduction. -/
theorem qExpansionCharBaseChangeₗ_injective_residueField [IsLocalRing O]
    [(maximalIdeal O).IsPrincipal] :
    Function.Injective (qExpansionCharBaseChangeₗ (k := k) (χ := χ) O (ResidueField O)) :=
  qExpansionCharBaseChangeₗ_injective_quotient O (maximalIdeal O)

end Reduction

end TauCeti.CuspForm
