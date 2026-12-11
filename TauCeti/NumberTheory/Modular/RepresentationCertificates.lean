/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.SpecialLinearPresentation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.LaurentSeries

/-!
# Certificates for representations of the modular group

This file provides native generator, scalar-lift, intertwiner, invariant-form,
Laurent-coefficient, and quotient-kernel certificate interfaces.
-/

public section

namespace TauCetiRoadmap.ModularRepresentationCertificates

open Matrix ModularGroup
open scoped MatrixGroups

noncomputable section

/-- Native universal map in `S`/`T` coordinates, with general target group. -/
theorem representation_of_generator_certificate
    {G : Type*} [Group G] (A B : G)
    (h4 : A ^ 4 = 1) (h3 : (A * B) ^ 3 = A ^ 2) :
    ∃! ρ : SL(2, ℤ) →* G, ρ S = A ∧ ρ T = B := by
  let ρ := TauCeti.ModularGroup.slLift A (A * B) h4 h3.symm
  have hS : ρ S = A := TauCeti.ModularGroup.slLift_S ..
  have hR : ρ TauCeti.ModularGroup.R = A * B := TauCeti.ModularGroup.slLift_R ..
  have hT : ρ T = B := by
    rw [← TauCeti.ModularGroup.S_inv_mul_R, map_mul, map_inv, hS, hR]
    group
  refine ⟨ρ, ⟨hS, hT⟩, ?_⟩
  intro σ hσ
  apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
  intro g hg
  rcases hg with rfl | rfl
  · exact hσ.1.trans hS.symm
  · exact hσ.2.trans hT.symm

private lemma corrected_scalar_data
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Module.End ℂ V) (a b lam mu : ℂ)
    (h4 : A ^ 4 = a • (1 : Module.End ℂ V))
    (h3 : (A * B) ^ 3 = b • A ^ 2)
    (hc4 : lam ^ 4 * a = 1) (hc3 : lam * mu ^ 3 * b = 1) :
    IsUnit (lam • A) ∧ IsUnit (mu • B) ∧
      (lam • A) ^ 4 = 1 ∧ ((lam • A) * (mu • B)) ^ 3 = (lam • A) ^ 2 := by
  have h4' : (lam • A) ^ 4 = (1 : Module.End ℂ V) := by
    rw [smul_pow, h4, smul_smul, hc4, one_smul]
  have hA : IsUnit (lam • A) := IsUnit.of_pow_eq_one h4' (by norm_num)
  have hc3' : (lam * mu) ^ 3 * b = lam ^ 2 := by
    calc
      (lam * mu) ^ 3 * b = lam ^ 2 * (lam * mu ^ 3 * b) := by ring
      _ = lam ^ 2 := by rw [hc3, mul_one]
  have h3' : ((lam • A) * (mu • B)) ^ 3 = (lam • A) ^ 2 := by
    rw [smul_mul_smul_comm, smul_pow, h3, smul_smul, smul_pow, hc3']
  have hAB : IsUnit ((lam • A) * (mu • B)) :=
    (isUnit_pow_iff (by norm_num : (3 : ℕ) ≠ 0)).mp (h3' ▸ hA.pow 2)
  have hAB' : IsUnit ((hA.unit : Module.End ℂ V) * (mu • B)) := by
    rwa [hA.unit_spec]
  exact ⟨hA, (Units.isUnit_units_mul hA.unit (mu • B)).mp hAB', h4', h3'⟩

/-- Exact scalar lift from the projective relations and chosen scalar corrections. -/
theorem representation_of_scalar_lift_witness
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Module.End ℂ V) (a b lam mu : ℂ)
    (h4 : A ^ 4 = a • (1 : Module.End ℂ V))
    (h3 : (A * B) ^ 3 = b • A ^ 2)
    (hc4 : lam ^ 4 * a = 1) (hc3 : lam * mu ^ 3 * b = 1) :
    ∃! ρ : Representation ℂ SL(2, ℤ) V,
      ρ S = lam • A ∧ ρ T = mu • B := by
  obtain ⟨hA', hB', h4_end, h3_end⟩ :=
    corrected_scalar_data A B a b lam mu h4 h3 hc4 hc3
  let A' : V ≃ₗ[ℂ] V := LinearMap.GeneralLinearGroup.toLinearEquiv hA'.unit
  let B' : V ≃ₗ[ℂ] V := LinearMap.GeneralLinearGroup.toLinearEquiv hB'.unit
  have hA'_coe : (A' : Module.End ℂ V) = lam • A := by
    change (hA'.unit : Module.End ℂ V) = lam • A
    exact hA'.unit_spec
  have hB'_coe : (B' : Module.End ℂ V) = mu • B := by
    change (hB'.unit : Module.End ℂ V) = mu • B
    exact hB'.unit_spec
  have h4' : A' ^ 4 = 1 := by
    apply LinearEquiv.toLinearMap_injective
    change A'.toLinearMap ^ 4 = LinearMap.id
    rw [hA'_coe]
    exact h4_end
  have h3' : (A' * B') ^ 3 = A' ^ 2 := by
    apply LinearEquiv.toLinearMap_injective
    change (A'.toLinearMap * B'.toLinearMap) ^ 3 = A'.toLinearMap ^ 2
    rw [hA'_coe, hB'_coe]
    exact h3_end
  let lift : SL(2, ℤ) →* (V ≃ₗ[ℂ] V) :=
    TauCeti.ModularGroup.slLift A' (A' * B') h4' h3'.symm
  let ρ : Representation ℂ SL(2, ℤ) V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp lift
  have hρS : ρ S = lam • A := by
    simp [ρ, lift, hA'_coe]
  have hρT : ρ T = mu • B := by
    rw [show T = S⁻¹ * TauCeti.ModularGroup.R from TauCeti.ModularGroup.S_inv_mul_R.symm]
    simp [ρ, lift, hB'_coe]
  refine ⟨ρ, ⟨hρS, hρT⟩, ?_⟩
  intro σ hσ
  apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact hσ.1.trans hρS.symm
  · exact hσ.2.trans hρT.symm

/-- General generating-set version; noninvertible intertwiners are allowed. -/
theorem intertwiner_of_generator_witness
    {G R V W : Type*} [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W))
    (s : Set G) (hs : Subgroup.closure s = ⊤) (P : V →ₗ[R] W)
    (hP : ∀ g ∈ s, ∀ v, P (ρ g v) = σ g (P v)) :
    ∀ g v, P (ρ g v) = σ g (P v) := by
  intro g v
  have hg : g ∈ Subgroup.closure s := by
    rw [hs]
    exact Subgroup.mem_top g
  refine Subgroup.closure_induction (k := s) ?_ ?_ ?_ ?_ hg v
  · intro x hx
    exact hP x hx
  · intro u
    simp
  · intro x y hx hy hix hiy u
    simp only [map_mul]
    change P (ρ x (ρ y u)) = σ x (σ y (P u))
    rw [hix, hiy]
  · intro x hx hix u
    have h := congrArg (fun w => σ x⁻¹ w) (hix (ρ x⁻¹ u))
    simpa using h.symm

/-- Invariance closure for a supplied form, independent of its positivity. -/
theorem invariant_form_of_generator_witness
    {G R V α : Type*} [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V]
    (ρ : G →* (V ≃ₗ[R] V)) (s : Set G)
    (hs : Subgroup.closure s = ⊤) (Q : V → V → α)
    (hQ : ∀ g ∈ s, ∀ v w, Q (ρ g v) (ρ g w) = Q v w) :
    ∀ g v w, Q (ρ g v) (ρ g w) = Q v w := by
  let H : Subgroup G := {
    carrier := {g | ∀ v w, Q (ρ g v) (ρ g w) = Q v w}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh v w
      simpa using (hg (ρ h v) (ρ h w)).trans (hh v w)
    inv_mem' := by
      intro g hg v w
      simpa using (hg (ρ (g⁻¹) v) (ρ (g⁻¹) w)).symm
  }
  have hclosure : Subgroup.closure s ≤ H :=
    (Subgroup.closure_le H).2 fun g hg ↦ hQ g hg
  intro g v w
  have hg : g ∈ H := by
    apply hclosure
    simp [hs]
  exact hg v w

/-- Formal monomial sign control, following from the coefficient rule for a single
monomial. Actual exponent transport remains separately source-owned. -/
theorem reindex_exponent_lifts
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → ι → ℂ) (m : κ → ι → ℤ)
    (h : ι → LaurentSeries ℂ) (h' : κ → LaurentSeries ℂ)
    (htransport : ∀ l, h' l = ∑ j, P l j • ((HahnSeries.single (m l j) 1) * h j)) :
    ∀ l n, (h' l).coeff n = ∑ j, P l j * (h j).coeff (n - m l j) := by
  intro l n
  rw [htransport l, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_mul]
  simp

/-- A supplied quotient representation matching `S` and `T` gives congruence containment,
including the level-zero reduction to `ℤ`. -/
theorem kernel_containment_of_quotient_witness
    {G : Type*} [Group G] (L : ℕ)
    (ρ : SL(2, ℤ) →* G) (ρbar : SL(2, ZMod L) →* G)
    (hS : ρ S = ρbar ((Matrix.SpecialLinearGroup.map
      (Int.castRingHom (ZMod L))) S))
    (hT : ρ T = ρbar ((Matrix.SpecialLinearGroup.map
      (Int.castRingHom (ZMod L))) T)) :
    CongruenceSubgroup.Gamma L ≤ ρ.ker := by
  let red : SL(2, ℤ) →* SL(2, ZMod L) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L))
  have hρ : ρ = ρbar.comp red := by
    apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
    rintro x (rfl | rfl)
    · exact hS
    · exact hT
  intro γ hγ
  rw [hρ, MonoidHom.mem_ker]
  have hred : red γ = 1 := by
    apply MonoidHom.mem_ker.mp
    exact hγ
  rw [MonoidHom.comp_apply, hred, map_one]

end

end TauCetiRoadmap.ModularRepresentationCertificates
