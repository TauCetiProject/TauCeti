/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.Algebra.Order.Ring.IsPowMul
import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField
import TauCeti.RingTheory.Huber.TateGauge.MulRingSeminorm
import TauCeti.RingTheory.Huber.TateGauge.TensorProduct
import TauCeti.RingTheory.Valuation.Amalgamation

/-!
# Amalgamation of nonarchimedean normed fields

Let `L` and `M` be normed fields that are normed algebras over an ultrametric nontrivially normed
field `K`. Then `L` and `M` are ultrametric too. This file embeds `L` and `M`
isometrically over `K` into one complete algebraically closed ultrametric normed field. Such a
common extension compares invariants of `L` and `M` over `K`, for instance transcendence degrees up
to completion.

The amalgamation of valuation subrings (`ValuationSubring.exists_comap_eq_of_comap_eq`) gives a
subring `A₀` of `L ⊗[K] M` that contains exactly the elements of norm at most one of `L` and of
`M`. Its valuation can have higher rank. For `π` in `K` with `0 < ‖π‖ < 1`, the Tate gauge of `A₀`
and `π` is a real-valued ring seminorm on `L ⊗[K] M` with nonzero value at `1`, so there is a
multiplicative seminorm below it. This seminorm restricts to the norms of `L` and `M`, since the
Berkovich spectrum of a normed field has only one point. The common extension is the completed
algebraic closure of the completed residue field of this seminorm.

## Main results

* `TauCeti.exists_mulRingSeminorm_tensorProduct`: a nonarchimedean multiplicative seminorm on
  `L ⊗[K] M` that extends the norms of `L` and `M`.
* `TauCeti.exists_isometry_isAlgClosed`: a complete algebraically closed ultrametric normed field
  with isometric `K`-algebra embeddings of `L` and `M`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30, Vieweg, 1996, (1.1.14)(f).
* P. Scholze, *Étale cohomology of diamonds*, §21, before Definition 21.5.
-/

public section

open Algebra.TensorProduct Set
open scoped TensorProduct

namespace TauCeti

section Gauge

open Huber

variable {K F A : Type*} [NormedField K] [NormedField F] [NormedAlgebra K F] [CommRing A]
  [Algebra K A] {A₀ : Subring A} {π : Kˣ}

/-- Let `‖π‖ < 1`, and let `f : F →ₐ[K] A` map the elements of norm at most one into `A₀`. For
`y ≠ 0`, some `n` satisfies `π ^ (-n) * f y ∈ A₀` and `‖π‖⁻¹ ^ (-n) ≤ ‖π‖⁻¹ * ‖y‖`. -/
private theorem exists_zpow_mul_map_mem_and_le (f : F →ₐ[K] A) (hπ : ‖(π : K)‖ < 1)
    (hA₀ : ∀ y, ‖y‖ ≤ 1 → f y ∈ A₀) {y : F} (hy : y ≠ 0) :
    ∃ n : ℤ, ((Units.map (algebraMap K A).toMonoidHom π ^ (-n) : Aˣ) : A) * f y ∈ A₀ ∧
      ‖(π : K)‖⁻¹ ^ (-n) ≤ ‖(π : K)‖⁻¹ * ‖y‖ := by
  obtain ⟨n, -, hlt, -, hle⟩ := rescale_to_shell_zpow (c := (π : K)⁻¹) (ε := 1)
    (by rwa [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr π.ne_zero)]) one_pos hy
  refine ⟨n, ?_, ?_⟩
  · have h : ((Units.map (algebraMap K A).toMonoidHom π ^ (-n) : Aˣ) : A) * f y =
        f ((π : K)⁻¹ ^ n • y) := by
      rw [← map_zpow, Units.coe_map, map_smul, Algebra.smul_def]
      simp
    rw [h]
    exact hA₀ _ hlt.le
  · simpa only [norm_zpow, norm_inv, zpow_neg, inv_one, one_mul] using hle

/-- In the setting of `exists_zpow_mul_map_mem_and_le`, some power of `π` moves `f y` into `A₀`. -/
private theorem exists_zpow_mul_map_mem (f : F →ₐ[K] A) (hπ : ‖(π : K)‖ < 1)
    (hA₀ : ∀ y, ‖y‖ ≤ 1 → f y ∈ A₀) (y : F) :
    ∃ n : ℤ, ((Units.map (algebraMap K A).toMonoidHom π ^ n : Aˣ) : A) * f y ∈ A₀ := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  obtain ⟨n, hn, -⟩ := exists_zpow_mul_map_mem_and_le f hπ hA₀ hy
  exact ⟨-n, hn⟩

/-- In the setting of `exists_zpow_mul_map_mem_and_le`, a multiplicative seminorm below the Tate
gauge of `A₀` and `π` restricts along `f` to the norm of `F`. -/
private theorem apply_map_eq_norm (f : F →ₐ[K] A) (hπ : ‖(π : K)‖ < 1)
    (hA₀ : ∀ y, ‖y‖ ≤ 1 → f y ∈ A₀) (p : MulRingSeminorm A)
    (hp : ∀ t, p t ≤ tateGauge A₀ (Units.map (algebraMap K A).toMonoidHom π) ‖(π : K)‖⁻¹ t)
    (y : F) : p (f y) = ‖y‖ := by
  have hb : (RingHom.id F).IsBoundedWrt norm (p.comp (f : F →+* A)) := by
    refine ⟨‖(π : K)‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr π.ne_zero), fun y ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨n, hn, hle⟩ := exists_zpow_mul_map_mem_and_le f hπ hA₀ hy
    rw [RingHom.id_apply, MulRingSeminorm.comp_apply, RingHom.coe_coe]
    exact (hp _).trans ((tateGauge_le_zpow (inv_nonneg.mpr (norm_nonneg _)) hn).trans hle)
  -- a normed field has only one point in its Berkovich spectrum
  have h := DFunLike.congr_fun (Spectrum.eq_normPoint (Spectrum.ofIsBoundedWrt _ hb)) y
  rwa [Spectrum.coe_ofIsBoundedWrt, MulRingSeminorm.comp_apply, RingHom.coe_coe,
    Spectrum.normPoint_apply] at h

end Gauge

universe u v w

variable (K : Type u) (L : Type v) (M : Type w) [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]

/-- A subring `A₀` of `L ⊗[K] M` that meets `L` and `M` in their closed unit balls. -/
private theorem exists_subring_tensorProduct :
    ∃ A₀ : Subring (L ⊗[K] M), (∀ y : L, y ⊗ₜ[K] (1 : M) ∈ A₀ ↔ ‖y‖ ≤ 1) ∧
      ∀ z : M, (1 : L) ⊗ₜ[K] z ∈ A₀ ↔ ‖z‖ ≤ 1 := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  have : IsUltrametricDist M := .of_normedAlgebra K
  obtain ⟨P, _, W, h₁, h₂⟩ := ValuationSubring.exists_comap_eq_of_comap_eq (K₀ := K)
    (NormedField.valuation (K := L)).valuationSubring
    (NormedField.valuation (K := M)).valuationSubring <| by
      ext c
      simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
        NormedField.valuation_apply, nnNorm_algebraMap']
  refine ⟨W.toSubring.comap (algebraMap (L ⊗[K] M) P.ResidueField),
    fun y ↦ (SetLike.ext_iff.mp h₁ y).trans ?_, fun z ↦ (SetLike.ext_iff.mp h₂ z).trans ?_⟩ <;>
    simp only [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply,
      ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm]

/-- **The norms of `L` and `M` extend to `L ⊗[K] M`.** For normed fields `L` and `M` that are normed
algebras over an ultrametric nontrivially normed field `K`, some nonarchimedean multiplicative
seminorm on `L ⊗[K] M` restricts to the norm of `L` and to the norm of `M`. -/
theorem exists_mulRingSeminorm_tensorProduct :
    ∃ p : MulRingSeminorm (L ⊗[K] M), IsNonarchimedean p ∧
      (∀ y : L, p (y ⊗ₜ 1) = ‖y‖) ∧ ∀ z : M, p (1 ⊗ₜ z) = ‖z‖ := by
  obtain ⟨c, hc, hπ⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨π, rfl⟩ : IsUnit c := (norm_pos_iff.mp hc).isUnit
  obtain ⟨A₀, hL, hM⟩ := exists_subring_tensorProduct K L M
  have h₁ (y : L) (hy : ‖y‖ ≤ 1) : (includeLeft : L →ₐ[K] L ⊗[K] M) y ∈ A₀ := by
    rwa [includeLeft_apply, hL]
  have h₂ (z : M) (hz : ‖z‖ ≤ 1) : (includeRight : M →ₐ[K] L ⊗[K] M) z ∈ A₀ := by
    rwa [includeRight_apply, hM]
  let ϖ : (L ⊗[K] M)ˣ := Units.map (algebraMap K (L ⊗[K] M)).toMonoidHom π
  have hϖ : (ϖ : L ⊗[K] M) ∈ A₀ := by
    simpa [ϖ, Algebra.TensorProduct.algebraMap_apply, hL] using hπ.le
  have hA := Huber.exists_zpow_mul_mem_tensorProduct hϖ
    (fun y ↦ by simpa only [includeLeft_apply] using
      exists_zpow_mul_map_mem (includeLeft : L →ₐ[K] L ⊗[K] M) hπ h₁ y)
    (fun z ↦ by simpa only [includeRight_apply] using
      exists_zpow_mul_map_mem (includeRight : M →ₐ[K] L ⊗[K] M) hπ h₂ z)
  have ha : 1 < ‖(π : K)‖⁻¹ := (one_lt_inv₀ hc).mpr hπ
  have hinv : ((ϖ⁻¹ : (L ⊗[K] M)ˣ) : L ⊗[K] M) ∉ A₀ := by
    have h : ((ϖ⁻¹ : (L ⊗[K] M)ˣ) : L ⊗[K] M) = algebraMap K L (π : K)⁻¹ ⊗ₜ 1 := by
      rw [← map_inv, Units.coe_map]
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [h, hL, norm_algebraMap', norm_inv]
    exact ha.not_ge
  obtain ⟨p, hp⟩ := Huber.exists_mulRingSeminorm_le_tateGauge hϖ hA ha hinv
  have hpL (y : L) : p (y ⊗ₜ 1) = ‖y‖ := by
    simpa only [includeLeft_apply] using
      apply_map_eq_norm (includeLeft : L →ₐ[K] L ⊗[K] M) hπ h₁ p hp y
  have hpM (z : M) : p (1 ⊗ₜ z) = ‖z‖ := by
    simpa only [includeRight_apply] using
      apply_map_eq_norm (includeRight : M →ₐ[K] L ⊗[K] M) hπ h₂ p hp z
  refine ⟨p, ?_, hpL, hpM⟩
  have : IsUltrametricDist L := .of_normedAlgebra K
  refine IsPowMul.isNonarchimedean_of_forall_natCast_le_one p.isPowMul (map_add_le_add p)
    (map_mul_le_mul p) fun n ↦ ?_
  rw [← map_natCast (includeLeft : L →ₐ[K] L ⊗[K] M), includeLeft_apply, hpL]
  exact IsUltrametricDist.norm_natCast_le_one L n

/-- **Amalgamation of nonarchimedean normed fields.** Normed fields `L` and `M` that are
normed algebras over an ultrametric nontrivially normed field `K` embed isometrically, as
`K`-algebras, into one complete algebraically closed ultrametric normed field. -/
theorem exists_isometry_isAlgClosed :
    ∃ (E : Type (max v w)) (_ : NormedField E) (_ : NormedAlgebra K E) (f : L →ₐ[K] E)
      (g : M →ₐ[K] E), CompleteSpace E ∧ IsUltrametricDist E ∧ IsAlgClosed E ∧
        Isometry f ∧ Isometry g := by
  obtain ⟨p, hp, hpL, hpM⟩ := exists_mulRingSeminorm_tensorProduct K L M
  have : IsUltrametricDist p.ResidueField := p.isUltrametricDist_residueField hp
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
  have hπ : ‖p.residueMap (algebraMap K L π ⊗ₜ 1)‖ = ‖π‖ := by
    rw [p.norm_residueMap, hpL, norm_algebraMap']
  let : NontriviallyNormedField p.ResidueField := .ofNormNeOne
    ⟨p.residueMap (algebraMap K L π ⊗ₜ 1), norm_pos_iff.mp (by rwa [hπ]), by
      rw [hπ]
      exact hπ1.ne⟩
  let φ : L ⊗[K] M →+* CompletedAlgClosure p.ResidueField :=
    (algebraMap p.ResidueField (CompletedAlgClosure p.ResidueField)).comp p.residueMap
  have hφ (t : L ⊗[K] M) : ‖φ t‖ = p t :=
    (norm_algebraMap' (CompletedAlgClosure p.ResidueField) _).trans (p.norm_residueMap t)
  have hφK (c : K) : ‖φ (algebraMap K (L ⊗[K] M) c)‖ = ‖c‖ := by
    rw [hφ, Algebra.TensorProduct.algebraMap_apply, hpL, norm_algebraMap']
  let algK : Algebra K (CompletedAlgClosure p.ResidueField) :=
    (φ.comp (algebraMap K (L ⊗[K] M))).toAlgebra
  let normedK : NormedAlgebra K (CompletedAlgClosure p.ResidueField) :=
    { algK with
      norm_smul_le := fun c e ↦ ((norm_mul _ e).trans (congrArg (· * ‖e‖) (hφK c))).le }
  let Φ : L ⊗[K] M →ₐ[K] CompletedAlgClosure p.ResidueField :=
    { φ with commutes' := fun _ ↦ rfl }
  exact ⟨CompletedAlgClosure p.ResidueField, inferInstance, normedK, Φ.comp includeLeft,
    Φ.comp includeRight, inferInstance, inferInstance, inferInstance,
    AddMonoidHomClass.isometry_of_norm _ fun y ↦ (hφ (y ⊗ₜ 1)).trans (hpL y),
    AddMonoidHomClass.isometry_of_norm _ fun z ↦ (hφ (1 ⊗ₜ z)).trans (hpM z)⟩

end TauCeti
