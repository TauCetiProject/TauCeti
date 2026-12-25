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

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing
import TauCeti.RingTheory.Huber.TateGauge.Basic
import TauCeti.RingTheory.Valuation.Amalgamation

/-!
# Amalgamation of nonarchimedean normed fields

Let `L` and `M` be ultrametric normed fields that are normed algebras over a nontrivially normed
field `K`. This file embeds `L` and `M` isometrically over `K` into one complete algebraically
closed ultrametric normed field. Such a common extension compares invariants of `L` and `M` over
`K`, for instance transcendence degrees up to completion.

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

variable {F A : Type*} [NormedField F] [CommRing A] {A₀ : Subring A} {ϖ : Aˣ} {π : F}

/-- Let `f : F →+* A` send `π` to `ϖ` and the elements of norm at most one into `A₀`. For `y ≠ 0`,
some `n` satisfies `ϖ ^ (-n) * f y ∈ A₀` and `‖π‖⁻¹ ^ (-n) ≤ ‖π‖⁻¹ * ‖y‖`. -/
private theorem exists_zpow_mul_map_mem_and_le (f : F →+* A) (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1)
    (hf : Units.map (f : F →* A) (Units.mk0 π hπ) = ϖ) (hA₀ : ∀ y, ‖y‖ ≤ 1 → f y ∈ A₀)
    {y : F} (hy : y ≠ 0) :
    ∃ n : ℤ, ((ϖ ^ (-n) : Aˣ) : A) * f y ∈ A₀ ∧ ‖π‖⁻¹ ^ (-n) ≤ ‖π‖⁻¹ * ‖y‖ := by
  have hpos : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hy) ((one_lt_inv₀ hpos).mpr hπ1)
  refine ⟨-(m + 1), ?_, ?_⟩
  · have h : ((ϖ ^ (m + 1) : Aˣ) : A) * f y = f (π ^ (m + 1) * y) := by
      rw [← hf, ← map_zpow (Units.map (f : F →* A)), map_mul]
      exact congrArg (· * f y) (congrArg f (by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] :
        ((Units.mk0 π hπ ^ (m + 1) : Fˣ) : F) = π ^ (m + 1)))
    rw [neg_neg, h]
    refine hA₀ _ ?_
    rw [norm_mul, norm_zpow]
    calc ‖π‖ ^ (m + 1) * ‖y‖ ≤ ‖π‖ ^ (m + 1) * ‖π‖⁻¹ ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hm' (zpow_nonneg hpos.le _)
      _ = 1 := by rw [← mul_zpow, mul_inv_cancel₀ hpos.ne', one_zpow]
  · rw [neg_neg, zpow_add_one₀ (inv_ne_zero hpos.ne'), mul_comm]
    exact mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr hpos.le)

/-- In the setting of `exists_zpow_mul_map_mem_and_le`, some power of `ϖ` moves `f y` into `A₀`. -/
private theorem exists_zpow_mul_map_mem (f : F →+* A) (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1)
    (hf : Units.map (f : F →* A) (Units.mk0 π hπ) = ϖ) (hA₀ : ∀ y, ‖y‖ ≤ 1 → f y ∈ A₀) (y : F) :
    ∃ n : ℤ, ((ϖ ^ n : Aˣ) : A) * f y ∈ A₀ := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  obtain ⟨n, hn, -⟩ := exists_zpow_mul_map_mem_and_le f hπ hπ1 hf hA₀ hy
  exact ⟨-n, hn⟩

/-- In the setting of `exists_zpow_mul_map_mem_and_le`, a multiplicative seminorm below the Tate
gauge of
`A₀` and `ϖ` restricts along `f` to the norm of `F`. -/
private theorem apply_map_eq_norm (f : F →+* A) (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1)
    (hf : Units.map (f : F →* A) (Units.mk0 π hπ) = ϖ) (hA₀ : ∀ y, ‖y‖ ≤ 1 → f y ∈ A₀)
    (p : MulRingSeminorm A) (hp : ∀ t, p t ≤ tateGauge A₀ ϖ ‖π‖⁻¹ t) (y : F) :
    p (f y) = ‖y‖ := by
  have hle : ∀ y, p (f y) ≤ ‖y‖ := by
    refine (RingHom.isBoundedWrt_norm_iff p f).mp
      ⟨‖π‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hπ), fun y ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨n, hn, hle⟩ := exists_zpow_mul_map_mem_and_le f hπ hπ1 hf hA₀ hy
    exact (hp _).trans ((tateGauge_le_zpow (inv_nonneg.mpr (norm_nonneg π)) hn).trans hle)
  -- a normed field has only one point in its Berkovich spectrum
  have h := DFunLike.congr_fun (Subsingleton.elim
    (⟨p.comp f, fun y ↦ by simpa using hle y⟩ : Spectrum F) Spectrum.normPoint) y
  simpa using h

/-- If `ϖ⁻¹` does not lie in `A₀`, some multiplicative seminorm lies below the Tate gauge. -/
private theorem exists_mulRingSeminorm_le_tateGauge {a : ℝ} (ha : 1 < a) (hϖ : (ϖ : A) ∈ A₀)
    (hA : ∀ t : A, ∃ n : ℤ, ((ϖ ^ n : Aˣ) : A) * t ∈ A₀) (hinv : ((ϖ⁻¹ : Aˣ) : A) ∉ A₀) :
    ∃ p : MulRingSeminorm A, ∀ t, p t ≤ tateGauge A₀ ϖ a t := by
  have hone : tateSeminorm hϖ hA ha 1 ≠ 0 := fun h ↦ by
    rw [coe_tateSeminorm] at h
    have hmem := (tateGauge_eq_zero_iff_forall hϖ (hA 1) ha).mp h 1
    rw [mul_one, Nat.cast_one, zpow_neg_one] at hmem
    exact hinv hmem
  obtain ⟨p, hp⟩ := RingSeminorm.exists_mulRingSeminorm_le
    (tateSeminorm hϖ hA ha).isPowMul_smoothing
    (RingSeminorm.smoothing_eq_zero_iff.not.mpr (RingSeminorm.ne_zero_iff.mpr ⟨1, hone⟩))
  exact ⟨p, fun t ↦ (hp t).trans <| ((tateSeminorm hϖ hA ha).smoothing_le_self t).trans_eq
    (congrFun (coe_tateSeminorm hϖ hA ha) t)⟩

/-- If powers of `ϖ` move each `y ⊗ₜ 1` and each `1 ⊗ₜ z` into `A₀`, then a power of `ϖ` moves each
element of the tensor product into `A₀`. -/
private theorem exists_zpow_mul_mem_tensorProduct {R B C : Type*} [CommRing R] [CommRing B]
    [CommRing C] [Algebra R B] [Algebra R C] {A₀ : Subring (B ⊗[R] C)} {ϖ : (B ⊗[R] C)ˣ}
    (hϖ : (ϖ : B ⊗[R] C) ∈ A₀)
    (h₁ : ∀ y : B, ∃ n : ℤ, ((ϖ ^ n : (B ⊗[R] C)ˣ) : B ⊗[R] C) * (y ⊗ₜ 1) ∈ A₀)
    (h₂ : ∀ z : C, ∃ n : ℤ, ((ϖ ^ n : (B ⊗[R] C)ˣ) : B ⊗[R] C) * (1 ⊗ₜ z) ∈ A₀)
    (t : B ⊗[R] C) : ∃ n : ℤ, ((ϖ ^ n : (B ⊗[R] C)ˣ) : B ⊗[R] C) * t ∈ A₀ := by
  induction t with
  | tmul y z =>
    obtain ⟨m, hm⟩ := h₁ y
    obtain ⟨n, hn⟩ := h₂ z
    have hyz : y ⊗ₜ[R] z = (y ⊗ₜ[R] (1 : C)) * ((1 : B) ⊗ₜ[R] z) := by simp
    refine ⟨m + n, ?_⟩
    rw [hyz, zpow_add, Units.val_mul, mul_mul_mul_comm]
    exact mul_mem hm hn
  | add s t hs ht =>
    obtain ⟨m, hm⟩ := hs
    obtain ⟨n, hn⟩ := ht
    refine ⟨-min (-m) (-n), ?_⟩
    rw [mul_add]
    exact add_mem (zpow_neg_mul_mem_of_le hϖ (min_le_left _ _) (by rwa [neg_neg]))
      (zpow_neg_mul_mem_of_le hϖ (min_le_right _ _) (by rwa [neg_neg]))

/-- The valuation subring of an ultrametric normed field is its closed unit ball. -/
private theorem mem_valuationSubring_iff_norm_le_one [IsUltrametricDist F] (y : F) :
    y ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖y‖ ≤ 1 := Iff.rfl

end Gauge

universe u v w

variable (K : Type u) (L : Type v) (M : Type w) [NontriviallyNormedField K]
  [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L]
  [NormedField M] [NormedAlgebra K M] [IsUltrametricDist M]

/-- A subring `A₀` of `L ⊗[K] M` that meets `L` and `M` in their closed unit balls. -/
private theorem exists_subring_tensorProduct :
    ∃ A₀ : Subring (L ⊗[K] M), (∀ y : L, y ⊗ₜ[K] (1 : M) ∈ A₀ ↔ ‖y‖ ≤ 1) ∧
      ∀ z : M, (1 : L) ⊗ₜ[K] z ∈ A₀ ↔ ‖z‖ ≤ 1 := by
  obtain ⟨P, _, W, h₁, h₂⟩ := ValuationSubring.exists_comap_eq_of_comap_eq (K₀ := K)
    (NormedField.valuation (K := L)).valuationSubring
    (NormedField.valuation (K := M)).valuationSubring <| by
      ext c
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
        mem_valuationSubring_iff_norm_le_one, mem_valuationSubring_iff_norm_le_one,
        norm_algebraMap', norm_algebraMap']
  exact ⟨W.toSubring.comap (algebraMap (L ⊗[K] M) P.ResidueField),
    fun y ↦ (SetLike.ext_iff.mp h₁ y).trans (mem_valuationSubring_iff_norm_le_one y),
    fun z ↦ (SetLike.ext_iff.mp h₂ z).trans (mem_valuationSubring_iff_norm_le_one z)⟩

/-- **The norms of `L` and `M` extend to `L ⊗[K] M`.** For ultrametric normed fields `L` and `M`
over a nontrivially normed field `K`, some nonarchimedean multiplicative seminorm on `L ⊗[K] M`
restricts to the norm of `L` and to the norm of `M`. -/
theorem exists_mulRingSeminorm_tensorProduct :
    ∃ p : MulRingSeminorm (L ⊗[K] M), IsNonarchimedean p ∧
      (∀ y : L, p (y ⊗ₜ 1) = ‖y‖) ∧ ∀ z : M, p (1 ⊗ₜ z) = ‖z‖ := by
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
  have hπ : π ≠ 0 := norm_pos_iff.mp hπ0
  obtain ⟨A₀, hL, hM⟩ := exists_subring_tensorProduct K L M
  let f₁ : L →+* L ⊗[K] M := includeLeftRingHom
  let f₂ : M →+* L ⊗[K] M := (includeRight : M →ₐ[K] L ⊗[K] M)
  let ϖ : (L ⊗[K] M)ˣ := Units.map (algebraMap K (L ⊗[K] M) : K →* L ⊗[K] M) (Units.mk0 π hπ)
  have hπL : algebraMap K L π ≠ 0 := by simpa using hπ
  have hπM : algebraMap K M π ≠ 0 := by simpa using hπ
  have hπL1 : ‖algebraMap K L π‖ < 1 := by rwa [norm_algebraMap']
  have hπM1 : ‖algebraMap K M π‖ < 1 := by rwa [norm_algebraMap']
  have hf₁ : Units.map (f₁ : L →* L ⊗[K] M) (Units.mk0 _ hπL) = ϖ :=
    Units.ext ((includeLeft : L →ₐ[K] L ⊗[K] M).commutes π)
  have hf₂ : Units.map (f₂ : M →* L ⊗[K] M) (Units.mk0 _ hπM) = ϖ :=
    Units.ext ((includeRight : M →ₐ[K] L ⊗[K] M).commutes π)
  have h₁ (y : L) (hy : ‖y‖ ≤ 1) : f₁ y ∈ A₀ := (hL y).mpr hy
  have h₂ (z : M) (hz : ‖z‖ ≤ 1) : f₂ z ∈ A₀ := (hM z).mpr hz
  have hϖ : (ϖ : L ⊗[K] M) ∈ A₀ := by
    rw [← hf₁]
    exact h₁ _ hπL1.le
  have hA := exists_zpow_mul_mem_tensorProduct hϖ
    (fun y ↦ exists_zpow_mul_map_mem f₁ hπL hπL1 hf₁ h₁ y)
    (fun z ↦ exists_zpow_mul_map_mem f₂ hπM hπM1 hf₂ h₂ z)
  have ha : 1 < ‖π‖⁻¹ := (one_lt_inv₀ hπ0).mpr hπ1
  have hinv : ((ϖ⁻¹ : (L ⊗[K] M)ˣ) : L ⊗[K] M) ∉ A₀ := fun hmem ↦ by
    have h : ((ϖ⁻¹ : (L ⊗[K] M)ˣ) : L ⊗[K] M) = f₁ (algebraMap K L π)⁻¹ := by
      rw [← hf₁, ← map_inv]
      simp
    rw [h] at hmem
    have hle := (hL (algebraMap K L π)⁻¹).mp hmem
    rw [norm_inv, norm_algebraMap'] at hle
    exact ha.not_ge hle
  obtain ⟨p, hp⟩ := exists_mulRingSeminorm_le_tateGauge ha hϖ hA hinv
  have hp₁ (y : L) : p (f₁ y) = ‖y‖ :=
    apply_map_eq_norm f₁ hπL hπL1 hf₁ h₁ p (by simpa only [norm_algebraMap'] using hp) y
  have hp₂ (z : M) : p (f₂ z) = ‖z‖ :=
    apply_map_eq_norm f₂ hπM hπM1 hf₂ h₂ p (by simpa only [norm_algebraMap'] using hp) z
  refine ⟨p, fun s t ↦ ?_, hp₁, hp₂⟩
  -- the completed residue field of `p` is ultrametric, since integers have norm at most one in `L`
  have : IsUltrametricDist p.ResidueField :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
      rw [← map_natCast p.residueMap, ← map_natCast f₁, p.norm_residueMap, hp₁]
      exact IsUltrametricDist.norm_natCast_le_one L n
  rw [← p.norm_residueMap (s + t), ← p.norm_residueMap s, ← p.norm_residueMap t, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

/-- **Amalgamation of nonarchimedean normed fields.** Ultrametric normed fields `L` and `M` over a
nontrivially normed field `K` embed isometrically, as `K`-algebras, into one complete algebraically
closed ultrametric normed field. -/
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
