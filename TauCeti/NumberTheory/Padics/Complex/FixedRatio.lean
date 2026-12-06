/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Basic
public import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.DiscreteValuationRing.AlgebraicRatio
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Ratio

/-!
# Ratios of periods fixed near `1`

In a de Rham-type discrete valuation ring `R` with fraction field `K` (as in
`TauCeti.PadicComplex.DeRhamInvariants`), any ratio `a / b` (`b ≠ 0`) fixed by all `g` near `1` in
`Gal(PadicAlgCl p / ℚ_p)` lies in a finite extension `E / ℚ_p`. When `a` and `b` come from a
localization `B` of `A` carrying `z`-separated coordinates into a `z`-saturated subset `S_B` with
constant-term decompositions modulo `z` over a DVR `W`, the ratio descends to `ϖ ^ r • a = w • b`.

## Main results

* `TauCeti.PadicComplex.exists_eq_pow_mul_pair_of_not_forall_dvd`: factor out the maximal power of
  `z` dividing a pair `(x, y)` when `y` is not divisible by all powers of `z`.
* `TauCeti.PadicComplex.exists_pow_smul_eq_smul_of_localization_ratio`: algebraic ratio descent
  from a localization `B` of `A` to a DVR constant ring `W`.
* `TauCeti.PadicComplex.exists_mem_fixedField_mul_eq_of_eventually_mul_smul_eq`: a ratio fixed near
  `1` in a de Rham-type DVR lies in a finite extension `E / ℚ_p`.
* `TauCeti.PadicComplex.exists_pow_smul_eq_smul_of_eventually_mul_smul_eq`: ratios fixed near `1`
  in `B` satisfy `ϖ k ^ r • b = w • b'` for some chart index `k`, `r : ℕ`, and `w : W k`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean`
(`New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`, `New.Period.Bmax.exists_witt_ratio`).
-/

public section

open Filter
open scoped Topology

namespace TauCeti.PadicComplex

/-- If `y` is not divisible by every power of `z`, then `(x, y)` factors as
`(z ^ n * γ₀, z ^ n * γ₁)` with `γ₀` and `γ₁` not both divisible by `z`. -/
theorem exists_eq_pow_mul_pair_of_not_forall_dvd {M : Type*} [CommMonoid M] {z x y : M}
    (hy : ¬ ∀ n : ℕ, z ^ n ∣ y) :
    ∃ (n : ℕ) (γ₀ γ₁ : M), x = z ^ n * γ₀ ∧ y = z ^ n * γ₁ ∧ ¬ (z ∣ γ₀ ∧ z ∣ γ₁) := by
  classical
  have hex : ∃ n : ℕ, ¬ (z ^ n ∣ x ∧ z ^ n ∣ y) := by
    by_contra h; exact hy fun n ↦ (not_not.mp (not_exists.mp h n)).right
  have hm_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
    (h0 ▸ Nat.find_spec hex) ⟨by simp, by simp⟩
  obtain ⟨⟨γ₀, hγ₀⟩, ⟨γ₁, hγ₁⟩⟩ :=
    not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  refine ⟨Nat.find hex - 1, γ₀, γ₁, hγ₀, hγ₁, ?_⟩
  rintro ⟨⟨r₀, rfl⟩, ⟨r₁, rfl⟩⟩
  exact Nat.find_spec hex
    ⟨⟨r₀, hγ₀.trans (by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos])⟩,
     ⟨r₁, hγ₁.trans (by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos])⟩⟩

/-- Algebraic ratio descent from a localization `B` of `A` to a discrete valuation ring `W`. -/
theorem exists_pow_smul_eq_smul_of_localization_ratio {F W A B L ι : Type*}
    [Field F] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CommRing A] [Algebra F A] [Algebra W A]
    [CommRing B] [Algebra A B] [Algebra W B] {M : Submonoid A} [IsLocalization M B]
    [CommRing L] [IsDomain L] [Algebra F L] [Algebra A L] [Algebra B L] [Algebra W L]
    [IsScalarTower F A L] [IsScalarTower A B L] [IsScalarTower W A L] [IsScalarTower W B L]
    [FaithfulSMul A L] [FaithfulSMul B L]
    {ϖ : W} (hϖ : Irreducible ϖ) (hW_int : ∀ w : W, IsIntegral F (algebraMap W L w))
    {z : A} (hcop : IsCoprime z (algebraMap W A ϖ))
    (hz_sep : ∀ x : A, (∀ n : ℕ, z ^ n ∣ x) → x = 0)
    {S_B : Set A} (hSB_sat : ∀ (n : ℕ) (x : A), z ^ n ≠ 0 → z ^ n * x ∈ S_B → x ∈ S_B)
    (hSB_dec : ∀ x ∈ S_B, ∀ᶠ m : ℕ in atTop,
      ∃ (w : W) (u : A), ϖ ^ m • x = algebraMap W A w + z * u)
    {α : L} (hα : IsIntegral F α)
    (coord : ι → A → A) (hcoord_mem : ∀ i x, coord i x ∈ S_B)
    (hcoord_sep : ∀ x : A, (∀ i, coord i x = 0) → x = 0)
    (hcoord_ratio : ∀ i {x y : A}, algebraMap A L x = α * algebraMap A L y →
      algebraMap A L (coord i x) = α * algebraMap A L (coord i y))
    {b b' : B} (hb' : b' ≠ 0) (hab : algebraMap B L b = α * algebraMap B L b') :
    ∃ (r : ℕ) (w : W), ϖ ^ r • b = w • b' := by
  obtain ⟨B₀, B₁, d, hB₀, hB₁⟩ := IsLocalization.surj₂ M B b b'
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hb' <| by
    rw [h0, map_zero, (IsLocalization.map_units B d).mul_left_eq_zero] at hB₁; exact hB₁
  have hB01 : algebraMap A L B₀ = α * algebraMap A L B₁ := by
    rw [IsScalarTower.algebraMap_apply A B L B₀, IsScalarTower.algebraMap_apply A B L B₁,
      ← hB₀, ← hB₁, map_mul, map_mul, hab, mul_assoc]
  obtain ⟨i, hi⟩ : ∃ i, coord i B₁ ≠ 0 :=
    by_contra fun h ↦ hB₁_ne (hcoord_sep B₁ (by simpa using h))
  obtain ⟨n, γ₀, γ₁, hγ₀, hγ₁, h_not_dvd⟩ :=
    exists_eq_pow_mul_pair_of_not_forall_dvd (z := z) (x := coord i B₀) fun h ↦ hi (hz_sep _ h)
  have hzn : z ^ n ≠ 0 := left_ne_zero_of_mul (hγ₁.symm.trans_ne hi)
  have hγ : algebraMap A L γ₀ = α * algebraMap A L γ₁ := by
    have hc := hcoord_ratio i hB01
    rw [hγ₀, hγ₁, map_mul, map_mul, mul_left_comm] at hc
    exact mul_left_cancel₀ (by simpa using (FaithfulSMul.algebraMap_injective A L).ne hzn) hc
  obtain ⟨k, ⟨w₀, u₀, hu₀⟩, ⟨w₁, u₁, hu₁⟩⟩ :=
    ((hSB_dec γ₀ (hSB_sat n γ₀ hzn (hγ₀ ▸ hcoord_mem i B₀))).and
      (hSB_dec γ₁ (hSB_sat n γ₁ hzn (hγ₁ ▸ hcoord_mem i B₁)))).exists
  have hu₀' : algebraMap W A (ϖ ^ k) * γ₀ = algebraMap W A w₀ + z * u₀ := by
    simpa [Algebra.smul_def] using hu₀
  have hu₁' : algebraMap W A (ϖ ^ k) * γ₁ = algebraMap W A w₁ + z * u₁ := by
    simpa [Algebra.smul_def] using hu₁
  have hw₁_ne : algebraMap W A w₁ ≠ 0 := IsIntegral.ne_zero_of_isIntegral_of_mul_eq_add_mul
    (K := F) hα (by simpa [IsScalarTower.algebraMap_apply W A L] using hW_int w₀)
    (by rw [map_pow]; exact hcop.pow_right) h_not_dvd hγ hu₀' hu₁'
  have h_aw : α * algebraMap W L w₁ = algebraMap W L w₀ :=
    IsIntegral.mul_eq_of_isIntegral_of_mul_eq_add_mul (K := F) hα (hW_int w₀) (hW_int w₁)
      (fun hu ↦ h_not_dvd ⟨hu.dvd, hu.dvd⟩) hγ
      (by simpa only [map_add, ← IsScalarTower.algebraMap_apply W A L] using
        congrArg (algebraMap A L) hu₀')
      (by simpa only [map_add, ← IsScalarTower.algebraMap_apply W A L] using
        congrArg (algebraMap A L) hu₁')
  exact hϖ.exists_pow_smul_eq_smul_of_mul_eq (j := IsScalarTower.toAlgHom W B L)
    (FaithfulSMul.algebraMap_injective B L) (fun h0 ↦ hw₁_ne (by rw [h0, map_zero])) hab h_aw

section DeRhamFixedRatio

variable {p : ℕ} [Fact p.Prime] {R K : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) R]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) K]
  (hmap : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (r : R),
    g • algebraMap R K r = algebraMap R K (g • r))
  (θ : R →+* ℂ_[p])
  (hθ_smul : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (r : R), θ (g • r) = g • θ r)
  (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
  (hι_smul : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : PadicAlgCl p), g • ι a = ι (g a))
  {t : R} (ht : Irreducible t)
  (ht_smul : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p]) : ℚ_[p])) * t)

include hmap hθ_smul hθ_ι hι_smul ht ht_smul

/-- In a de Rham-type DVR `R` with fraction field `K`, if `b ≠ 0` and `b * g • a = g • b * a` for
all `g` near `1` in `Gal(PadicAlgCl p / ℚ_p)`, then `a = algebraMap R K (ι α) * b` for some `α` in
a finite extension `E / ℚ_p`. -/
theorem exists_mem_fixedField_mul_eq_of_eventually_mul_smul_eq {a b : K} (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * g • a = g • b * a) :
    ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
      FiniteDimensional ℚ_[p] E ∧ ∃ α ∈ E, a = algebraMap R K (ι α) * b := by
  obtain ⟨E, hE_fin, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp h_ratio
  have hopen : Set.range E.fixingSubgroup.subtype ∈
      𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
    rw [Subgroup.coe_subtype, Subtype.range_coe]
    exact (IntermediateField.fixingSubgroup_isOpen E).mem_nhds E.fixingSubgroup.one_mem
  have hfix : ∀ g : E.fixingSubgroup, g • (a / b) = a / b := fun g ↦ by
    have hgb : g • b ≠ 0 := by
      simpa only [Subgroup.smul_def, smul_zero] using
        (MulAction.injective (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).ne hb
    have hdiv : g • (a / b) = (g • a) / (g • b) :=
      map_div₀ (MulSemiringAction.toRingHom E.fixingSubgroup K g) a b
    have hg : b * (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) • a =
        (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) • b * a := hE g.property
    rw [hdiv, div_eq_div_iff hgb hb, Subgroup.smul_def, Subgroup.smul_def, mul_comm _ b, mul_comm a,
      hg]
  obtain ⟨α, hα, hα_eq⟩ := (forall_smul_eq_iff_exists_eq_algebraMap E.fixingSubgroup.subtype hopen
    (fun g r ↦ hmap g r) θ (fun g r ↦ hθ_smul g r) ι hθ_ι (fun g a ↦ hι_smul g a) ht
    (fun g ↦ ht_smul g)).mp hfix
  rw [Subgroup.range_subtype, InfiniteGalois.fixedField_fixingSubgroup E] at hα
  exact ⟨E, hE_fin, α, hα, (div_eq_iff hb).mp hα_eq⟩

/-- **Ratios of periods fixed near `1`.** If `b' ≠ 0` in a localization `B` of `A` embedding
equivariantly into `K` and `b' * g • b = g • b' * b` for `g` near `1` in `Gal(PadicAlgCl p / ℚ_p)`,
then `ϖ k ^ r • b = w • b'` for some chart index `k`, `r : ℕ`, and `w : W k`. -/
theorem exists_pow_smul_eq_smul_of_eventually_mul_smul_eq
    {A B κ : Type*} {W : κ → Type*} {J : κ → Type*} [Algebra ℚ_[p] K]
    (hι_rat : ∀ q : ℚ_[p],
      algebraMap R K (ι (algebraMap ℚ_[p] (PadicAlgCl p) q)) = algebraMap ℚ_[p] K q)
    [CommRing A] [Algebra ℚ_[p] A] [Algebra A K] [IsScalarTower ℚ_[p] A K] [FaithfulSMul A K]
    [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K] [FaithfulSMul B K]
    {M : Submonoid A} [IsLocalization M B]
    [MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) B]
    (hB_smul : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : B),
      g • algebraMap B K x = algebraMap B K (g • x))
    [∀ k, CommRing (W k)] [∀ k, IsDomain (W k)] [∀ k, IsDiscreteValuationRing (W k)]
    [∀ k, Algebra (W k) A] [∀ k, Algebra (W k) B] [∀ k, Algebra (W k) K]
    [∀ k, IsScalarTower (W k) A K] [∀ k, IsScalarTower (W k) B K]
    (ϖ : ∀ k, W k) (hϖ : ∀ k, Irreducible (ϖ k))
    (hW_int : ∀ k (w : W k), IsIntegral ℚ_[p] (algebraMap (W k) K w))
    (hchart : ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] E →
      ∃ (k : κ) (z : A) (S_B : Set A) (coord : J k → A → A),
        IsCoprime z (algebraMap (W k) A (ϖ k)) ∧
        (∀ x : A, (∀ n : ℕ, z ^ n ∣ x) → x = 0) ∧
        (∀ (n : ℕ) (x : A), z ^ n ≠ 0 → z ^ n * x ∈ S_B → x ∈ S_B) ∧
        (∀ x ∈ S_B, ∀ᶠ m : ℕ in atTop,
          ∃ (w : W k) (u : A), ϖ k ^ m • x = algebraMap (W k) A w + z * u) ∧
        (∀ i x, coord i x ∈ S_B) ∧
        (∀ x : A, (∀ i, coord i x = 0) → x = 0) ∧
        (∀ α ∈ E, ∀ i {x y : A},
          algebraMap A K x = algebraMap R K (ι α) * algebraMap A K y →
          algebraMap A K (coord i x) = algebraMap R K (ι α) * algebraMap A K (coord i y)))
    {b b' : B} (hb' : b' ≠ 0)
    (h_ratio : ∀ᶠ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b' * g • b = g • b' * b) :
    ∃ (k : κ) (r : ℕ) (w : W k), ϖ k ^ r • b = w • b' := by
  have hb'_K : algebraMap B K b' ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective B K).ne hb'
  have h_ratio_K : ∀ᶠ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1,
      algebraMap B K b' * g • algebraMap B K b = g • algebraMap B K b' * algebraMap B K b :=
    h_ratio.mono fun g hg ↦ by simpa only [map_mul, hB_smul] using congrArg (algebraMap B K) hg
  obtain ⟨E, hE_fin, α, hαE, hab⟩ := exists_mem_fixedField_mul_eq_of_eventually_mul_smul_eq
    hmap θ hθ_smul ι hθ_ι hι_smul ht ht_smul hb'_K h_ratio_K
  obtain ⟨k, z, S_B, coord, hcop, hz_sep, hSB_sat, hSB_dec, hcoord_mem, hcoord_sep, hcoord_ratio⟩ :=
    hchart E hE_fin
  let f : PadicAlgCl p →ₐ[ℚ_[p]] K :=
    { toRingHom := (algebraMap R K).comp ι, commutes' := hι_rat }
  have hα_int : IsIntegral ℚ_[p] (algebraMap R K (ι α)) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) α).map f
  exact ⟨k, exists_pow_smul_eq_smul_of_localization_ratio (M := M) (hϖ k) (hW_int k) hcop
    hz_sep hSB_sat hSB_dec hα_int coord hcoord_mem hcoord_sep (hcoord_ratio α hαE) hb' hab⟩

end DeRhamFixedRatio

end TauCeti.PadicComplex
