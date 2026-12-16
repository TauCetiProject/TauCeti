/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal.Square
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

/-!
# Complex multiplication for translates of theta functions via finite adeles

A cluster point of finite approximations gives one multiplier for every source translate.
Congruence modulo a sufficiently divisible ideal makes the match locally constant.

## Provenance

Adapted from [ShortProof], `New.CMLattice.exists_finAdele_taylorVia_twistedTranslate_theta` and
`New.CMLattice.complex_multiplication_theta` in `grh/src/Lib/CM/ChowlaSelberg.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section
open Complex NumberField QuadraticAlgebra TauCeti
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors Pointwise Real

namespace PeriodPair.IsCMLattice

private theorem exists_nhds_twistedTranslate_eq
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {L : PeriodPair} {t : ℂ} (ht : 2 * t ∈ L.lattice)
    (hφ : ∀ a : 𝓞 K, φ (a : K) ∈ L.lattice.leftOrder)
    {Ω : ℂ} {u : K} (hu : Ω * φ u = L.ω₁)
    (x : K) (z : FiniteAdeleRing (𝓞 K) K) :
    ∃ U ∈ nhds z, ∀ b x' : K, Ω * φ b ∈ L.lattice →
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (b * x) ∈ U →
      algebraMap K (FiniteAdeleRing (𝓞 K) K) x' ∈ U →
      (ZLattice.sigmaSignData L.lattice).twistedTranslate (φ x' * Ω) (L.translatedTheta t) =
        (ZLattice.sigmaSignData L.lattice).twistedTranslate (φ x * (Ω * φ b))
          (L.translatedTheta t) := by
  -- Clear the denominator of u⁻¹ to obtain an integral multiple of Ω in the lattice.
  have hu₀ : u ≠ 0 := fun h ↦ L.ω₁_ne_zero (by rw [← hu, h, map_zero, mul_zero])
  have alg (y : K) : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨e, r, he, hr⟩ := (alg u⁻¹).exists_nsmul_eq (𝓞 K)
  have hΩ : Ω * e ∈ L.lattice := by
    have h := Submodule.mem_leftOrder_iff.mp (hφ r) _ L.ω₁_mem_lattice
    rw [← hu, RingOfIntegers.coe_eq_algebraMap, ← hr, nsmul_eq_mul] at h
    rw [map_mul, map_natCast, map_inv₀] at h
    convert h using 1
    field_simp [(map_ne_zero φ).mpr hu₀]
  obtain ⟨m, a, hm, ha⟩ := (alg x).exists_nsmul_eq (𝓞 K)
  have hN : ((2 * m * e : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let I := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((2 * m * e : ℕ) : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hN)
  obtain ⟨U, hU, hsub⟩ := exists_mem_nhds_sub_mem_fractionalIdeal z I
  refine ⟨U, hU, fun b x' hb hx hx' ↦ ?_⟩
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).mp (hsub _ _ hx' hx)
  rw [Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap, mul_comm] at hr
  have hpt : φ (b * x) * Ω = φ x * (Ω * φ b) := by rw [map_mul]; ring
  have htor : (m : ℂ) * (φ (b * x) * Ω) ∈ L.lattice := by
    rw [hpt, ← mul_assoc, ← map_natCast φ, ← map_mul, ← nsmul_eq_mul, ha]
    exact Submodule.mem_leftOrder_iff.mp (hφ a) _ hb
  have hshift : φ x' * Ω - φ (b * x) * Ω = 2 * (m : ℂ) * (φ (r : K) * (Ω * e)) := by
    rw [← sub_mul, ← map_sub, ← hr, map_mul, map_natCast]
    push_cast
    ring
  have hrlat := Submodule.mem_leftOrder_iff.mp (hφ r) _ hΩ
  rw [L.twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul ht htor hrlat hshift, hpt]

/-- One finite adele matches the conjugate Taylor series for all multiples of a period,
locally around each βx, provided the target lattice lies in Ω e⁻¹ φ(𝒪_K). -/
theorem exists_finAdele_taylorSeries_twistedTranslate_eq_map
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}
    (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hσ : σ (cmOmega d) = cmOmega d) (hC' : L'.IsNormalizedPointed t' (σ a₁))
    (hφ : ∀ a : 𝓞 K, φ (a : K) ∈ L.lattice.leftOrder)
    {Ω₀ : ℂ} (hΩ₀ : Ω₀ ∈ L.lattice) {Ω : ℂ} {e : ℕ}
    (h_le : ∀ v ∈ L'.lattice, ∃ a : 𝓞 K, Ω * φ ((a : K) / e) = v) :
    ∃ β : FiniteAdeleRing (𝓞 K) K, ∀ x : K,
      ∃ U ∈ nhds (β * algebraMap K (FiniteAdeleRing (𝓞 K) K) x),
        ∀ x' : K, algebraMap K (FiniteAdeleRing (𝓞 K) K) x' ∈ U →
          taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (φ x' * Ω)
              (L'.translatedTheta t')) 0 =
            PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
              ((ZLattice.sigmaSignData L.lattice).twistedTranslate (φ x * Ω₀)
                (L.translatedTheta t)) 0) := by
  classical
  let ι := algebraMap K (FiniteAdeleRing (𝓞 K) K)
  choose v hv htr using fun S : Finset K ↦
    hC.exists_taylorSeries_twistedTranslate_eq_map hd σ hσ hC' hΩ₀ (S.image φ) (fun s hs ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
        have hx := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
          (Algebra.IsAlgebraic.isAlgebraic x)
        obtain ⟨m, a, hm, ha⟩ := hx.exists_nsmul_eq (𝓞 K)
        refine ⟨m, Int.natCast_ne_zero.mpr hm, ?_⟩
        rw [Int.cast_natCast, ← map_natCast φ, ← map_mul, ← nsmul_eq_mul, ha]
        exact hφ a)
  choose a ha using fun S ↦ h_le _ (hv S)
  let b (S : Finset K) := (a S : K) / e
  have hb_cpt (S : Finset K) : ι (b S) ∈ ι ((e : K)⁻¹) •
      (integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
    refine ⟨ι (a S : K), (algebraMap_mem_integralAdeles_iff _).mpr ⟨a S, rfl⟩, ?_⟩
    simp only [b, ι, smul_eq_mul, div_eq_inv_mul, map_mul]
  have hcomp := (isCompact_integralAdeles (R := 𝓞 K) (K := K)).smul (ι ((e : K)⁻¹))
  obtain ⟨β, -, hβ⟩ := hcomp.exists_mapClusterPt_of_frequently
    (l := (Filter.atTop : Filter (Finset K))) (.of_forall hb_cpt)
  refine ⟨β, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_le _ L'.ω₁_mem_lattice
  obtain ⟨U, hU, hmatch⟩ := exists_nhds_twistedTranslate_eq φ hC'.two_mul_mem
    (fun a ↦ (hC.leftOrder_eq_of_galConjugate hd σ hC').le (hφ a)) hu x (β * ι x)
  refine ⟨U, hU, fun x' hx' ↦ ?_⟩
  have hfreq : ∃ᶠ S : Finset K in Filter.atTop, ι (b S) * ι x ∈ U :=
    hβ.frequently ((continuous_mul_const (ι x)).continuousAt.preimage_mem_nhds hU)
  obtain ⟨S, hS, hS_near⟩ := hfreq.forall_exists_of_atTop {x}
  have hper : Ω * φ (b S) = v S := ha S
  rw [hmatch (b S) x' (hper.symm ▸ hv S) (by rwa [map_mul]) hx', hper]
  exact htr S _ (Finset.mem_image_of_mem φ (hS (Finset.mem_singleton_self x)))

/-- Complex multiplication for theta translates, with a common scale for area and periods. -/
theorem complex_multiplication_theta {d : ℕ} (hp : Nat.Prime d) (hd : d % 8 = 7)
    {L L' : PeriodPair} {t t' a₁ : ℂ}
    (hC : L.IsCMLattice d t a₁) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (hC' : L'.IsNormalizedPointed t' (σ a₁)) {Ω₀ : ℂ} (h₀ : Ω₀ ∈ L.lattice) :
    let hD0 : (-d : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)
    let φ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0 →+* ℂ :=
      (complexEmbedding (Int.cast_nonpos.mpr hD0)).toRingHom
    haveI : NeZero d := ⟨hp.ne_zero⟩
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    ∃ (Ω : ℂˣ) (𝔠 : Ideal (𝓞 K)) (β : FiniteAdeleRing (𝓞 K) K),
      𝔠 ≠ ⊥ ∧
      (∀ z : ℂ, z ∈ L'.lattice ↔
        ∃ a ∈ 𝔠 ^ 2, (Ω : ℂ) * φ ((a : K) / 𝔠.absNorm) = z) ∧
      ZLattice.covolume L'.lattice = ‖(Ω : ℂ)‖ ^ 2 * √(d : ℝ) / 2 ∧
      (Ω : ℂ) * 𝔠.absNorm ∈ L'.lattice ∧
      (∀ x : K, ∃ U ∈ nhds (β * algebraMap _ (FiniteAdeleRing (𝓞 _) _) x),
          ∀ x' : K, algebraMap _ (FiniteAdeleRing (𝓞 _) _) x' ∈ U →
              taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (φ x' * Ω)
                  (L'.translatedTheta t')) 0 =
                PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
                  ((ZLattice.sigmaSignData L.lattice).twistedTranslate (φ x * Ω₀)
                    (L.translatedTheta t)) 0)) := by
  intro hD0 φ K
  let : NeZero d := ⟨hp.ne_zero⟩
  obtain ⟨hφ, Ω, ⟨𝔠, h𝔠⟩, h_lat, h_mult, h_area⟩ :=
    exists_cm_square_of_cmOmega_mul_mem hp (L := L') fun _ hl ↦
      (hC.of_isNormalizedPointed_map hd σ hC').isCMPoint.cmOmega_mul_mem hl
  obtain ⟨β, hβ⟩ := hC.exists_finAdele_taylorSeries_twistedTranslate_eq_map φ hd σ hσ hC'
    (fun a ↦ (hC.leftOrder_eq_of_galConjugate hd σ hC').ge (hφ a)) h₀ (fun v hv ↦ by
      obtain ⟨a, -, rfl⟩ := (h_lat v).mp hv
      exact ⟨a, rfl⟩)
  exact ⟨Ω, 𝔠, β, nonZeroDivisors.ne_zero h𝔠, h_lat, h_area, h_mult, hβ⟩

end PeriodPair.IsCMLattice
