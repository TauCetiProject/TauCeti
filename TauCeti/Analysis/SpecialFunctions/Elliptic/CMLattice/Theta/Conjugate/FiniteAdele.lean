/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Lattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence
import TauCeti.NumberTheory.Multiquadratic.Quadratic.SquareIdealRepresentative
import TauCeti.NumberTheory.NumberField.Quadratic.IdealLattice
import TauCeti.NumberTheory.QuadraticOrder.Maximal
import TauCeti.RingTheory.Algebraic.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

/-!
# Complex multiplication for translates of theta functions via finite adeles

The finite-set transport theorem matches translates by multiples of any fixed period.
Taking a cluster point in a compact set of finite adeles gives one multiplier for all
translates. Congruence modulo a sufficiently divisible ideal makes the match locally constant.

For prime `d ≡ 7 mod 8`, the square ideal representative of the conjugate lattice also gives
the scale of the translates and the corresponding covolume.

## Provenance

Adapted from [ShortProof], `New.CMLattice.exists_finAdele_taylorVia_twistedTranslate_theta` and
`New.CMLattice.complex_multiplication_theta` in `grh/src/Lib/CM/ChowlaSelberg.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated here for arbitrary conjugate CM lattices `(L', t', σ a₁)` without choosing a fixed
`galConjugate`, and with the finite-adele limit generalized to an arbitrary number field `K`.
-/

@[expose] public section

open Complex NumberField QuadraticAlgebra TauCeti TauCeti.QuadraticOrder
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors Pointwise Real

namespace PeriodPair.IsCMLattice

private theorem exists_mem_nhds_sub_eq_natCast_mul {K : Type*} [Field K] [NumberField K]
    (a : FiniteAdeleRing (𝓞 K) K) {N : ℕ} (hN : N ≠ 0) :
    ∃ U ∈ nhds a, ∀ x y : K,
      algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈ U →
      algebraMap K (FiniteAdeleRing (𝓞 K) K) y ∈ U →
      ∃ r : 𝓞 K, x - y = (N : K) * (r : K) := by
  let ι := algebraMap K (FiniteAdeleRing (𝓞 K) K)
  let f := fun z ↦ ι ((N : K)⁻¹) * (z - a)
  have hf : Continuous f := continuous_const.mul (continuous_sub_right a)
  refine ⟨f ⁻¹' (integralAdeles (𝓞 K) K : Set _),
    ((isOpen_integralAdeles _ _).preimage hf).mem_nhds (by simp [f]), fun x y hx hy ↦ ?_⟩
  have h : ι ((x - y) / (N : K)) ∈ integralAdeles (𝓞 K) K := by
    rw [div_eq_inv_mul, map_mul, map_sub, ← sub_sub_sub_cancel_right (ι x) (ι y) a, mul_sub]
    exact sub_mem hx hy
  obtain ⟨r, hr⟩ := (algebraMap_mem_integralAdeles_iff _).mp h
  exact ⟨r, by rw [mul_comm, ← div_eq_iff (Nat.cast_ne_zero.mpr hN)]; exact hr.symm⟩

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
  let e := Algebra.natDenominator u⁻¹
  have he : e ≠ 0 :=
    Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (Algebra.IsAlgebraic.isAlgebraic _)
  have hΩ : Ω * e ∈ L.lattice := by
    let r : 𝓞 K := ⟨_, Algebra.isIntegral_natDenominator_smul u⁻¹⟩
    have hr : (r : K) = (e : K) * u⁻¹ := nsmul_eq_mul e _
    have h := Submodule.mem_leftOrder_iff.mp (hφ r) _ L.ω₁_mem_lattice
    rw [← hu, hr, map_mul, map_natCast, map_inv₀] at h
    convert h using 1
    field_simp [(map_ne_zero φ).mpr hu₀]
  let m := Algebra.natDenominator x
  have hm : m ≠ 0 :=
    Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (Algebra.IsAlgebraic.isAlgebraic x)
  let a : 𝓞 K := ⟨_, Algebra.isIntegral_natDenominator_smul x⟩
  have ha : (a : K) = (m : K) * x := nsmul_eq_mul m x
  obtain ⟨U, hU, hsub⟩ := exists_mem_nhds_sub_eq_natCast_mul z
    (mul_ne_zero (mul_ne_zero two_ne_zero hm) he)
  refine ⟨U, hU, fun b x' hb hx hx' ↦ ?_⟩
  obtain ⟨r, hr⟩ := hsub _ _ hx' hx
  have hpt : φ (b * x) * Ω = φ x * (Ω * φ b) := by rw [map_mul]; ring
  have htor : (m : ℂ) * (φ (b * x) * Ω) ∈ L.lattice := by
    rw [hpt, ← mul_assoc, ← map_natCast φ, ← map_mul, ← ha]
    exact Submodule.mem_leftOrder_iff.mp (hφ a) _ hb
  have hshift : φ x' * Ω - φ (b * x) * Ω = 2 * (m : ℂ) * (φ (r : K) * (Ω * e)) := by
    rw [← sub_mul, ← map_sub, hr, map_mul, map_natCast]
    push_cast
    ring
  have hrlat := Submodule.mem_leftOrder_iff.mp (hφ r) _ hΩ
  rw [L.twistedTranslate_translatedTheta_eq_of_sub_eq_two_mul ht htor hrlat hshift, hpt]

/-- **Finite-adele action on conjugate translates.** Let `(L, t, a₁)` and `(L', t', σ a₁)` be CM
lattices for `d ≡ 7 mod 8` with `σ ω = ω`, and let `φ : K →+* ℂ` be an embedding of a number field
whose ring of integers acts on `L.lattice`. If `Ω₀ ∈ L.lattice` and `L'.lattice` lies
in `Ω e⁻¹ φ(𝒪_K)`, then there is a finite adele `β ∈ 𝔸_{K,f}` such that for each `x ∈ K` and each
`x' ∈ K` close enough to `β x` in `𝔸_{K,f}`, `σ` sends the Taylor series at `0` of
`T_{φ(x) Ω₀} θ` to that of `T'_{φ(x') Ω} θ'`. -/
theorem exists_finAdele_taylorSeries_twistedTranslate_eq_map
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {L L' : PeriodPair} {d : ℕ} {t t' a₁ : ℂ}
    (hC : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ)
    (hσ : σ (cmOmega d) = cmOmega d) (hC' : L'.IsNormalizedPointed t' (σ a₁))
    (hφ : ∀ a : 𝓞 K, φ (a : K) ∈ L.lattice.leftOrder)
    {Ω₀ : ℂ} (hΩ₀ : Ω₀ ∈ L.lattice)
    {Ω : ℂ} {e : ℕ}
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
    hC.exists_taylorSeries_twistedTranslate_eq_map hd σ hσ hC' hΩ₀
      (S.image φ) (fun s hs ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
        refine ⟨Algebra.natDenominator x, Int.natCast_ne_zero.mpr
          (Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (Algebra.IsAlgebraic.isAlgebraic x)),
          ?_⟩
        rw [Int.cast_natCast, ← map_natCast φ, ← map_mul, ← nsmul_eq_mul]
        exact hφ ⟨_, Algebra.isIntegral_natDenominator_smul x⟩)
  choose a ha using fun S ↦ h_le _ (hv S)
  let b (S : Finset K) := (a S : K) / e
  have hb_cpt (S : Finset K) : ι (b S) ∈ ι ((e : K)⁻¹) •
      (integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
    refine ⟨ι (a S : K), (algebraMap_mem_integralAdeles_iff _).mpr ⟨a S, rfl⟩, ?_⟩
    simp only [b, ι, smul_eq_mul, div_eq_inv_mul, map_mul]
  have hcomp : IsCompact (ι ((e : K)⁻¹) •
      (integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))) :=
    (isCompact_integralAdeles (R := 𝓞 K) (K := K)).smul _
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

private theorem exists_normalized_square {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hD : TauCeti.Multiquadratic.IsPrimeDiscriminant (NumberField.discr K))
    (φ : K →+* ℂ) (c : ℂˣ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {L : Submodule ℤ ℂ}
    (hL : (L : Set ℂ) = ((c : ℂ) * φ ·) '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K)) :
    ∃ (Ω : ℂˣ) (𝔠 : (Ideal (𝓞 K))⁰),
      (∀ z : ℂ, z ∈ L ↔ ∃ a ∈ 𝔠.val ^ 2,
        (Ω : ℂ) * φ ((a : K) / 𝔠.val.absNorm) = z) ∧
      (Ω : ℂ) * 𝔠.val.absNorm ∈ L ∧
      ZLattice.covolume L = ‖(Ω : ℂ)‖ ^ 2 * √|(NumberField.discr K : ℝ)| / 2 := by
  obtain ⟨w, J, hw⟩ :=
    TauCeti.Multiquadratic.exists_image_mul_eq_image_mul_sq_of_isPrimeDiscriminant hK hD φ c I
  have hn : (J.val.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
  let Ω := w * Units.mk0 (J.val.absNorm : ℂ) hn
  have h (z : ℂ) : z ∈ L ↔
      ∃ y ∈ (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2, (w : ℂ) * φ y = z :=
    Set.ext_iff.mp (hL.trans hw) z
  have h_lat (z : ℂ) : z ∈ L ↔ ∃ a ∈ J.val ^ 2,
      (Ω : ℂ) * φ ((a : K) / J.val.absNorm) = z := by
    rw [h, ← FractionalIdeal.coeIdeal_pow]
    have cancel (a : 𝓞 K) : (Ω : ℂ) * φ ((a : K) / J.val.absNorm) = (w : ℂ) * φ (a : K) := by
      rw [map_div₀, map_natCast, Units.val_mul, Units.val_mk0]
      field_simp
    simp only [cancel, FractionalIdeal.mem_coeIdeal]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hz⟩ ↦ ⟨a, ha, hz⟩,
      fun ⟨a, ha, hz⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, hz⟩⟩
  let 𝔠 := J.val
  have h_mult : (Ω : ℂ) * 𝔠.absNorm ∈ L := by
    refine (h_lat _).mpr ⟨(𝔠.absNorm : 𝓞 K) ^ 2, Ideal.pow_mem_pow 𝔠.absNorm_mem 2, ?_⟩
    have hcast : (((𝔠.absNorm : 𝓞 K) ^ 2 : 𝓞 K) : K) = (𝔠.absNorm : K) ^ 2 := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_natCast]
    rw [hcast, map_div₀, map_pow, map_natCast, sq]
    field_simp [hn, 𝔠]
  refine ⟨Ω, J, h_lat, h_mult, ?_⟩
  · let A := (FractionalIdeal.mk0 K J) ^ 2
    have hlat : L = (w : ℂ) • ((A : Submodule (𝓞 K) K).restrictScalars ℤ).map
        φ.toAddMonoidHom.toIntLinearMap := by
      ext z
      rw [h, Submodule.mem_smul_pointwise_iff_exists]
      simp only [Submodule.mem_map, Submodule.restrictScalars_mem, smul_eq_mul]
      -- A is the fractional ideal J² and the linear map evaluates to φ.
      exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, hz⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, hz⟩⟩
    rw [hlat, mixedEmbedding.covolume_smul_map_fractionalIdeal hK]
    simp [A, Ω, FractionalIdeal.mk0, FractionalIdeal.coeIdeal_absNorm, mul_pow, mul_assoc]

private theorem exists_cm_square {d : ℕ} (hp : Nat.Prime d) {L : PeriodPair}
    (hmul : ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice) :
    let hD0 : (-d : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)
    let φ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0 →+* ℂ :=
      (complexEmbedding (Int.cast_nonpos.mpr hD0)).toRingHom
    haveI : Fact (¬ IsSquare (-d : ℤ)) :=
      ⟨fun h ↦ by linarith [h.nonneg, hp.pos]⟩
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    (∀ a : 𝓞 K, φ (a : K) ∈ L.lattice.leftOrder) ∧
    ∃ (Ω : ℂˣ) (𝔠 : (Ideal (𝓞 K))⁰),
      (∀ z : ℂ, z ∈ L.lattice ↔ ∃ a ∈ 𝔠.val ^ 2,
        (Ω : ℂ) * φ ((a : K) / 𝔠.val.absNorm) = z) ∧
      (Ω : ℂ) * 𝔠.val.absNorm ∈ L.lattice ∧
      ZLattice.covolume L.lattice = ‖(Ω : ℂ)‖ ^ 2 * √(d : ℝ) / 2 := by
  intro hD0 φ K
  let : NeZero d := ⟨hp.ne_zero⟩
  have hd := mod_four_eq_three_of_cmOmega_mul_mem hmul
  let hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1 := Or.inr (by omega)
  have hprimeDiscr_neg : TauCeti.Multiquadratic.IsPrimeDiscriminant (-d : ℤ) := by
    rw [← TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hd]
    exact TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp
      (hp.odd_of_ne_two (by omega))
  have hfund : Int.IsFundamentalDiscr (-d : ℤ) := hprimeDiscr_neg.isFundamentalDiscr
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [leftOrder_eq_complexOrder_of_cmOmega_mul_mem hp.squarefree hmul hD,
      ← map_toSubalgebra_eq_complexOrder hD0 hD φ]
    exact ⟨(a : K), (toSubalgebra_eq_integralClosure_iff (-d : ℤ) hD).mpr hfund ▸ a.property, rfl⟩
  have hdiscr : NumberField.discr K = (-d : ℤ) :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hfund
  have hprimeDiscr : TauCeti.Multiquadratic.IsPrimeDiscriminant (NumberField.discr K) :=
    hdiscr.symm ▸ hprimeDiscr_neg
  obtain ⟨𝒞, h𝒞⟩ := L.exists_isInIdealClass hp.squarefree hmul
  obtain ⟨𝔞, c, -, hc⟩ := L.isInIdealClass_iff.mp h𝒞
  let I := fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund 𝔞
  have : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr
    (by exact_mod_cast lt_of_le_of_ne hD0 hfund.ne_zero)
  simpa only [hdiscr, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    using exists_normalized_square (L := L.lattice) (QuadraticAlgebra.finrank_eq_two _ _)
      hprimeDiscr φ c I (by
      ext z
      simp only [SetLike.mem_coe, hc, Submodule.mem_map, mem_complexFractionalIdeal_iff,
        LinearMap.mulLeft_apply, Set.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ ↦
          ⟨y, (mem_fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund).mpr hy, hyz⟩,
        fun ⟨y, hy, hyz⟩ ↦
          ⟨φ y, ⟨y, (mem_fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund).mp hy, rfl⟩, hyz⟩⟩)

/-- Complex multiplication for theta translates without reciprocity. The square ideal,
covolume, period Ω N(𝔠) and finite-adele action use a common scale Ω. -/
theorem complex_multiplication_theta {d : ℕ} (hp : Nat.Prime d) (hd : d % 8 = 7)
    {L L' : PeriodPair} {t t' a₁ : ℂ}
    (hC : L.IsCMLattice d t a₁) (σ : ℂ ≃+* ℂ) (hσ : σ (cmOmega d) = cmOmega d)
    (hC' : L'.IsNormalizedPointed t' (σ a₁)) {Ω₀ : ℂ} (h₀ : Ω₀ ∈ L.lattice) :
    let hD0 : (-d : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)
    let φ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0 →+* ℂ :=
      (complexEmbedding (Int.cast_nonpos.mpr hD0)).toRingHom
    haveI : Fact (¬ IsSquare (-d : ℤ)) :=
      ⟨fun h ↦ by linarith [h.nonneg, hp.pos]⟩
    ∃ (Ω : ℂˣ) (𝔠 : Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)))
      (β : FiniteAdeleRing (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)),
      𝔠 ≠ ⊥ ∧
      (∀ z : ℂ, z ∈ L'.lattice ↔
        ∃ a ∈ 𝔠 ^ 2, (Ω : ℂ) * φ ((a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) / 𝔠.absNorm) = z) ∧
      ZLattice.covolume L'.lattice = ‖(Ω : ℂ)‖ ^ 2 * √(d : ℝ) / 2 ∧
      (Ω : ℂ) * 𝔠.absNorm ∈ L'.lattice ∧
      (∀ x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0,
        ∃ U ∈ nhds (β * algebraMap _ (FiniteAdeleRing (𝓞 _) _) x),
          ∀ x' : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0,
            algebraMap _ (FiniteAdeleRing (𝓞 _) _) x' ∈ U →
              taylorSeries ((ZLattice.sigmaSignData L'.lattice).twistedTranslate (φ x' * Ω)
                  (L'.translatedTheta t')) 0 =
                PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries
                  ((ZLattice.sigmaSignData L.lattice).twistedTranslate (φ x * Ω₀)
                    (L.translatedTheta t)) 0)) := by
  intro hD0 φ
  let : NeZero d := ⟨hp.ne_zero⟩
  have htarget := hC.of_isNormalizedPointed_map hd σ hC'
  obtain ⟨hφ, Ω, ⟨𝔠, h𝔠⟩, h_lat, h_mult, h_area⟩ :=
    exists_cm_square hp (L := L') fun _ hl ↦ htarget.isCMPoint.cmOmega_mul_mem hl
  obtain ⟨β, hβ⟩ := hC.exists_finAdele_taylorSeries_twistedTranslate_eq_map φ hd σ hσ hC'
    (fun a ↦ (hC.leftOrder_eq_of_galConjugate hd σ hC').ge (hφ a)) h₀ (fun v hv ↦ by
      obtain ⟨a, -, rfl⟩ := (h_lat v).mp hv
      exact ⟨a, rfl⟩)
  exact ⟨Ω, 𝔠, β, nonZeroDivisors.ne_zero h𝔠, h_lat, h_area, h_mult, hβ⟩

end PeriodPair.IsCMLattice
