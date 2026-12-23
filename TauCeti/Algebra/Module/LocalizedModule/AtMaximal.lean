/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Direct-sum decomposition of modules into localizations at maximal ideals

Let `B` be a commutative ring and `M` a `B`-module every cyclic submodule `B ∙ x` of which is
Artinian (for instance, a module over an Artinian ring, or a union of finite submodules). For each
`x ∈ M`, the quotient `B ⧸ (B ∙ x).annihilator` is a commutative Artinian ring, so its localization
at maximal ideals yields a canonical `B`-linear isomorphism
`M ≃ₗ[B] ⨁ 𝔐, LocalizedModule.AtPrime 𝔐.val.asIdeal M`, indexed by the maximal ideals `𝔐` of `B`
with nontrivial localization (`LocalizedModule.directSumAtMaximalEquiv`). Moreover, every element of
a maximal ideal `𝔐` acts locally nilpotently on `LocalizedModule.AtPrime 𝔐 M`
(`LocalizedModule.exists_pow_smul_eq_zero_atMaximal`).

When `B` is an algebra over a commutative ring `A` and every maximal ideal `𝔐` in the support of
`M` contracts to a maximal ideal of `A`, localizing `M` at any prime ideal `𝔭` of `A` isolates
the summands lying over `𝔭`: the canonical map
`M →ₗ[A] ⨁_{𝔐 | 𝔐.under A = 𝔭} LocalizedModule.AtPrime 𝔐.val.asIdeal M` is a localization at `𝔭`
(`LocalizedModule.isLocalizedModule_toDirectSumAtMaximalOver`), giving an `A`-linear isomorphism
`LocalizedModule.atPrimeEquivDirectSumOver`. Consequently, `LocalizedModule.AtPrime 𝔭 M` vanishes
if and only if every `LocalizedModule.AtPrime 𝔐 M` with `𝔐.under A = 𝔭` vanishes
(`LocalizedModule.subsingleton_atPrime_iff_forall_over`).

## Main definitions and results

* `LocalizedModule.exists_pow_smul_eq_zero_of_isArtinian_span`,
  `LocalizedModule.exists_pow_smul_eq_zero_atMaximal`: local nilpotence of a maximal ideal on
  `LocalizedModule.AtPrime 𝔐 M`.
* `LocalizedModule.finite_support_mk_atMaximal`: for `x` with `B ∙ x` Artinian, `x / 1` is nonzero
  in `LocalizedModule.AtPrime 𝔐 M` for only finitely many maximal ideals `𝔐`.
* `LocalizedModule.directSumAtMaximalEquiv`: the canonical decomposition of `M` as the direct sum
  of its localizations at maximal ideals with nontrivial localization.
* `LocalizedModule.toDirectSumAtMaximalOver`,
  `LocalizedModule.isLocalizedModule_toDirectSumAtMaximalOver`,
  `LocalizedModule.atPrimeEquivDirectSumOver`: localization along `A →+* B` as the direct sum of
  localizations at maximal ideals lying over `𝔭`.
* `LocalizedModule.subsingleton_atPrime_iff_forall_over`,
  `LocalizedModule.nontrivial_atPrime_iff_exists_over`: vanishing and nontriviality of the
  localization at `𝔭` tested at the maximal ideals lying over `𝔭`.

## References

* [The Stacks Project, Lemma 10.53.6 (Tag 00JB)](https://stacks.math.columbia.edu/tag/00JB).
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, §2.8, proof of Theorem 1.1.
-/

public section

open DirectSum Submodule
open scoped Finset

namespace LocalizedModule

private theorem isArtinianRing_quotient_annihilator_span {B M : Type*} [CommRing B]
    [AddCommGroup M] [Module B M] {x : M} (hx : IsArtinian B (B ∙ x)) :
    IsArtinianRing (B ⧸ (B ∙ x).annihilator) := by
  let e : (B ⧸ (B ∙ x).annihilator) ≃ₗ[B] (B ∙ x) :=
    (Submodule.quotEquivOfEq _ _ (Submodule.annihilator_span_singleton x)) ≪≫ₗ
      (LinearMap.toSpanSingleton B M x).quotKerEquivRange ≪≫ₗ
      LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton x)
  have : IsArtinian B (B ⧸ (B ∙ x).annihilator) := isArtinian_of_linearEquiv e.symm
  exact isArtinian_of_tower B this

private theorem exists_mul_sub_one_eq_neg_pow {R : Type*} [CommRing R]
    (𝔪₀ : MaximalSpectrum R) {s : R} (hs : s ∉ 𝔪₀.asIdeal) (n : ℕ) :
    ∃ u v : R, v ∈ 𝔪₀.asIdeal ∧ s * u - 1 = -v ^ n := by
  have hsup : Ideal.span {s} ⊔ 𝔪₀.asIdeal = ⊤ := by
    by_contra hne
    have hmem : s ∈ Ideal.span {s} ⊔ 𝔪₀.asIdeal :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self s)
    rw [← 𝔪₀.isMaximal.eq_of_le hne le_sup_right] at hmem
    exact hs hmem
  obtain ⟨u₀, hu₀, v, hv, hsum⟩ :=
    Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span {s} ⊔ 𝔪₀.asIdeal)
  obtain ⟨u₀, rfl⟩ := Ideal.mem_span_singleton.mp hu₀
  refine ⟨u₀ * ∑ k ∈ Finset.range n, v ^ k, v, hv, ?_⟩
  have h1 : s * u₀ = 1 - v := eq_sub_of_add_eq hsum
  have h2 : (1 - v) * ∑ k ∈ Finset.range n, v ^ k = 1 - v ^ n := by
    have hgeom : (∑ k ∈ Finset.range n, v ^ k) * (v - 1) = v ^ n - 1 := geom_sum_mul v n
    rw [mul_comm, show (1 - v) = -(v - 1) by ring, mul_neg, hgeom, neg_sub]
  calc s * (u₀ * ∑ k ∈ Finset.range n, v ^ k) - 1
      = (s * u₀) * ∑ k ∈ Finset.range n, v ^ k - 1 := by ring
    _ = (1 - v ^ n) - 1 := by rw [h1, h2]
    _ = -v ^ n := by ring

private theorem crt_idempotent_notMem {R : Type*} [CommRing R] [DecidableEq (MaximalSpectrum R)]
    {n : ℕ} (hn1 : 1 ≤ n)
    (Ψ : R ≃ₐ[R] ∀ 𝔪 : MaximalSpectrum R, R ⧸ 𝔪.asIdeal ^ n)
    (hΨ : ∀ r 𝔪, Ψ r 𝔪 = Ideal.Quotient.mk (𝔪.asIdeal ^ n) r) (𝔪 : MaximalSpectrum R) :
    Ψ.symm (Pi.single (M := fun 𝔮 : MaximalSpectrum R ↦ R ⧸ 𝔮.asIdeal ^ n) 𝔪 1) ∉
      𝔪.asIdeal := by
  intro hmem
  have h1 : Ideal.Quotient.mk (𝔪.asIdeal ^ n)
      (Ψ.symm (Pi.single (M := fun 𝔮 : MaximalSpectrum R ↦ R ⧸ 𝔮.asIdeal ^ n) 𝔪 1)) = 1 := by
    rw [← hΨ, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  have hsub : Ψ.symm (Pi.single (M := fun 𝔮 : MaximalSpectrum R ↦ R ⧸ 𝔮.asIdeal ^ n) 𝔪 1) - 1 ∈
      𝔪.asIdeal :=
    Ideal.pow_le_self (by omega : n ≠ 0)
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, h1, map_one, sub_self]))
  exact 𝔪.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _
    (by simpa using 𝔪.asIdeal.sub_mem hmem hsub) isUnit_one)

/-- In a commutative Artinian ring `R`, given a maximal ideal `𝔪₀` and `s ∉ 𝔪₀`, the Chinese
remainder decomposition `R ≃ ∏ 𝔪, R ⧸ 𝔪 ^ n` provides an idempotent `e ∉ 𝔪₀` killed modulo every
other maximal ideal, an inverse `u` of `s` on the `e`-component, and a power `n` such that
`e * r ^ n = 0` for all `r ∈ 𝔪₀`. -/
private theorem exists_crt_idempotent_and_unit {R : Type*} [CommRing R] [IsArtinianRing R]
    (𝔪₀ : MaximalSpectrum R) (s : R) (hs : s ∉ 𝔪₀.asIdeal) :
    ∃ (e u : R) (n : ℕ), e ∉ 𝔪₀.asIdeal ∧ e * e = e ∧
      (∀ 𝔪 : MaximalSpectrum R, 𝔪 ≠ 𝔪₀ → ∃ t ∉ 𝔪.asIdeal, t * e = 0) ∧
      e * (s * u - 1) = 0 ∧ (∀ r ∈ 𝔪₀.asIdeal, e * r ^ n = 0) := by
  classical
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical R
  have hn1 : 1 ≤ n := by
    by_contra h
    have hbot : (⊤ : Ideal R) = ⊥ := by
      rw [show n = 0 by omega, pow_zero, Ideal.one_eq_top, Ideal.zero_eq_bot] at hn
      exact hn
    exact 𝔪₀.isMaximal.ne_top (le_antisymm le_top (hbot ▸ bot_le))
  let Ψ : R ≃ₐ[R] ∀ 𝔪 : MaximalSpectrum R, R ⧸ 𝔪.asIdeal ^ n :=
    (AlgEquiv.quotientBot R R).symm.trans <|
      (Ideal.quotientEquivAlgOfEq R (by rw [hn, Ideal.zero_eq_bot] : (⊥ : Ideal R) = _)).trans
        (IsArtinianRing.quotNilradicalPowEquivPi R n)
  let e : R := Ψ.symm (Pi.single (M := fun 𝔮 : MaximalSpectrum R ↦ R ⧸ 𝔮.asIdeal ^ n) 𝔪₀ 1)
  have hΨe (𝔪 : MaximalSpectrum R) :
      Ψ e 𝔪 = (Pi.single (M := fun 𝔮 : MaximalSpectrum R ↦ R ⧸ 𝔮.asIdeal ^ n) 𝔪₀ 1) 𝔪 :=
    congrFun (Ψ.apply_symm_apply _) 𝔪
  have he_mul_pow (r : R) (hr : r ∈ 𝔪₀.asIdeal) : e * r ^ n = 0 :=
    Ψ.injective (funext fun 𝔪 ↦ by
      rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
        show Ψ (r ^ n) 𝔪 = Ideal.Quotient.mk (𝔪.asIdeal ^ n) (r ^ n) from rfl, hΨe 𝔪]
      by_cases h𝔪 : 𝔪 = 𝔪₀
      · subst h𝔪; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr n), mul_zero]
      · rw [Pi.single_eq_of_ne h𝔪, zero_mul])
  obtain ⟨u, v, hv, hsu⟩ := exists_mul_sub_one_eq_neg_pow 𝔪₀ hs n
  refine ⟨e, u, n, crt_idempotent_notMem hn1 Ψ (fun _ _ ↦ rfl) 𝔪₀, ?_, ?_, ?_, he_mul_pow⟩
  · exact Ψ.injective (funext fun 𝔪 ↦ by
      rw [map_mul, Pi.mul_apply, hΨe 𝔪]
      by_cases h𝔪 : 𝔪 = 𝔪₀
      · subst h𝔪; rw [Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne h𝔪, mul_zero])
  · intro 𝔪 h𝔪
    refine ⟨Ψ.symm (Pi.single (M := fun 𝔯 : MaximalSpectrum R ↦ R ⧸ 𝔯.asIdeal ^ n) 𝔪 1),
      crt_idempotent_notMem hn1 Ψ (fun _ _ ↦ rfl) 𝔪, Ψ.injective (funext fun 𝔮 ↦ ?_)⟩
    rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
      show Ψ (Ψ.symm (Pi.single (M := fun 𝔯 : MaximalSpectrum R ↦ R ⧸ 𝔯.asIdeal ^ n) 𝔪 1)) 𝔮 =
        (Pi.single (M := fun 𝔯 : MaximalSpectrum R ↦ R ⧸ 𝔯.asIdeal ^ n) 𝔪 1) 𝔮 from
        congrFun (Ψ.apply_symm_apply _) 𝔮, hΨe 𝔮]
    by_cases h𝔮 : 𝔮 = 𝔪
    · subst h𝔮; rw [Pi.single_eq_same, Pi.single_eq_of_ne h𝔪, mul_zero]
    · rw [Pi.single_eq_of_ne h𝔮, zero_mul]
  · rw [hsu, mul_neg, he_mul_pow v hv, neg_zero]

private theorem mk_eq_zero_of_not_annihilator_le {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] {𝔐 : Ideal B} [𝔐.IsPrime] {x : M} (hI : ¬ (B ∙ x).annihilator ≤ 𝔐)
    (s : 𝔐.primeCompl) :
    LocalizedModule.mk x s = 0 := by
  obtain ⟨r, hr, hr𝔐⟩ := not_le_iff_exists_mem_notMem.mp hI
  rw [← LocalizedModule.zero_mk (1 : 𝔐.primeCompl), LocalizedModule.mk_eq]
  exact ⟨⟨r, hr𝔐⟩, by
    simpa [Submonoid.smul_def] using (Submodule.mem_annihilator_span_singleton x r).mp hr⟩

private theorem mk_eq_of_smul_eq_smul {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (𝔐 : Ideal B) [𝔐.IsPrime] (b : B) (hb : b ∈ 𝔐.primeCompl)
    {y₁ y₂ : LocalizedModule.AtPrime 𝔐 M} (h : b • y₁ = b • y₂) : y₁ = y₂ := by
  have hbij := (Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap 𝔐.primeCompl M) ⟨b, hb⟩)
  exact hbij.1 (by simpa [Module.algebraMap_end_apply] using h)

private theorem comap_map_quotientMk_eq {B : Type*} [CommRing B] {I 𝔐 : Ideal B} (hI : I ≤ 𝔐) :
    (𝔐.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = 𝔐 := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left]
  exact hI

private lemma algebraMap_mem_primeCompl_of_under_eq {A B : Type*} [CommSemiring A]
    [CommSemiring B] [Algebra A B] {𝔭 : Ideal A} [𝔭.IsPrime] {𝔐 : Ideal B} [𝔐.IsPrime]
    (h : 𝔐.under A = 𝔭) (s : 𝔭.primeCompl) :
    algebraMap A B s ∈ 𝔐.primeCompl := fun hm ↦
  s.property (Eq.mp (congrArg (fun I : Ideal A ↦ (s : A) ∈ I) h) ((Ideal.mem_under A 𝔐).mpr hm))

section SingleRing

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- If the cyclic submodule `B ∙ x` is Artinian, then for every maximal ideal `𝔐` of `B` there
is a uniform exponent `n` such that `b ^ n` annihilates every fraction `x / s` in
`LocalizedModule.AtPrime 𝔐 M`, for all `b ∈ 𝔐`. -/
theorem exists_pow_smul_eq_zero_of_isArtinian_span (𝔐 : Ideal B) [𝔐.IsMaximal]
    {x : M} (hx : IsArtinian B (B ∙ x)) :
    ∃ n : ℕ, ∀ b ∈ 𝔐, ∀ s : 𝔐.primeCompl, b ^ n • LocalizedModule.mk x s = 0 := by
  by_cases hI : (B ∙ x).annihilator ≤ 𝔐
  · let I := (B ∙ x).annihilator
    have : IsArtinianRing (B ⧸ I) := isArtinianRing_quotient_annihilator_span hx
    let 𝔪₀ : MaximalSpectrum (B ⧸ I) :=
      ⟨𝔐.map (Ideal.Quotient.mk I),
        Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rwa [Ideal.mk_ker])⟩
    have h1 : (1 : B ⧸ I) ∉ 𝔪₀.asIdeal := fun h ↦
      𝔪₀.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    obtain ⟨e, _, n, he, _, _, _, hpow⟩ := exists_crt_idempotent_and_unit 𝔪₀ 1 h1
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective e
    have ht : t ∉ 𝔐 := fun h ↦ he (Ideal.mem_map_of_mem _ h)
    refine ⟨n, fun b hb s ↦ ?_⟩
    rw [smul'_mk, ← zero_mk (1 : 𝔐.primeCompl), mk_eq]
    refine ⟨⟨t, ht⟩, ?_⟩
    have hmem : t * b ^ n ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [map_mul, map_pow]
      exact hpow (Ideal.Quotient.mk I b) (Ideal.mem_map_of_mem _ hb)
    simpa [Submonoid.smul_def, mul_smul] using
      (Submodule.mem_annihilator_span_singleton x _).mp hmem
  · exact ⟨0, fun _ _ s ↦ by rw [mk_eq_zero_of_not_annihilator_le hI s, smul_zero]⟩

/-- If every cyclic submodule of `M` is Artinian, then every element of a maximal ideal `𝔐` acts
locally nilpotently on `LocalizedModule.AtPrime 𝔐 M`. -/
theorem exists_pow_smul_eq_zero_atMaximal (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔐 : Ideal B) [𝔐.IsMaximal] (y : LocalizedModule.AtPrime 𝔐 M) {b : B} (hb : b ∈ 𝔐) :
    ∃ n : ℕ, b ^ n • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_isArtinian_span 𝔐 (hM x)
    exact ⟨n, hn b hb s⟩

/-- If `B ∙ x` is Artinian, then the image of `x` in `LocalizedModule.AtPrime 𝔐 M` is nonzero
for only finitely many maximal ideals `𝔐` of `B`. -/
theorem finite_support_mk_atMaximal {x : M} (hx : IsArtinian B (B ∙ x)) :
    {𝔐 : MaximalSpectrum B |
      LocalizedModule.mk x (1 : 𝔐.asIdeal.primeCompl) ≠ 0}.Finite := by
  let I := (B ∙ x).annihilator
  have : IsArtinianRing (B ⧸ I) := isArtinianRing_quotient_annihilator_span hx
  have hzero : (PrimeSpectrum.zeroLocus (I : Set B)).Finite := by
    rw [show (I : Set B) = (RingHom.ker (Ideal.Quotient.mk I) : Set B) by rw [Ideal.mk_ker],
      ← range_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
    exact Set.finite_range _
  refine Set.Finite.of_finite_image (f := fun 𝔐 : MaximalSpectrum B ↦
      (⟨𝔐.asIdeal, 𝔐.isMaximal.isPrime⟩ : PrimeSpectrum B)) ?_ ?_
  · refine hzero.subset ?_
    rintro _ ⟨𝔐, h𝔐, rfl⟩
    rw [PrimeSpectrum.mem_zeroLocus]
    by_contra hnot
    exact h𝔐 (mk_eq_zero_of_not_annihilator_le hnot 1)
  · intro 𝔐₁ _ 𝔐₂ _ h
    exact MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h)

private theorem mk_smul_eq_zero_of_mul_mem {x : M} {b : B} {𝔐 : MaximalSpectrum B}
    (h : ∃ t ∉ 𝔐.asIdeal, t * b ∈ (B ∙ x).annihilator) :
    LocalizedModule.mk (b • x) (1 : 𝔐.asIdeal.primeCompl) = 0 := by
  obtain ⟨t, ht, hmem⟩ := h
  rw [← zero_mk (1 : 𝔐.asIdeal.primeCompl), mk_eq]
  exact ⟨⟨t, ht⟩, by
    simpa [Submonoid.smul_def, mul_smul] using
      (Submodule.mem_annihilator_span_singleton x _).mp hmem⟩

private theorem exists_lift_single_atMaximal (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔐₀ : MaximalSpectrum B) (x : M) (s : 𝔐₀.asIdeal.primeCompl) :
    ∃ z : M, LocalizedModule.mk z (1 : 𝔐₀.asIdeal.primeCompl) = LocalizedModule.mk x s ∧
      ∀ 𝔐 : MaximalSpectrum B, 𝔐 ≠ 𝔐₀ →
        LocalizedModule.mk z (1 : 𝔐.asIdeal.primeCompl) = 0 := by
  by_cases hI : (B ∙ x).annihilator ≤ 𝔐₀.asIdeal
  · let I := (B ∙ x).annihilator
    have : IsArtinianRing (B ⧸ I) := isArtinianRing_quotient_annihilator_span (hM x)
    let 𝔪₀ : MaximalSpectrum (B ⧸ I) :=
      ⟨𝔐₀.asIdeal.map (Ideal.Quotient.mk I),
        Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rwa [Ideal.mk_ker])⟩
    have hs₀ : Ideal.Quotient.mk I (s : B) ∉ 𝔪₀.asIdeal := fun hmem ↦
      s.property ((comap_map_quotientMk_eq hI).le hmem)
    obtain ⟨e, u, _, he, hee, heother, hesu, _⟩ :=
      exists_crt_idempotent_and_unit 𝔪₀ (Ideal.Quotient.mk I s) hs₀
    obtain ⟨t₀, ht₀⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e * u)
    refine ⟨b • x, ?_, fun 𝔐 h𝔐 ↦ mk_smul_eq_zero_of_mul_mem ?_⟩
    · rw [mk_eq]
      refine ⟨⟨t₀, fun h ↦ he (ht₀ ▸ Ideal.mem_map_of_mem _ h)⟩, ?_⟩
      have hmem : t₀ * ((s : B) * b - 1) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
        rw [map_mul, map_sub, map_mul, map_one, ht₀, hb]
        calc e * (Ideal.Quotient.mk I s * (e * u) - 1)
            = (e * e) * (Ideal.Quotient.mk I s * u) - e := by ring
          _ = e * (Ideal.Quotient.mk I s * u - 1) := by rw [hee]; ring
          _ = 0 := hesu
      have hkill : t₀ • ((s : B) • (b • x) - x) = 0 := by
        simpa [mul_smul, sub_smul] using (Submodule.mem_annihilator_span_singleton x _).mp hmem
      rw [smul_sub] at hkill
      simpa [Submonoid.smul_def] using sub_eq_zero.mp hkill
    · by_cases hI𝔐 : I ≤ 𝔐.asIdeal
      · let 𝔪 : MaximalSpectrum (B ⧸ I) :=
          ⟨𝔐.asIdeal.map (Ideal.Quotient.mk I),
            Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
              (by rwa [Ideal.mk_ker])⟩
        have hne : 𝔪 ≠ 𝔪₀ := fun heq ↦ h𝔐 <| MaximalSpectrum.ext <| by
          rw [← comap_map_quotientMk_eq hI𝔐, ← comap_map_quotientMk_eq hI]
          exact congrArg (fun q : MaximalSpectrum (B ⧸ I) ↦
            q.asIdeal.comap (Ideal.Quotient.mk I)) heq
        obtain ⟨t', ht', ht'e⟩ := heother 𝔪 hne
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
        refine ⟨t, fun h ↦ ht' (Ideal.mem_map_of_mem _ h), Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
        rw [map_mul, hb, ← mul_assoc, ht'e, zero_mul]
      · obtain ⟨r, hr, hr𝔐⟩ := not_le_iff_exists_mem_notMem.mp hI𝔐
        exact ⟨r, hr𝔐, mul_comm r b ▸ I.mul_mem_left b hr⟩
  · refine ⟨0, ?_, fun _ _ ↦ by simp⟩
    rw [zero_mk, mk_eq_zero_of_not_annihilator_le hI s]

private noncomputable def toDirectSumAtMaximalAux (hM : ∀ x : M, IsArtinian B (B ∙ x))
    {ι : Type*} (f : ι → MaximalSpectrum B) (hf : Function.Injective f) :
    M →ₗ[B] ⨁ i : ι, LocalizedModule.AtPrime (f i).asIdeal M := by
  classical
  let mkVec : M → ⨁ i : ι, LocalizedModule.AtPrime (f i).asIdeal M := fun x ↦
    DFinsupp.mk ((finite_support_mk_atMaximal (hM x)).preimage hf.injOn).toFinset
      fun i ↦ LocalizedModule.mk x (1 : (f i.val).asIdeal.primeCompl)
  have hmkVec (x : M) (i : ι) :
      mkVec x i = LocalizedModule.mk x (1 : (f i).asIdeal.primeCompl) := by
    simp only [mkVec, DFinsupp.mk_apply]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h ((Set.Finite.mem_toFinset _).mpr (Ne.symm hne))
  exact
    { toFun := mkVec
      map_add' := fun x y ↦ DFinsupp.ext fun i ↦ by
        rw [DirectSum.add_apply, hmkVec, hmkVec, hmkVec]
        exact map_add (LocalizedModule.mkLinearMap (f i).asIdeal.primeCompl M) x y
      map_smul' := fun b x ↦ DFinsupp.ext fun i ↦ by
        rw [RingHom.id_apply, DirectSum.smul_apply, hmkVec, hmkVec]
        exact map_smul (LocalizedModule.mkLinearMap (f i).asIdeal.primeCompl M) b x }

private theorem toDirectSumAtMaximalAux_apply (hM : ∀ x : M, IsArtinian B (B ∙ x))
    {ι : Type*} (f : ι → MaximalSpectrum B) (hf : Function.Injective f) (x : M) (i : ι) :
    toDirectSumAtMaximalAux hM f hf x i =
      LocalizedModule.mk x (1 : (f i).asIdeal.primeCompl) := by
  classical
  unfold toDirectSumAtMaximalAux
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h ((Set.Finite.mem_toFinset _).mpr (Ne.symm hne))

/-- **Stacks Project, Lemma 10.53.6 (Tag 00JB) for modules with Artinian cyclic submodules.**
The canonical map sends `M` isomorphically onto the direct sum of its localizations at the maximal
ideals of `B` in its support. -/
noncomputable def directSumAtMaximalEquiv (hM : ∀ x : M, IsArtinian B (B ∙ x)) :
    M ≃ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M := by
  classical
  let ι := {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let f : M →ₗ[B] ⨁ 𝔐 : ι, LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
    toDirectSumAtMaximalAux hM (fun 𝔐 : ι ↦ 𝔐.val) Subtype.val_injective
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hzero : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    refine sub_eq_zero.mp (Module.eq_zero_of_localization_maximal
      (Mₚ := fun P _ ↦ LocalizedModule P.primeCompl M)
      (f := fun P _ ↦ LocalizedModule.mkLinearMap (R := B) P.primeCompl M) (x - y) fun P hP ↦ ?_)
    by_cases hnt : Nontrivial (LocalizedModule.AtPrime P M)
    · have h0 := congrFun (congrArg DFunLike.coe hzero) ⟨⟨P, hP⟩, hnt⟩
      rw [show f (x - y) ⟨⟨P, hP⟩, hnt⟩ = LocalizedModule.mk (x - y) (1 : P.primeCompl) from
        toDirectSumAtMaximalAux_apply hM (fun 𝔐 : ι ↦ 𝔐.val) Subtype.val_injective (x - y)
          ⟨⟨P, hP⟩, hnt⟩, DirectSum.zero_apply] at h0
      exact h0
    · have := not_nontrivial_iff_subsingleton.mp hnt
      exact Subsingleton.elim _ _
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | of 𝔐₀ w =>
      induction w using LocalizedModule.induction_on with
      | h x s =>
        obtain ⟨z, hz₀, hz_other⟩ := exists_lift_single_atMaximal hM 𝔐₀.val x s
        refine ⟨z, DFinsupp.ext fun 𝔐 ↦ ?_⟩
        rw [show f z 𝔐 = LocalizedModule.mk z (1 : 𝔐.val.asIdeal.primeCompl) from
          toDirectSumAtMaximalAux_apply hM Subtype.val Subtype.val_injective z 𝔐]
        by_cases h𝔐 : 𝔐 = 𝔐₀
        · subst h𝔐
          rw [DirectSum.of_eq_same]
          exact hz₀
        · rw [DirectSum.of_eq_of_ne 𝔐₀ 𝔐 _ h𝔐]
          exact hz_other 𝔐.val (fun h ↦ h𝔐 (Subtype.ext h))
    | add _ _ ih₁ ih₂ =>
      obtain ⟨x₁, rfl⟩ := ih₁
      obtain ⟨x₂, rfl⟩ := ih₂
      exact ⟨x₁ + x₂, map_add f x₁ x₂⟩

@[simp]
theorem directSumAtMaximalEquiv_apply (hM : ∀ x : M, IsArtinian B (B ∙ x)) (x : M)
    (𝔐 : {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    directSumAtMaximalEquiv hM x 𝔐 = LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) :=
  toDirectSumAtMaximalAux_apply hM Subtype.val Subtype.val_injective x 𝔐

end SingleRing

section OverAlgebraProj

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- Projection of `M` onto the direct sum of its localizations at the maximal ideals of `B`
lying over a given prime ideal `𝔭` of `A`. -/
noncomputable def toDirectSumAtMaximalOver (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) :
    M →ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  toDirectSumAtMaximalAux hM Subtype.val Subtype.val_injective

@[simp]
theorem toDirectSumAtMaximalOver_apply (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) (x : M)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    toDirectSumAtMaximalOver hM 𝔭 x 𝔐 =
      LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) :=
  toDirectSumAtMaximalAux_apply hM Subtype.val Subtype.val_injective x 𝔐

end OverAlgebraProj

section OverAlgebra

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

private theorem isUnit_smul_directSumAtMaximalOver (𝔭 : Ideal A) [𝔭.IsPrime]
    (s : 𝔭.primeCompl) :
    IsUnit (algebraMap A
      (Module.End A (⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M)) s) := by
  classical
  let ι' := {𝔐 : MaximalSpectrum B //
    𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let F' : ι' → Type _ := fun 𝔐 ↦ LocalizedModule.AtPrime 𝔐.val.asIdeal M
  have hcomp (𝔐 : ι') : Function.Bijective fun w : F' 𝔐 ↦ (s : A) • w := by
    have hs := algebraMap_mem_primeCompl_of_under_eq 𝔐.property.1 s
    have hbij := (Module.End.isUnit_iff _).mp
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap 𝔐.val.asIdeal.primeCompl M)
        ⟨algebraMap A B s, hs⟩)
    convert hbij using 1
    ext w
    rw [Module.algebraMap_end_apply]
    exact (IsScalarTower.algebraMap_smul B (s : A) w).symm
  rw [Module.End.isUnit_iff]
  constructor
  · intro y₁ y₂ h
    refine DFinsupp.ext fun 𝔐 ↦ (hcomp 𝔐).1 ?_
    have h' : ((s : A) • y₁) 𝔐 = ((s : A) • y₂) 𝔐 := congrFun (congrArg DFunLike.coe h) 𝔐
    exact (DirectSum.smul_apply _ _ _).symm.trans (h'.trans (DirectSum.smul_apply _ _ _))
  · intro y
    let g : ∀ 𝔐 : ι', F' 𝔐 := fun 𝔐 ↦ (Equiv.ofBijective _ (hcomp 𝔐)).symm (y 𝔐)
    refine ⟨DFinsupp.mk y.support fun 𝔐 ↦ g 𝔐.val, DFinsupp.ext fun 𝔐 ↦ ?_⟩
    rw [Module.algebraMap_end_apply, DirectSum.smul_apply]
    by_cases hmem : 𝔐 ∈ y.support
    · rw [DFinsupp.mk_of_mem hmem]
      exact (Equiv.ofBijective _ (hcomp 𝔐)).apply_symm_apply (y 𝔐)
    · rw [DFinsupp.mk_of_notMem hmem, smul_zero, DFinsupp.notMem_support_iff.mp hmem]

omit [Module A M] [IsScalarTower A B M] in
private theorem surj_toDirectSumAtMaximalOver (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A)
    (y : ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M) :
    ∃ x : M, toDirectSumAtMaximalOver hM 𝔭 x = y := by
  classical
  let ι := {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let ι' := {𝔐 : MaximalSpectrum B //
    𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let F : ι → Type _ := fun 𝔐 ↦ LocalizedModule.AtPrime 𝔐.val.asIdeal M
  let F' : ι' → Type _ := fun 𝔐 ↦ LocalizedModule.AtPrime 𝔐.val.asIdeal M
  let lift : (⨁ 𝔐 : ι', F' 𝔐) →ₗ[B] ⨁ 𝔐 : ι, F 𝔐 :=
    DirectSum.toModule B ι' (⨁ 𝔐 : ι, F 𝔐) fun 𝔐 ↦ DirectSum.lof B ι F ⟨𝔐.val, 𝔐.property.2⟩
  have hlift (z : ⨁ 𝔐 : ι', F' 𝔐) (𝔐 : ι') : lift z ⟨𝔐.val, 𝔐.property.2⟩ = z 𝔐 := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of 𝔮 w =>
      rw [← DirectSum.lof_eq_of B, DirectSum.toModule_lof, DirectSum.lof_eq_of]
      by_cases heq : 𝔮 = 𝔐
      · subst heq; simp
      · have hne : (⟨𝔐.val, 𝔐.property.2⟩ : ι) ≠ ⟨𝔮.val, 𝔮.property.2⟩ :=
          fun h ↦ heq (Subtype.ext (congrArg (fun q : ι ↦ q.val) h.symm))
        rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm heq)]
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  refine ⟨(directSumAtMaximalEquiv hM).symm (lift y), DFinsupp.ext fun 𝔐 ↦ ?_⟩
  rw [toDirectSumAtMaximalOver_apply,
    ← directSumAtMaximalEquiv_apply hM _ ⟨𝔐.val, 𝔐.property.2⟩,
    LinearEquiv.apply_symm_apply, hlift]

private theorem exists_smul_eq_of_toDirectSumAtMaximalOver_eq
    (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) → (𝔐.asIdeal.under A).IsMaximal)
    (𝔭 : Ideal A) [𝔭.IsPrime] {x₁ x₂ : M}
    (hx : toDirectSumAtMaximalOver hM 𝔭 x₁ = toDirectSumAtMaximalOver hM 𝔭 x₂) :
    ∃ c : 𝔭.primeCompl, c • x₁ = c • x₂ := by
  classical
  let ι := {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let d := directSumAtMaximalEquiv hM (x₁ - x₂)
  have hkill (𝔐 : ι) (h𝔐 : 𝔐 ∈ d.support) : ∃ (a : 𝔭.primeCompl) (n : ℕ),
      (a : A) ^ n • d 𝔐 = 0 := by
    have hne : 𝔐.val.asIdeal.under A ≠ 𝔭 := by
      intro heq
      have h0 : toDirectSumAtMaximalOver hM 𝔭 (x₁ - x₂) ⟨𝔐.val, heq, 𝔐.property⟩ = 0 := by
        rw [map_sub, sub_eq_zero.mpr hx]; rfl
      rw [toDirectSumAtMaximalOver_apply, ← directSumAtMaximalEquiv_apply hM] at h0
      exact DFinsupp.mem_support_iff.mp h𝔐 h0
    have hnotle : ¬ 𝔐.val.asIdeal.under A ≤ 𝔭 := fun hle ↦
      hne ((hmax 𝔐.val 𝔐.property).eq_of_le ‹𝔭.IsPrime›.ne_top hle)
    obtain ⟨a, ha, ha𝔭⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_atMaximal hM 𝔐.val.asIdeal (d 𝔐)
      ((Ideal.mem_under A 𝔐.val.asIdeal).mp ha)
    exact ⟨⟨a, ha𝔭⟩, n, by rwa [← IsScalarTower.algebraMap_smul B (a ^ n), map_pow]⟩
  choose a n han using hkill
  let c : 𝔭.primeCompl := ∏ 𝔐 ∈ d.support.attach, a 𝔐.val 𝔐.property ^ n 𝔐.val 𝔐.property
  refine ⟨c, sub_eq_zero.mp ?_⟩
  rw [← smul_sub, Submonoid.smul_def, ← IsScalarTower.algebraMap_smul B (c : A)]
  apply (directSumAtMaximalEquiv hM).injective
  rw [map_zero, map_smul]
  refine DFinsupp.ext fun 𝔐 ↦ ?_
  rw [DirectSum.smul_apply, IsScalarTower.algebraMap_smul, DFinsupp.zero_apply]
  by_cases hmem : 𝔐 ∈ d.support
  · rw [show (c : A) = ∏ q ∈ d.support.attach, (a q.val q.property : A) ^ n q.val q.property from
      (map_prod (𝔭.primeCompl.subtype) _ _).trans (by simp only [Submonoid.coe_subtype, map_pow]),
      ← Finset.prod_erase_mul _ _ (Finset.mem_attach d.support ⟨𝔐, hmem⟩), mul_smul,
      han 𝔐 hmem, smul_zero]
  · rw [show d 𝔐 = 0 from DFinsupp.notMem_support_iff.mp hmem, smul_zero]

/-- If every cyclic `B`-submodule of `M` is Artinian and every maximal ideal in the support of `M`
contracts to a maximal ideal of `A`, then projecting `M` to the direct sum of its localizations at
the maximal ideals lying over a prime `𝔭` of `A` is a localization map at `𝔭`. -/
theorem isLocalizedModule_toDirectSumAtMaximalOver (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) → (𝔐.asIdeal.under A).IsMaximal)
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    IsLocalizedModule.AtPrime 𝔭 ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A) where
  map_units s := isUnit_smul_directSumAtMaximalOver 𝔭 s
  surj y :=
    let ⟨x, hx⟩ := surj_toDirectSumAtMaximalOver hM 𝔭 y
    ⟨⟨x, 1⟩, by simpa using hx.symm⟩
  exists_of_eq hx := exists_smul_eq_of_toDirectSumAtMaximalOver_eq hM hmax 𝔭 hx

/-- Localization of `M` at a prime ideal `𝔭` of `A` decomposes as the direct sum of its
localizations at the maximal ideals of `B` lying over `𝔭`. -/
noncomputable def atPrimeEquivDirectSumOver (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) → (𝔐.asIdeal.under A).IsMaximal)
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    LocalizedModule.AtPrime 𝔭 M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  have := isLocalizedModule_toDirectSumAtMaximalOver hM hmax 𝔭
  IsLocalizedModule.iso 𝔭.primeCompl ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A)

@[simp]
theorem atPrimeEquivDirectSumOver_mk (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) → (𝔐.asIdeal.under A).IsMaximal)
    (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) (s : 𝔭.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    atPrimeEquivDirectSumOver hM hmax 𝔭 (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x
        ⟨algebraMap A B s, fun hm ↦ s.property
          (Eq.mp (congrArg (fun I : Ideal A ↦ (s : A) ∈ I) 𝔐.property.1)
            ((Ideal.mem_under A 𝔐.val.asIdeal).mpr hm))⟩ := by
  have hmem := algebraMap_mem_primeCompl_of_under_eq 𝔐.property.1 s
  have : LocalizedModule.mk x
      ⟨algebraMap A B s, fun hm ↦ s.property
        (Eq.mp (congrArg (fun I : Ideal A ↦ (s : A) ∈ I) 𝔐.property.1)
          ((Ideal.mem_under A 𝔐.val.asIdeal).mpr hm))⟩ =
      LocalizedModule.mk x ⟨algebraMap A B s, hmem⟩ := rfl
  rw [this]
  refine mk_eq_of_smul_eq_smul 𝔐.val.asIdeal (algebraMap A B s) hmem ?_
  rw [IsScalarTower.algebraMap_smul, ← DirectSum.smul_apply, ← map_smul, smul'_mk,
    ← Submonoid.smul_def, mk_cancel s x]
  have h1 : atPrimeEquivDirectSumOver hM hmax 𝔭 (LocalizedModule.mk x 1) =
      toDirectSumAtMaximalOver hM 𝔭 x := by
    have := isLocalizedModule_toDirectSumAtMaximalOver hM hmax 𝔭
    exact IsLocalizedModule.iso_mk_one 𝔭.primeCompl
      ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A) x
  rw [h1, toDirectSumAtMaximalOver_apply, smul'_mk]
  exact (mk_cancel (⟨algebraMap A B s, hmem⟩ : 𝔐.val.asIdeal.primeCompl) x).symm

/-- Under the hypotheses of `LocalizedModule.atPrimeEquivDirectSumOver`, the localization at `𝔭`
vanishes if and only if the localization vanishes at every maximal ideal of `B` lying over `𝔭`. -/
theorem subsingleton_atPrime_iff_forall_over (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) → (𝔐.asIdeal.under A).IsMaximal)
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    Subsingleton (LocalizedModule.AtPrime 𝔭 M) ↔
      ∀ (𝔐 : Ideal B) [𝔐.IsMaximal], 𝔐.under A = 𝔭 →
        Subsingleton (LocalizedModule.AtPrime 𝔐 M) := by
  classical
  rw [(atPrimeEquivDirectSumOver hM hmax 𝔭).toEquiv.subsingleton_congr]
  constructor
  · intro h 𝔐 h𝔐 hover
    refine (subsingleton_or_nontrivial (LocalizedModule.AtPrime 𝔐 M)).resolve_right fun hnt ↦ ?_
    let ι' := {𝔐 : MaximalSpectrum B //
      𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
    let F' : ι' → Type _ := fun 𝔐 ↦ LocalizedModule.AtPrime 𝔐.val.asIdeal M
    have ⟨w₁, w₂, hw⟩ := hnt
    have heq := congrFun (congrArg DFunLike.coe
      (Subsingleton.elim (DirectSum.of F' ⟨⟨𝔐, h𝔐⟩, hover, hnt⟩ w₁)
        (DirectSum.of F' ⟨⟨𝔐, h𝔐⟩, hover, hnt⟩ w₂))) ⟨⟨𝔐, h𝔐⟩, hover, hnt⟩
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same] at heq
    exact hw heq
  · intro h
    refine ⟨fun y₁ y₂ ↦ DFinsupp.ext fun 𝔐 ↦ ?_⟩
    have := h 𝔐.val.asIdeal 𝔐.property.1
    exact Subsingleton.elim _ _

/-- Under the hypotheses of `LocalizedModule.atPrimeEquivDirectSumOver`, the localization at `𝔭`
is nontrivial if and only if the localization is nontrivial at some maximal ideal of `B` lying over
`𝔭`. -/
theorem nontrivial_atPrime_iff_exists_over (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) → (𝔐.asIdeal.under A).IsMaximal)
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    Nontrivial (LocalizedModule.AtPrime 𝔭 M) ↔
      ∃ (𝔐 : Ideal B) (_ : 𝔐.IsMaximal), 𝔐.under A = 𝔭 ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) := by
  simpa only [not_subsingleton_iff_nontrivial, not_forall, exists_prop] using
    (subsingleton_atPrime_iff_forall_over hM hmax 𝔭).not

end OverAlgebra

end LocalizedModule
