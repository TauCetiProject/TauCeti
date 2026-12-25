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
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Support.Basic

/-!
# Direct-sum decomposition of modules into localizations at maximal ideals

Let `B` be a commutative ring and `M` a `B`-module every cyclic submodule `B ∙ x` of which is
Artinian (for instance, a module over an Artinian ring, or a union of finite submodules). For each
`x ∈ M`, the quotient `B ⧸ (B ∙ x).annihilator` is a commutative Artinian ring, so its localization
at maximal ideals yields a canonical `B`-linear isomorphism
`M ≃ₗ[B] ⨁ 𝔐, LocalizedModule.AtPrime 𝔐.val.asIdeal M`, indexed by the maximal ideals `𝔐` of `B`
with nontrivial localization (`LocalizedModule.equivDirectSumAtMaximal`). Moreover, for every prime
ideal `𝔭` of `B` and every `y` in `LocalizedModule.AtPrime 𝔭 M`, there is a uniform exponent `n`
such that `b ^ n • y = 0` for all `b ∈ 𝔭` (`LocalizedModule.exists_pow_smul_eq_zero_atPrime`).

When `B` is an algebra over a commutative semiring `A` and `S` is a submonoid of `A`, localizing
`M` at `S` isolates the summands whose contracted maximal ideal is disjoint from `S`: the canonical
projection `M →ₗ[A] ⨁ 𝔐, LocalizedModule.AtPrime 𝔐.val.asIdeal M` is a localization map at `S`
(`LocalizedModule.isLocalizedModule_toDirectSumAtMaximalDisjoint`), yielding an `A`-linear
isomorphism `LocalizedModule.equivDirectSumAtMaximalDisjoint`. Specializing to `S = 𝔭.primeCompl`
for a prime ideal `𝔭` of `A` gives the decomposition indexed by maximal ideals `𝔐` with
`𝔐.asIdeal.under A ≤ 𝔭` (`LocalizedModule.atPrimeEquivDirectSumUnderLE`), and when every supported
maximal ideal with contraction contained in `𝔭` actually contracts to `𝔭`, reindexing yields
`LocalizedModule.atPrimeEquivDirectSumOver`. Consequently, `LocalizedModule.AtPrime 𝔭 M` vanishes
if and only if every `LocalizedModule.AtPrime 𝔐 M` with `𝔐.under A = 𝔭` vanishes
(`LocalizedModule.subsingleton_atPrime_iff_forall_over`).

## Main definitions and results

* `LocalizedModule.exists_pow_smul_eq_zero_of_isArtinian_span`,
  `LocalizedModule.exists_pow_smul_eq_zero_atPrime`: uniform local nilpotence of a prime ideal on
  `LocalizedModule.AtPrime 𝔭 M`.
* `LocalizedModule.finite_setOf_mk_one_ne_zero_of_isArtinian_span`: for `x` with `B ∙ x` Artinian,
  `x / 1` is nonzero in `LocalizedModule.AtPrime 𝔐 M` for only finitely many maximal ideals `𝔐`.
* `LocalizedModule.equivDirectSumAtMaximal`: the canonical decomposition of `M` as the direct sum
  of its localizations at maximal ideals with nontrivial localization.
* `LocalizedModule.toDirectSumAtMaximalDisjoint`,
  `LocalizedModule.isLocalizedModule_toDirectSumAtMaximalDisjoint`,
  `LocalizedModule.equivDirectSumAtMaximalDisjoint`,
  `LocalizedModule.subsingleton_iff_forall_disjoint`,
  `LocalizedModule.nontrivial_iff_exists_disjoint`: localization at any submonoid `S` of `A`.
* `LocalizedModule.toDirectSumAtMaximalUnderLE`,
  `LocalizedModule.isLocalizedModule_toDirectSumAtMaximalUnderLE`,
  `LocalizedModule.atPrimeEquivDirectSumUnderLE`,
  `LocalizedModule.subsingleton_atPrime_iff_forall_under_le`,
  `LocalizedModule.nontrivial_atPrime_iff_exists_under_le`: localization at a prime `𝔭` of `A`
  indexed by `𝔐.asIdeal.under A ≤ 𝔭`.
* `LocalizedModule.toDirectSumAtMaximalOver`,
  `LocalizedModule.isLocalizedModule_toDirectSumAtMaximalOver`,
  `LocalizedModule.atPrimeEquivDirectSumOver`,
  `LocalizedModule.subsingleton_atPrime_iff_forall_over`,
  `LocalizedModule.nontrivial_atPrime_iff_exists_over`: localization at a prime `𝔭` of `A`
  indexed by `𝔐.asIdeal.under A = 𝔭`.

## References

* [The Stacks Project, Lemma 10.53.5 (Tag 00JA)](https://stacks.math.columbia.edu/tag/00JA).
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, §2.8, proof of Theorem 1.1.
-/

public section

open DirectSum Submodule
open scoped Finset

namespace LocalizedModule

section SingleRing

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

private theorem exists_notMem_mul_mem_of_localization_eq_zero {I 𝔭 : Ideal B}
    [(𝔭.map (Ideal.Quotient.mk I)).IsPrime] {a : B}
    (ha : algebraMap (B ⧸ I)
      (Localization.AtPrime (𝔭.map (Ideal.Quotient.mk I))) (Ideal.Quotient.mk I a) = 0) :
    ∃ t ∉ 𝔭, t * a ∈ I := by
  let 𝔮 : Ideal (B ⧸ I) := 𝔭.map (Ideal.Quotient.mk I)
  obtain ⟨t', ht'⟩ := (IsLocalization.map_eq_zero_iff 𝔮.primeCompl (Localization.AtPrime 𝔮) _).mp ha
  obtain ⟨t, ht_eq⟩ := Ideal.Quotient.mk_surjective (t' : B ⧸ I)
  exact ⟨t, fun h ↦ t'.property (ht_eq ▸ Ideal.mem_map_of_mem _ h),
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, ht_eq]; exact ht')⟩

/-- If the cyclic submodule `B ∙ x` is Artinian, then for every prime ideal `𝔭` of `B` there
is a uniform exponent `n` such that `b ^ n` annihilates every fraction `x / s` in
`LocalizedModule.AtPrime 𝔭 M`, for all `b ∈ 𝔭`. -/
theorem exists_pow_smul_eq_zero_of_isArtinian_span (𝔭 : Ideal B) [𝔭.IsPrime]
    {x : M} (hx : IsArtinian B (B ∙ x)) :
    ∃ n : ℕ, ∀ b ∈ 𝔭, ∀ s : 𝔭.primeCompl, b ^ n • LocalizedModule.mk x s = 0 := by
  by_cases hI : (B ∙ x).annihilator ≤ 𝔭
  · let I := (B ∙ x).annihilator
    have : IsArtinianRing (B ⧸ I) := TauCeti.isArtinianRing_quotient_annihilator_span hx
    let 𝔮 : Ideal (B ⧸ I) := 𝔭.map (Ideal.Quotient.mk I)
    have : 𝔮.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    obtain ⟨n, hn⟩ :=
      (isArtinianRing_iff_isNilpotent_maximalIdeal (Localization.AtPrime 𝔮)).mp inferInstance
    refine ⟨n, fun b hb s ↦ ?_⟩
    have hb_max : algebraMap (B ⧸ I) (Localization.AtPrime 𝔮) (Ideal.Quotient.mk I b) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔮) 𝔮 _).mpr
        (Ideal.mem_map_of_mem _ hb)
    have hzero : algebraMap (B ⧸ I) (Localization.AtPrime 𝔮)
        (Ideal.Quotient.mk I (b ^ n)) = 0 := by
      rw [map_pow, map_pow]
      have hmem := Ideal.pow_mem_pow hb_max n
      rw [hn, Ideal.zero_eq_bot] at hmem
      exact Ideal.mem_bot.mp hmem
    obtain ⟨t, ht, hmem⟩ := exists_notMem_mul_mem_of_localization_eq_zero hzero
    rw [smul'_mk, ← zero_mk (1 : 𝔭.primeCompl), mk_eq]
    exact ⟨⟨t, ht⟩, by
      simpa [Submonoid.smul_def, mul_smul] using
        (Submodule.mem_annihilator_span_singleton x _).mp hmem⟩
  · exact ⟨0, fun _ _ s ↦ by
      rw [(LocalizedModule.mk_eq_zero_iff_not_annihilator_le s).mpr hI, smul_zero]⟩

/-- If every cyclic submodule of `M` is Artinian, then for every prime ideal `𝔭` of `B` and every
`y` in `LocalizedModule.AtPrime 𝔭 M`, there is a uniform exponent `n` such that `b ^ n • y = 0`
for all `b ∈ 𝔭`. -/
theorem exists_pow_smul_eq_zero_atPrime (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal B) [𝔭.IsPrime] (y : LocalizedModule.AtPrime 𝔭 M) :
    ∃ n : ℕ, ∀ b ∈ 𝔭, b ^ n • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_isArtinian_span 𝔭 (hM x)
    exact ⟨n, fun b hb ↦ hn b hb s⟩

/-- If `B ∙ x` is Artinian, then the image of `x` in `LocalizedModule.AtPrime 𝔐 M` is nonzero
for only finitely many maximal ideals `𝔐` of `B`. -/
theorem finite_setOf_mk_one_ne_zero_of_isArtinian_span {x : M} (hx : IsArtinian B (B ∙ x)) :
    {𝔐 : MaximalSpectrum B |
      LocalizedModule.mk x (1 : 𝔐.asIdeal.primeCompl) ≠ 0}.Finite := by
  have : IsArtinianRing (B ⧸ (B ∙ x).annihilator) :=
    TauCeti.isArtinianRing_quotient_annihilator_span hx
  have hsupp : (Module.support B (B ∙ x)).Finite :=
    Module.finite_support_of_isArtinianRing_quotient_annihilator
  refine (hsupp.preimage MaximalSpectrum.toPrimeSpectrum_injective.injOn).subset ?_
  intro 𝔐 h𝔐
  rw [Set.mem_preimage, Module.mem_support_iff_exists_annihilator]
  refine ⟨⟨x, Submodule.mem_span_singleton_self x⟩, ?_⟩
  have hle : (B ∙ x).annihilator ≤ 𝔐.asIdeal := by
    by_contra hnot
    exact h𝔐 ((LocalizedModule.mk_eq_zero_iff_not_annihilator_le (1 : 𝔐.asIdeal.primeCompl)).mpr
      hnot)
  refine fun r hr ↦ hle ?_
  rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
  exact congrArg Subtype.val hr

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
  classical
  by_cases hI : (B ∙ x).annihilator ≤ 𝔐₀.asIdeal
  · let I := (B ∙ x).annihilator
    have : IsArtinianRing (B ⧸ I) := TauCeti.isArtinianRing_quotient_annihilator_span (hM x)
    let 𝔪₀ : MaximalSpectrum (B ⧸ I) :=
      ⟨𝔐₀.asIdeal.map (Ideal.Quotient.mk I),
        Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rwa [Ideal.mk_ker])⟩
    have : 𝔪₀.asIdeal.IsPrime := 𝔪₀.isMaximal.isPrime
    have hs₀ : Ideal.Quotient.mk I (s : B) ∈ 𝔪₀.asIdeal.primeCompl := fun hmem ↦
      s.property ((Ideal.comap_map_mk hI).le hmem)
    let u : B ⧸ I := (MaximalSpectrum.toPiLocalizationEquiv (B ⧸ I)).symm
      (Pi.single 𝔪₀ (IsLocalization.mk' (Localization.AtPrime 𝔪₀.asIdeal) (1 : B ⧸ I)
        ⟨Ideal.Quotient.mk I s, hs₀⟩))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨b • x, ?_, fun 𝔐 h𝔐 ↦ mk_smul_eq_zero_of_mul_mem ?_⟩
    · have hzero : algebraMap (B ⧸ I) (Localization.AtPrime 𝔪₀.asIdeal)
          (Ideal.Quotient.mk I ((s : B) * b - 1)) = 0 := by
        rw [map_sub, map_mul, map_one, hb, mul_comm (Ideal.Quotient.mk I s) u, map_sub, map_mul,
          map_one, ← MaximalSpectrum.toPiLocalizationEquiv_apply_apply (B ⧸ I) u 𝔪₀,
          AlgEquiv.apply_symm_apply, Pi.single_eq_same, IsLocalization.mk'_spec, map_one, sub_self]
      obtain ⟨t, ht, hmem⟩ :=
        exists_notMem_mul_mem_of_localization_eq_zero (a := (s : B) * b - 1) hzero
      rw [mk_eq]
      refine ⟨⟨t, ht⟩, ?_⟩
      have hkill : t • ((s : B) • (b • x) - x) = 0 := by
        simpa [mul_smul, sub_smul] using (Submodule.mem_annihilator_span_singleton x _).mp hmem
      rw [smul_sub] at hkill
      simpa [Submonoid.smul_def] using sub_eq_zero.mp hkill
    · by_cases hI𝔐 : I ≤ 𝔐.asIdeal
      · let 𝔪 : MaximalSpectrum (B ⧸ I) :=
          ⟨𝔐.asIdeal.map (Ideal.Quotient.mk I),
            Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
              (by rwa [Ideal.mk_ker])⟩
        have : 𝔪.asIdeal.IsPrime := 𝔪.isMaximal.isPrime
        have hne : 𝔪 ≠ 𝔪₀ := fun heq ↦ h𝔐 <| MaximalSpectrum.ext <| by
          rw [← Ideal.comap_map_mk hI𝔐, ← Ideal.comap_map_mk hI]
          exact congrArg (fun q : MaximalSpectrum (B ⧸ I) ↦
            q.asIdeal.comap (Ideal.Quotient.mk I)) heq
        have hzero : algebraMap (B ⧸ I) (Localization.AtPrime 𝔪.asIdeal)
            (Ideal.Quotient.mk I b) = 0 := by
          rw [hb, ← MaximalSpectrum.toPiLocalizationEquiv_apply_apply (B ⧸ I) u 𝔪,
            AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hne]
        exact exists_notMem_mul_mem_of_localization_eq_zero hzero
      · obtain ⟨r, hr, hr𝔐⟩ := not_le_iff_exists_mem_notMem.mp hI𝔐
        exact ⟨r, hr𝔐, mul_comm r b ▸ I.mul_mem_left b hr⟩
  · refine ⟨0, ?_, fun _ _ ↦ by simp⟩
    rw [zero_mk, (LocalizedModule.mk_eq_zero_iff_not_annihilator_le s).mpr hI]

private noncomputable def toDirectSumAtMaximalAux (hM : ∀ x : M, IsArtinian B (B ∙ x))
    {ι : Type*} (f : ι → MaximalSpectrum B) (hf : Function.Injective f) :
    M →ₗ[B] ⨁ i : ι, LocalizedModule.AtPrime (f i).asIdeal M := by
  classical
  let mkVec : M → ⨁ i : ι, LocalizedModule.AtPrime (f i).asIdeal M := fun x ↦
    DFinsupp.mk ((finite_setOf_mk_one_ne_zero_of_isArtinian_span (hM x)).preimage hf.injOn).toFinset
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
        rw [DirectSum.add_apply, hmkVec, hmkVec, hmkVec, ← LocalizedModule.mkLinearMap_apply,
          ← LocalizedModule.mkLinearMap_apply, ← LocalizedModule.mkLinearMap_apply]
        exact map_add (LocalizedModule.mkLinearMap (f i).asIdeal.primeCompl M) x y
      map_smul' := fun b x ↦ DFinsupp.ext fun i ↦ by
        rw [RingHom.id_apply, DirectSum.smul_apply, hmkVec, hmkVec, LocalizedModule.smul'_mk] }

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

/-- **Stacks Project, Lemma 10.53.5 (Tag 00JA) for modules with Artinian cyclic submodules.**
The canonical map sends `M` isomorphically onto the direct sum of its localizations at the maximal
ideals of `B` in its support. -/
noncomputable def equivDirectSumAtMaximal (hM : ∀ x : M, IsArtinian B (B ∙ x)) :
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
      rw [LocalizedModule.mkLinearMap_apply]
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
theorem equivDirectSumAtMaximal_apply (hM : ∀ x : M, IsArtinian B (B ∙ x)) (x : M)
    (𝔐 : {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    equivDirectSumAtMaximal hM x 𝔐 = LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) :=
  toDirectSumAtMaximalAux_apply hM Subtype.val Subtype.val_injective x 𝔐

end SingleRing

section OverAlgebraProj

variable {A B M : Type*} [CommSemiring A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- Projection of `M` onto the direct sum of its localizations at the maximal ideals of `B`
whose contraction to `A` is disjoint from a submonoid `S`. -/
noncomputable def toDirectSumAtMaximalDisjoint (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A) :
    M →ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
          Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  toDirectSumAtMaximalAux hM Subtype.val Subtype.val_injective

@[simp]
theorem toDirectSumAtMaximalDisjoint_apply (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A) (x : M)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
          Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    toDirectSumAtMaximalDisjoint hM S x 𝔐 =
      LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) :=
  toDirectSumAtMaximalAux_apply hM Subtype.val Subtype.val_injective x 𝔐

/-- Projection of `M` onto the direct sum of its localizations at the maximal ideals of `B`
whose contraction to `A` is contained in a given ideal `𝔭` of `A`. -/
noncomputable def toDirectSumAtMaximalUnderLE (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) :
    M →ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A ≤ 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  toDirectSumAtMaximalAux hM Subtype.val Subtype.val_injective

@[simp]
theorem toDirectSumAtMaximalUnderLE_apply (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) (x : M)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A ≤ 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    toDirectSumAtMaximalUnderLE hM 𝔭 x 𝔐 =
      LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) :=
  toDirectSumAtMaximalAux_apply hM Subtype.val Subtype.val_injective x 𝔐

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

variable {A B M : Type*} [CommSemiring A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

private theorem iso_mk_component {S : Submonoid A} {P : MaximalSpectrum B → Prop}
    {f : M →ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // P 𝔐},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M}
    (hf : ∀ x 𝔐, f x 𝔐 = LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl))
    [IsLocalizedModule S (f.restrictScalars A)]
    (x : M) (s : S) (𝔐 : {𝔐 : MaximalSpectrum B // P 𝔐})
    (hmem : algebraMap A B s ∈ 𝔐.val.asIdeal.primeCompl) :
    IsLocalizedModule.iso S (f.restrictScalars A) (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x ⟨algebraMap A B s, hmem⟩ := by
  refine IsLocalizedModule.smul_injective (mkLinearMap 𝔐.val.asIdeal.primeCompl M)
    ⟨algebraMap A B s, hmem⟩ ?_
  dsimp only
  rw [Submonoid.mk_smul, Submonoid.mk_smul, IsScalarTower.algebraMap_smul, ← DirectSum.smul_apply,
    ← map_smul, smul'_mk, ← Submonoid.smul_def, mk_cancel s x,
    IsLocalizedModule.iso_mk_one S (f.restrictScalars A) x, LinearMap.coe_restrictScalars, hf,
    smul'_mk]
  exact (mk_cancel (⟨algebraMap A B s, hmem⟩ : 𝔐.val.asIdeal.primeCompl) x).symm

private theorem isUnit_smul_directSumAtMaximalDisjoint (S : Submonoid A) (s : S) :
    IsUnit (algebraMap A
      (Module.End A (⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
            Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M)) s) := by
  let ι' := {𝔐 : MaximalSpectrum B //
    Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let F' : ι' → Type _ := fun 𝔐 ↦ LocalizedModule.AtPrime 𝔐.val.asIdeal M
  have hcomp (𝔐 : ι') : Function.Bijective (algebraMap A (Module.End A (F' 𝔐)) s) := by
    have hs : algebraMap A B s ∈ 𝔐.val.asIdeal.primeCompl :=
      Set.disjoint_left.mp 𝔐.property.1 s.property
    have hbij := (Module.End.isUnit_iff _).mp
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap 𝔐.val.asIdeal.primeCompl M)
        ⟨algebraMap A B s, hs⟩)
    convert hbij using 1
    ext w
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact (IsScalarTower.algebraMap_smul B (s : A) w).symm
  have hlmap : algebraMap A (Module.End A (⨁ 𝔐 : ι', F' 𝔐)) s =
      DirectSum.lmap fun 𝔐 ↦ algebraMap A (Module.End A (F' 𝔐)) s := by
    refine LinearMap.ext fun y ↦ DFinsupp.ext fun 𝔐 ↦ ?_
    simp [DirectSum.lmap_apply, DirectSum.smul_apply]
  rw [Module.End.isUnit_iff, hlmap]
  exact ⟨(DirectSum.lmap_injective _).2 fun 𝔐 ↦ (hcomp 𝔐).1,
    (DirectSum.lmap_surjective _).2 fun 𝔐 ↦ (hcomp 𝔐).2⟩

omit [Module A M] [IsScalarTower A B M] in
private theorem surj_toDirectSumAtMaximalDisjoint (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A)
    (y : ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
          Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M) :
    ∃ x : M, toDirectSumAtMaximalDisjoint hM S x = y := by
  classical
  let ι := {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let ι' := {𝔐 : MaximalSpectrum B //
    Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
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
  refine ⟨(equivDirectSumAtMaximal hM).symm (lift y), DFinsupp.ext fun 𝔐 ↦ ?_⟩
  rw [toDirectSumAtMaximalDisjoint_apply,
    ← equivDirectSumAtMaximal_apply hM _ ⟨𝔐.val, 𝔐.property.2⟩,
    LinearEquiv.apply_symm_apply, hlift]

private theorem exists_smul_eq_of_toDirectSumAtMaximalDisjoint_eq
    (hM : ∀ x : M, IsArtinian B (B ∙ x)) (S : Submonoid A) {x₁ x₂ : M}
    (hx : toDirectSumAtMaximalDisjoint hM S x₁ = toDirectSumAtMaximalDisjoint hM S x₂) :
    ∃ c : S, c • x₁ = c • x₂ := by
  classical
  let ι := {𝔐 : MaximalSpectrum B // Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let d := equivDirectSumAtMaximal hM (x₁ - x₂)
  have hkill (𝔐 : ι) (h𝔐 : 𝔐 ∈ d.support) : ∃ (a : S) (n : ℕ), (a : A) ^ n • d 𝔐 = 0 := by
    have hnot : ¬ Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.val.asIdeal : Set B)) := by
      intro hdisj
      have h0 : toDirectSumAtMaximalDisjoint hM S (x₁ - x₂) ⟨𝔐.val, hdisj, 𝔐.property⟩ = 0 := by
        rw [map_sub, sub_eq_zero.mpr hx, DirectSum.zero_apply]
      rw [toDirectSumAtMaximalDisjoint_apply, ← equivDirectSumAtMaximal_apply hM] at h0
      exact DFinsupp.mem_support_iff.mp h𝔐 h0
    obtain ⟨a, haS, ha𝔐⟩ := Set.not_disjoint_iff.mp hnot
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_atPrime hM 𝔐.val.asIdeal (d 𝔐)
    exact ⟨⟨a, haS⟩, n, by
      rw [← IsScalarTower.algebraMap_smul B (a ^ n), map_pow]
      exact hn (algebraMap A B a) ha𝔐⟩
  choose a n han using hkill
  let c : S := ∏ 𝔐 ∈ d.support.attach, a 𝔐.val 𝔐.property ^ n 𝔐.val 𝔐.property
  refine ⟨c, sub_eq_zero.mp ?_⟩
  rw [← smul_sub, Submonoid.smul_def, ← IsScalarTower.algebraMap_smul B (c : A)]
  apply (equivDirectSumAtMaximal hM).injective
  rw [map_zero, map_smul]
  refine DFinsupp.ext fun 𝔐 ↦ ?_
  rw [DirectSum.smul_apply, IsScalarTower.algebraMap_smul, DFinsupp.zero_apply]
  by_cases hmem : 𝔐 ∈ d.support
  · rw [show (c : A) = ∏ q ∈ d.support.attach, (a q.val q.property : A) ^ n q.val q.property from
      (map_prod S.subtype _ _).trans (by simp only [Submonoid.coe_subtype, map_pow]),
      ← Finset.prod_erase_mul _ _ (Finset.mem_attach d.support ⟨𝔐, hmem⟩), mul_smul,
      han 𝔐 hmem, smul_zero]
  · rw [show d 𝔐 = 0 from DFinsupp.notMem_support_iff.mp hmem, smul_zero]

/-- If every cyclic `B`-submodule of `M` is Artinian and `S` is a submonoid of `A`, then
projecting `M` to the direct sum of its localizations at the maximal ideals of `B` whose
contraction to `A` is disjoint from `S` is a localization map at `S`. -/
theorem isLocalizedModule_toDirectSumAtMaximalDisjoint (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A) :
    IsLocalizedModule S ((toDirectSumAtMaximalDisjoint hM S).restrictScalars A) where
  map_units s := isUnit_smul_directSumAtMaximalDisjoint S s
  surj y :=
    let ⟨x, hx⟩ := surj_toDirectSumAtMaximalDisjoint hM S y
    ⟨⟨x, 1⟩, by rw [one_smul]; exact hx.symm⟩
  exists_of_eq hx := exists_smul_eq_of_toDirectSumAtMaximalDisjoint_eq hM S hx

/-- Localization of `M` at a submonoid `S` of `A` decomposes as the direct sum of its
localizations at the maximal ideals of `B` whose contraction to `A` is disjoint from `S`. -/
noncomputable def equivDirectSumAtMaximalDisjoint (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A) :
    LocalizedModule S M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
            Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  have := isLocalizedModule_toDirectSumAtMaximalDisjoint hM S
  IsLocalizedModule.iso S ((toDirectSumAtMaximalDisjoint hM S).restrictScalars A)

@[simp]
theorem equivDirectSumAtMaximalDisjoint_mk_one (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A) (x : M) :
    equivDirectSumAtMaximalDisjoint hM S (LocalizedModule.mk x 1) =
      toDirectSumAtMaximalDisjoint hM S x :=
  have := isLocalizedModule_toDirectSumAtMaximalDisjoint hM S
  IsLocalizedModule.iso_mk_one S ((toDirectSumAtMaximalDisjoint hM S).restrictScalars A) x

@[simp]
theorem equivDirectSumAtMaximalDisjoint_symm_toDirectSumAtMaximalDisjoint
    (hM : ∀ x : M, IsArtinian B (B ∙ x)) (S : Submonoid A) (x : M) :
    (equivDirectSumAtMaximalDisjoint hM S).symm (toDirectSumAtMaximalDisjoint hM S x) =
      LocalizedModule.mk x 1 :=
  have := isLocalizedModule_toDirectSumAtMaximalDisjoint hM S
  IsLocalizedModule.iso_symm_apply S ((toDirectSumAtMaximalDisjoint hM S).restrictScalars A) x

@[simp]
theorem equivDirectSumAtMaximalDisjoint_mk (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (S : Submonoid A) (x : M) (s : S)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
          Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    equivDirectSumAtMaximalDisjoint hM S (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x ⟨algebraMap A B s, Set.disjoint_left.mp 𝔐.property.1 s.property⟩ :=
  have := isLocalizedModule_toDirectSumAtMaximalDisjoint hM S
  iso_mk_component (toDirectSumAtMaximalDisjoint_apply hM S) x s 𝔐 _

/-- The localization of `M` at a submonoid `S` of `A` vanishes if and only if the localization
vanishes at every maximal ideal of `B` whose contraction to `A` is disjoint from `S`. -/
theorem subsingleton_iff_forall_disjoint (hM : ∀ x : M, IsArtinian B (B ∙ x)) (S : Submonoid A) :
    Subsingleton (LocalizedModule S M) ↔
      ∀ (𝔐 : Ideal B) [𝔐.IsMaximal], Disjoint (S : Set A) (𝔐.under A : Set A) →
        Subsingleton (LocalizedModule.AtPrime 𝔐 M) := by
  classical
  rw [(equivDirectSumAtMaximalDisjoint hM S).toEquiv.subsingleton_congr]
  constructor
  · intro h 𝔐 h𝔐 hdisj
    refine (subsingleton_or_nontrivial (LocalizedModule.AtPrime 𝔐 M)).resolve_right fun hnt ↦ ?_
    have hdisj' : Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐 : Set B)) := by
      simpa [Ideal.under_def] using hdisj
    let ι' := {𝔐 : MaximalSpectrum B //
      Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
    let F' : ι' → Type _ := fun 𝔐 ↦ LocalizedModule.AtPrime 𝔐.val.asIdeal M
    have : Subsingleton (LocalizedModule.AtPrime 𝔐 M) :=
      (DirectSum.of_injective (β := F') ⟨⟨𝔐, h𝔐⟩, hdisj', hnt⟩).subsingleton
    exact not_subsingleton_iff_nontrivial.mpr hnt this
  · intro h
    have : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
        Disjoint (S : Set A) (algebraMap A B ⁻¹' (𝔐.asIdeal : Set B)) ∧
          Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        Subsingleton (LocalizedModule.AtPrime 𝔐.val.asIdeal M) :=
      fun 𝔐 ↦ h 𝔐.val.asIdeal (by simpa [Ideal.under_def] using 𝔐.property.1)
    infer_instance

/-- The localization of `M` at a submonoid `S` of `A` is nontrivial if and only if the localization
is nontrivial at some maximal ideal of `B` whose contraction to `A` is disjoint from `S`. -/
theorem nontrivial_iff_exists_disjoint (hM : ∀ x : M, IsArtinian B (B ∙ x)) (S : Submonoid A) :
    Nontrivial (LocalizedModule S M) ↔
      ∃ (𝔐 : Ideal B) (_ : 𝔐.IsMaximal), Disjoint (S : Set A) (𝔐.under A : Set A) ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) := by
  simpa only [not_subsingleton_iff_nontrivial, not_forall, exists_prop] using
    (subsingleton_iff_forall_disjoint hM S).not

private theorem reindex_toDirectSumAtMaximal {S : Submonoid A} {P Q : MaximalSpectrum B → Prop}
    {fP : M →ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // P 𝔐},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M}
    {fQ : M →ₗ[B] ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // Q 𝔐},
      LocalizedModule.AtPrime 𝔐.val.asIdeal M}
    (hfP : ∀ x 𝔐, fP x 𝔐 = LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl))
    (hfQ : ∀ x 𝔐, fQ x 𝔐 = LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl))
    (hPQ : ∀ 𝔐, P 𝔐 ↔ Q 𝔐)
    [IsLocalizedModule S (fP.restrictScalars A)] :
    IsLocalizedModule S (fQ.restrictScalars A) := by
  have hEq : P = Q := funext fun 𝔐 ↦ propext (hPQ 𝔐)
  subst hEq
  have hf : fQ = fP := LinearMap.ext fun x ↦ DFinsupp.ext fun 𝔐 ↦ by rw [hfQ, hfP]
  rw [hf]
  infer_instance

/-- If every cyclic `B`-submodule of `M` is Artinian, then projecting `M` to the direct sum of its
localizations at the maximal ideals of `B` whose contraction is contained in a prime ideal `𝔭` of
`A` is a localization map at `𝔭`. -/
theorem isLocalizedModule_toDirectSumAtMaximalUnderLE (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    IsLocalizedModule.AtPrime 𝔭 ((toDirectSumAtMaximalUnderLE hM 𝔭).restrictScalars A) :=
  have := isLocalizedModule_toDirectSumAtMaximalDisjoint hM 𝔭.primeCompl
  reindex_toDirectSumAtMaximal
    (toDirectSumAtMaximalDisjoint_apply hM 𝔭.primeCompl)
    (toDirectSumAtMaximalUnderLE_apply hM 𝔭)
    (fun 𝔐 ↦ and_congr_left' (by
      rw [Set.disjoint_iff]
      exact ⟨fun h x hx ↦ by_contra fun hx𝔭 ↦ h ⟨hx𝔭, (Ideal.mem_under A 𝔐.asIdeal).mp hx⟩,
        fun h x ⟨hx₁, hx₂⟩ ↦ hx₁ (h ((Ideal.mem_under A 𝔐.asIdeal).mpr hx₂))⟩))

/-- Localization of `M` at a prime ideal `𝔭` of `A` decomposes as the direct sum of its
localizations at the maximal ideals of `B` whose contraction to `A` is contained in `𝔭`. -/
noncomputable def atPrimeEquivDirectSumUnderLE (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    LocalizedModule.AtPrime 𝔭 M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.asIdeal.under A ≤ 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  have := isLocalizedModule_toDirectSumAtMaximalUnderLE hM 𝔭
  IsLocalizedModule.iso 𝔭.primeCompl ((toDirectSumAtMaximalUnderLE hM 𝔭).restrictScalars A)

@[simp]
theorem atPrimeEquivDirectSumUnderLE_mk_one (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) :
    atPrimeEquivDirectSumUnderLE hM 𝔭 (LocalizedModule.mk x 1) =
      toDirectSumAtMaximalUnderLE hM 𝔭 x :=
  have := isLocalizedModule_toDirectSumAtMaximalUnderLE hM 𝔭
  IsLocalizedModule.iso_mk_one 𝔭.primeCompl
    ((toDirectSumAtMaximalUnderLE hM 𝔭).restrictScalars A) x

@[simp]
theorem atPrimeEquivDirectSumUnderLE_symm_toDirectSumAtMaximalUnderLE
    (hM : ∀ x : M, IsArtinian B (B ∙ x)) (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) :
    (atPrimeEquivDirectSumUnderLE hM 𝔭).symm (toDirectSumAtMaximalUnderLE hM 𝔭 x) =
      LocalizedModule.mk x 1 :=
  have := isLocalizedModule_toDirectSumAtMaximalUnderLE hM 𝔭
  IsLocalizedModule.iso_symm_apply 𝔭.primeCompl
    ((toDirectSumAtMaximalUnderLE hM 𝔭).restrictScalars A) x

@[simp]
theorem atPrimeEquivDirectSumUnderLE_mk (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) (s : 𝔭.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A ≤ 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    atPrimeEquivDirectSumUnderLE hM 𝔭 (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x
        ⟨algebraMap A B s, Localization.le_comap_primeCompl_iff.mpr 𝔐.property.1 s.property⟩ :=
  have := isLocalizedModule_toDirectSumAtMaximalUnderLE hM 𝔭
  iso_mk_component (toDirectSumAtMaximalUnderLE_apply hM 𝔭) x s 𝔐 _

/-- The localization of `M` at a prime ideal `𝔭` of `A` vanishes if and only if the localization
vanishes at every maximal ideal of `B` whose contraction to `A` is contained in `𝔭`. -/
theorem subsingleton_atPrime_iff_forall_under_le (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    Subsingleton (LocalizedModule.AtPrime 𝔭 M) ↔
      ∀ (𝔐 : Ideal B) [𝔐.IsMaximal], 𝔐.under A ≤ 𝔭 →
        Subsingleton (LocalizedModule.AtPrime 𝔐 M) := by
  rw [subsingleton_iff_forall_disjoint hM 𝔭.primeCompl]
  refine forall_congr' fun 𝔐 ↦ forall_congr' fun _ ↦ imp_congr_left ?_
  rw [Set.disjoint_iff]
  exact ⟨fun h x hx ↦ by_contra fun hx𝔭 ↦ h ⟨hx𝔭, hx⟩, fun h x ⟨hx₁, hx₂⟩ ↦ hx₁ (h hx₂)⟩

/-- The localization of `M` at a prime ideal `𝔭` of `A` is nontrivial if and only if the
localization is nontrivial at some maximal ideal of `B` whose contraction to `A` is contained in
`𝔭`. -/
theorem nontrivial_atPrime_iff_exists_under_le (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    Nontrivial (LocalizedModule.AtPrime 𝔭 M) ↔
      ∃ (𝔐 : Ideal B) (_ : 𝔐.IsMaximal), 𝔐.under A ≤ 𝔭 ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) := by
  simpa only [not_subsingleton_iff_nontrivial, not_forall, exists_prop] using
    (subsingleton_atPrime_iff_forall_under_le hM 𝔭).not

/-- If every cyclic `B`-submodule of `M` is Artinian and every maximal ideal in the support of `M`
whose contraction is contained in `𝔭` contracts to `𝔭`, then projecting `M` to the direct sum of
its localizations at the maximal ideals lying over `𝔭` is a localization map at `𝔭`. -/
theorem isLocalizedModule_toDirectSumAtMaximalOver (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭) :
    IsLocalizedModule.AtPrime 𝔭 ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A) :=
  have := isLocalizedModule_toDirectSumAtMaximalUnderLE hM 𝔭
  reindex_toDirectSumAtMaximal
    (toDirectSumAtMaximalUnderLE_apply hM 𝔭)
    (toDirectSumAtMaximalOver_apply hM 𝔭)
    (fun 𝔐 ↦ ⟨fun ⟨hle, hnt⟩ ↦ ⟨hmax 𝔐 hnt hle, hnt⟩, fun ⟨heq, hnt⟩ ↦ ⟨heq.le, hnt⟩⟩)

/-- Localization of `M` at a prime ideal `𝔭` of `A` decomposes as the direct sum of its
localizations at the maximal ideals of `B` lying over `𝔭`. -/
noncomputable def atPrimeEquivDirectSumOver (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭) :
    LocalizedModule.AtPrime 𝔭 M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  have := isLocalizedModule_toDirectSumAtMaximalOver hM 𝔭 hmax
  IsLocalizedModule.iso 𝔭.primeCompl ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A)

@[simp]
theorem atPrimeEquivDirectSumOver_mk_one (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭)
    (x : M) :
    atPrimeEquivDirectSumOver hM 𝔭 hmax (LocalizedModule.mk x 1) =
      toDirectSumAtMaximalOver hM 𝔭 x :=
  have := isLocalizedModule_toDirectSumAtMaximalOver hM 𝔭 hmax
  IsLocalizedModule.iso_mk_one 𝔭.primeCompl
    ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A) x

@[simp]
theorem atPrimeEquivDirectSumOver_symm_toDirectSumAtMaximalOver
    (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭)
    (x : M) :
    (atPrimeEquivDirectSumOver hM 𝔭 hmax).symm (toDirectSumAtMaximalOver hM 𝔭 x) =
      LocalizedModule.mk x 1 :=
  have := isLocalizedModule_toDirectSumAtMaximalOver hM 𝔭 hmax
  IsLocalizedModule.iso_symm_apply 𝔭.primeCompl
    ((toDirectSumAtMaximalOver hM 𝔭).restrictScalars A) x

@[simp]
theorem atPrimeEquivDirectSumOver_mk (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭)
    (x : M) (s : 𝔭.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    atPrimeEquivDirectSumOver hM 𝔭 hmax (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x
        ⟨algebraMap A B s, Localization.le_comap_primeCompl_iff.mpr 𝔐.property.1.le s.property⟩ :=
  have := isLocalizedModule_toDirectSumAtMaximalOver hM 𝔭 hmax
  iso_mk_component (toDirectSumAtMaximalOver_apply hM 𝔭) x s 𝔐 _

/-- Under the hypotheses of `LocalizedModule.atPrimeEquivDirectSumOver`, the localization at `𝔭`
vanishes if and only if the localization vanishes at every maximal ideal of `B` lying over `𝔭`. -/
theorem subsingleton_atPrime_iff_forall_over (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭) :
    Subsingleton (LocalizedModule.AtPrime 𝔭 M) ↔
      ∀ (𝔐 : Ideal B) [𝔐.IsMaximal], 𝔐.under A = 𝔭 →
        Subsingleton (LocalizedModule.AtPrime 𝔐 M) := by
  rw [subsingleton_atPrime_iff_forall_under_le hM 𝔭]
  refine ⟨fun h 𝔐 _ heq ↦ h 𝔐 heq.le, fun h 𝔐 h𝔐 hle ↦ ?_⟩
  refine (subsingleton_or_nontrivial (LocalizedModule.AtPrime 𝔐 M)).resolve_right fun hnt ↦ ?_
  exact not_subsingleton_iff_nontrivial.mpr hnt (h 𝔐 (hmax ⟨𝔐, h𝔐⟩ hnt hle))

/-- Under the hypotheses of `LocalizedModule.atPrimeEquivDirectSumOver`, the localization at `𝔭`
is nontrivial if and only if the localization is nontrivial at some maximal ideal of `B` lying over
`𝔭`. -/
theorem nontrivial_atPrime_iff_exists_over (hM : ∀ x : M, IsArtinian B (B ∙ x))
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hmax : ∀ 𝔐 : MaximalSpectrum B,
      Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M) →
        𝔐.asIdeal.under A ≤ 𝔭 → 𝔐.asIdeal.under A = 𝔭) :
    Nontrivial (LocalizedModule.AtPrime 𝔭 M) ↔
      ∃ (𝔐 : Ideal B) (_ : 𝔐.IsMaximal), 𝔐.under A = 𝔭 ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) := by
  simpa only [not_subsingleton_iff_nontrivial, not_forall, exists_prop] using
    (subsingleton_atPrime_iff_forall_over hM 𝔭 hmax).not

end OverAlgebra

end LocalizedModule
