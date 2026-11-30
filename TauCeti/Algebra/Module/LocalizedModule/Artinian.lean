/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Support
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.Finiteness.Cardinality

import Mathlib.RingTheory.Artinian.Ring

/-!
# Localization decomposition of modules over Artinian quotients

Over a commutative ring `R`, the canonical map from an `R`-module `M` into the product of its
localizations at the maximal ideals of `R` is always injective
(`LocalizedModule.piMaximal_injective`). When `R` is Artinian, this map is an isomorphism onto the
product — equivalently, the direct sum — of the localizations at the maximal ideals
(`IsArtinianRing.piLocalizedEquiv`, `IsArtinianRing.directSumLocalizedEquiv`), and restricting to
the maximal ideals in `Module.support R M` omits only zero summands
(`IsArtinianRing.piLocalizedSupportEquiv`, `IsArtinianRing.directSumLocalizedSupportEquiv`).

More generally, over an arbitrary commutative ring `R`, any `R`-module `M` for which the quotient
`R ⧸ Module.annihilator R M` is Artinian — in particular any finite-length or finite-cardinality
`R`-module — has support consisting exclusively of finitely many maximal ideals, decomposes as the
direct sum of its localizations at those maximal ideals, and satisfies power-annihilation of
elements of each maximal ideal on the corresponding localization. When `M` is finite as a set, each
residue field in the support is finite as well.

## Main definitions

* `LocalizedModule.piMaximal`: the canonical map `M →ₗ[R] Π m : MaximalSpectrum R, M_m`.
* `LocalizedModule.piMaximalSupport`: the canonical map into the product over maximal ideals in
  `Module.support R M`.
* `LocalizedModule.directSumMaximalSupport`: the canonical map into the direct sum over maximal
  ideals in `Module.support R M`.
* `IsArtinianRing.piLocalizedEquiv`, `IsArtinianRing.directSumLocalizedEquiv`: localization
  decompositions of a module over an Artinian ring.
* `TauCeti.directSumLocalizedSupportEquivOfIsArtinianRingQuotient`: localization decomposition
  when `R ⧸ Module.annihilator R M` is Artinian.

## Main results

* `LocalizedModule.piMaximal_injective`: injectivity of `M → Π m, M_m` over any commutative ring.
* `TauCeti.isMaximal_of_mem_support_of_isArtinianRing_quotient`: every prime in the support of `M`
  is maximal when `R ⧸ Module.annihilator R M` is Artinian.
* `TauCeti.finite_residueField_of_mem_support_of_finite`: for finite `M`, every prime in the
  support has finite residue field.
* `TauCeti.exists_pow_smul_eq_zero_localizedModule_of_isArtinianRing_quotient`: any element of a
  maximal ideal `m` acts nilpotently on `M_m` when `R ⧸ Module.annihilator R M` is Artinian.
-/

@[expose] public section

open scoped DirectSum

section General

namespace LocalizedModule

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical map from a module to the product of its localizations at all maximal ideals. -/
noncomputable def piMaximal :
    M →ₗ[R] ∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M :=
  LinearMap.pi fun m ↦ LocalizedModule.mkLinearMap m.asIdeal.primeCompl M

@[simp]
theorem piMaximal_apply (x : M) (m : MaximalSpectrum R) :
    piMaximal R M x m = LocalizedModule.mk x 1 :=
  rfl

/-- Over any commutative ring, a module injects into the product of its localizations at the
maximal ideals. -/
theorem piMaximal_injective : Function.Injective (piMaximal R M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have htop : (Submodule.span R {x}).annihilator = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hxm := congrFun hx ⟨m, hm⟩
    rw [piMaximal_apply, Pi.zero_apply, ← LocalizedModule.zero_mk (1 : m.primeCompl),
      LocalizedModule.mk_eq] at hxm
    obtain ⟨⟨s, hs⟩, hsx⟩ := hxm
    simp only [one_smul, smul_zero] at hsx
    exact hs (hle ((Submodule.mem_annihilator_span_singleton x s).mpr hsx))
  have h1 : (1 : R) ∈ (Submodule.span R {x}).annihilator := htop ▸ Submodule.mem_top
  simpa using (Submodule.mem_annihilator_span_singleton x 1).mp h1

/-- The canonical map from a module to the product of its localizations at the maximal ideals
lying in its support. -/
noncomputable def piMaximalSupport :
    M →ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  LinearMap.pi fun m ↦ LocalizedModule.mkLinearMap m.val.asIdeal.primeCompl M

@[simp]
theorem piMaximalSupport_apply (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    piMaximalSupport R M x m = LocalizedModule.mk x 1 :=
  rfl

/-- Over any commutative ring, a module injects into the product of its localizations at the
maximal ideals in its support. -/
theorem piMaximalSupport_injective : Function.Injective (piMaximalSupport R M) := by
  intro x y hxy
  refine piMaximal_injective R M (funext fun m ↦ ?_)
  by_cases hm : m.toPrimeSpectrum ∈ Module.support R M
  · exact congrFun hxy ⟨m, hm⟩
  · have : Subsingleton (LocalizedModule m.asIdeal.primeCompl M) :=
      (Module.notMem_support_iff (p := m.toPrimeSpectrum)).mp hm
    exact Subsingleton.elim _ _

/-- Projection from the product over all maximal ideals to the product over maximal ideals in
the support of `M`. -/
noncomputable def piMaximalToSupport :
    (∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M) →ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M where
  toFun f m := f m.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Omitting maximal ideals outside `Module.support R M` gives a linear equivalence on the product
of localizations. -/
noncomputable def piMaximalEquivSupport :
    (∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M) ≃ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M := by
  classical
  refine LinearEquiv.ofBijective (piMaximalToSupport R M) ⟨fun f g h ↦ funext fun m ↦ ?_, ?_⟩
  · by_cases hm : m.toPrimeSpectrum ∈ Module.support R M
    · exact congrFun h ⟨m, hm⟩
    · have : Subsingleton (LocalizedModule m.asIdeal.primeCompl M) :=
        (Module.notMem_support_iff (p := m.toPrimeSpectrum)).mp hm
      exact Subsingleton.elim _ _
  · intro g
    refine ⟨fun m ↦ if hm : m.toPrimeSpectrum ∈ Module.support R M then g ⟨m, hm⟩ else 0,
      funext fun m ↦ dite_eq_left m.property⟩

@[simp]
theorem piMaximalEquivSupport_comp_piMaximal :
    (piMaximalEquivSupport R M).toLinearMap.comp (piMaximal R M) = piMaximalSupport R M :=
  rfl

/-- The canonical map from a module into the direct sum of its localizations at the maximal
ideals in its support, when that support is finite. -/
noncomputable def directSumMaximalSupport
    [Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}] :
    M →ₗ[R]
      ⨁ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  letI := Fintype.ofFinite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}
  (DirectSum.linearEquivFunOnFintype R _ _).symm.toLinearMap.comp (piMaximalSupport R M)

@[simp]
theorem directSumMaximalSupport_apply
    [Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}] (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    directSumMaximalSupport R M x m = LocalizedModule.mk x 1 :=
  rfl

end LocalizedModule

end General

section Artinian

namespace IsArtinianRing

variable (R M : Type*) [CommRing R] [IsArtinianRing R] [AddCommGroup M] [Module R M]

private lemma exists_idempotent_lift (n : ℕ) (hn : nilradical R ^ n = ⊥) :
    ∃ e : MaximalSpectrum R → R,
      (∀ m, e m * e m = e m) ∧
      (∀ m m', m ≠ m' → e m * e m' = 0) ∧
      (∀ m, e m ∉ m.asIdeal) ∧
      (∀ m, ∀ a ∈ m.asIdeal ^ (n + 1), a * e m = 0) := by
  classical
  have hn' : nilradical R ^ (n + 1) = ⊥ :=
    eq_bot_iff.mpr <| (Ideal.pow_le_pow_right le_self_add).trans hn.le
  let q := quotNilradicalPowEquivPi R (n + 1)
  have hmk : Function.Injective (Ideal.Quotient.mk (nilradical R ^ (n + 1))) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, hn']
  choose e he using fun m : MaximalSpectrum R ↦
    Ideal.Quotient.mk_surjective (q.symm (Pi.single m 1))
  have hcomp (m m' : MaximalSpectrum R) :
      q (Ideal.Quotient.mk (nilradical R ^ (n + 1)) (e m)) m' =
        Pi.single (M := fun m'' : MaximalSpectrum R ↦ R ⧸ m''.asIdeal ^ (n + 1)) m 1 m' := by
    rw [he, AlgEquiv.apply_symm_apply]
  have hpi (x y : R) (h : ∀ m' : MaximalSpectrum R,
      q (Ideal.Quotient.mk (nilradical R ^ (n + 1)) x) m' =
        q (Ideal.Quotient.mk (nilradical R ^ (n + 1)) y) m') : x = y :=
    hmk (q.injective (funext h))
  refine ⟨e, fun m ↦ hpi _ _ fun m' ↦ ?_, fun m m' hmm' ↦ hpi _ _ fun m'' ↦ ?_,
    fun m hm ↦ ?_, fun m a ha ↦ hpi _ _ fun m' ↦ ?_⟩
  · simp only [map_mul, Pi.mul_apply, hcomp]
    by_cases h : m = m'
    · subst h; simp
    · simp [h]
  · simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, hcomp]
    by_cases h1 : m = m''
    · subst h1; simp [hmm']
    · simp [h1]
  · have h1 := hcomp m m
    simp only [Pi.single_eq_same] at h1
    change Ideal.Quotient.mk (m.asIdeal ^ (n + 1)) (e m) = 1 at h1
    have hdiff : e m - 1 ∈ m.asIdeal ^ (n + 1) := Ideal.Quotient.eq.mp h1
    have hle : m.asIdeal ^ (n + 1) ≤ m.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero n)
    exact m.isMaximal.ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
      simpa using m.asIdeal.sub_mem hm (hle hdiff)
  · simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, hcomp]
    by_cases h : m' = m
    · subst h
      have ha0 : Ideal.Quotient.mk (m'.asIdeal ^ (n + 1)) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ha
      change Ideal.Quotient.mk (m'.asIdeal ^ (n + 1)) a *
        Pi.single (M := fun m'' : MaximalSpectrum R ↦ R ⧸ m''.asIdeal ^ (n + 1)) m' 1 m' = 0
      rw [ha0, zero_mul]
    · simp [Ne.symm h]

private lemma exists_mk {R M : Type*} [CommSemiring R] {S : Submonoid R}
    [AddCommMonoid M] [Module R M] (y : LocalizedModule S M) :
    ∃ x s, LocalizedModule.mk x s = y :=
  y.induction_on fun x s ↦ ⟨x, s, rfl⟩

/-- **Stacks Lemma 10.53.6**: over a commutative Artinian ring, the canonical map from any
module to the product of its localizations at all maximal ideals is bijective. -/
theorem piMaximal_bijective : Function.Bijective (LocalizedModule.piMaximal R M) := by
  refine ⟨LocalizedModule.piMaximal_injective R M, fun y ↦ ?_⟩
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  obtain ⟨n, hn⟩ := isNilpotent_nilradical R
  obtain ⟨e, he_idem, he_orth, he_notMem, he_kill⟩ := exists_idempotent_lift R n hn
  choose xm sm hysm using fun m : MaximalSpectrum R ↦ exists_mk (y m)
  have hinv (m : MaximalSpectrum R) : ∃ v : R, (v * e m) * (sm m : R) = e m := by
    have hcop : Ideal.span {(sm m : R)} ⊔ m.asIdeal = ⊤ := by
      by_contra hne
      have hle : Ideal.span {(sm m : R)} ≤ m.asIdeal :=
        le_sup_left.trans_eq (m.isMaximal.eq_of_le hne le_sup_right).symm
      exact (sm m).property (hle (Ideal.mem_span_singleton_self _))
    obtain ⟨u, hu, a, ha, hua⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hsum : (1 - a) * ∑ i ∈ Finset.range (n + 1), a ^ i = 1 - a ^ (n + 1) := by
      have hgeom := geom_sum_mul a (n + 1)
      linear_combination -hgeom
    have h1a : 1 - a = r * (sm m : R) := by linear_combination -hua
    refine ⟨r * ∑ i ∈ Finset.range (n + 1), a ^ i, ?_⟩
    calc
      (r * ∑ i ∈ Finset.range (n + 1), a ^ i) * e m * (sm m : R)
        = (r * (sm m : R) * ∑ i ∈ Finset.range (n + 1), a ^ i) * e m := by ring
      _ = (1 - a ^ (n + 1)) * e m := by rw [← h1a, hsum]
      _ = e m - a ^ (n + 1) * e m := by ring
      _ = e m := by rw [he_kill m (a ^ (n + 1)) (Ideal.pow_mem_pow ha _), sub_zero]
  choose v hv using hinv
  refine ⟨∑ m : MaximalSpectrum R, (v m * e m) • xm m, funext fun m₀ ↦ ?_⟩
  rw [LocalizedModule.piMaximal_apply, ← hysm m₀, LocalizedModule.mk_eq]
  refine ⟨⟨e m₀, he_notMem m₀⟩, ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_one, mul_one, Finset.smul_sum, smul_smul]
  rw [Finset.sum_eq_single m₀]
  · calc
      (e m₀ * ((sm m₀ : R) * (v m₀ * e m₀))) • xm m₀
        = ((v m₀ * e m₀ * (sm m₀ : R)) * e m₀) • xm m₀ := by ring_nf
      _ = (e m₀ * e m₀) • xm m₀ := by rw [hv m₀]
      _ = e m₀ • xm m₀ := by rw [he_idem m₀]
  · intro m _ hm
    have h0 : e m₀ * ((sm m₀ : R) * (v m * e m)) = 0 := by
      calc
        e m₀ * ((sm m₀ : R) * (v m * e m)) = (sm m₀ : R) * v m * (e m₀ * e m) := by ring
        _ = 0 := by rw [he_orth m₀ m hm.symm, mul_zero]
    rw [h0, zero_smul]
  · intro hm₀
    exact absurd (Finset.mem_univ m₀) hm₀

/-- **Stacks Lemma 10.53.6**: an `R`-module over a commutative Artinian ring `R` is canonically
isomorphic to the product of its localizations at all maximal ideals of `R`. -/
noncomputable def piLocalizedEquiv :
    M ≃ₗ[R] ∀ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M :=
  LinearEquiv.ofBijective (LocalizedModule.piMaximal R M) (piMaximal_bijective R M)

@[simp]
theorem piLocalizedEquiv_apply (x : M) (m : MaximalSpectrum R) :
    piLocalizedEquiv R M x m = LocalizedModule.mk x 1 :=
  rfl

/-- An `R`-module over a commutative Artinian ring `R` is canonically isomorphic to the direct sum
of its localizations at all maximal ideals of `R`. -/
noncomputable def directSumLocalizedEquiv :
    M ≃ₗ[R] ⨁ m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl M :=
  letI := Fintype.ofFinite (MaximalSpectrum R)
  (piLocalizedEquiv R M).trans (DirectSum.linearEquivFunOnFintype R _ _).symm

@[simp]
theorem directSumLocalizedEquiv_apply (x : M) (m : MaximalSpectrum R) :
    directSumLocalizedEquiv R M x m = LocalizedModule.mk x 1 :=
  rfl

/-- An `R`-module over a commutative Artinian ring `R` is canonically isomorphic to the product of
its localizations at the maximal ideals in its support. -/
noncomputable def piLocalizedSupportEquiv :
    M ≃ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  (piLocalizedEquiv R M).trans (LocalizedModule.piMaximalEquivSupport R M)

@[simp]
theorem piLocalizedSupportEquiv_apply (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    piLocalizedSupportEquiv R M x m = LocalizedModule.mk x 1 :=
  rfl

/-- An `R`-module over a commutative Artinian ring `R` is canonically isomorphic to the direct sum
of its localizations at the maximal ideals in its support. -/
noncomputable def directSumLocalizedSupportEquiv :
    M ≃ₗ[R]
      ⨁ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  letI := Fintype.ofFinite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}
  (piLocalizedSupportEquiv R M).trans (DirectSum.linearEquivFunOnFintype R _ _).symm

@[simp]
theorem directSumLocalizedSupportEquiv_apply (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    directSumLocalizedSupportEquiv R M x m = LocalizedModule.mk x 1 :=
  rfl

end IsArtinianRing

end Artinian

section QuotientArtinian

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `R ⧸ Module.annihilator R M` is Artinian, then every prime ideal in `Module.support R M`
is maximal. -/
theorem isMaximal_of_mem_support_of_isArtinianRing_quotient
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M))
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R M) :
    p.asIdeal.IsMaximal := by
  have hle : Module.annihilator R M ≤ p.asIdeal := Module.annihilator_le_of_mem_support hp
  have : (p.asIdeal.map (Ideal.Quotient.mk (Module.annihilator R M))).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hle
  have : (p.asIdeal.map (Ideal.Quotient.mk (Module.annihilator R M))).IsMaximal :=
    IsArtinianRing.isMaximal_of_isPrime _
  exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Module.annihilator R M))
    Ideal.Quotient.mk_surjective |> fun h ↦ by
      rw [Ideal.comap_map_mk hle] at h
      exact h

/-- If `M` is finite as a set, then every prime ideal in `Module.support R M` has a finite residue
field (and in particular is maximal). -/
theorem finite_residueField_of_mem_support_of_finite [Finite M]
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R M) :
    Finite (R ⧸ p.asIdeal) := by
  have : Finite (R ⧸ Module.annihilator R M) := Module.finite_quotient_annihilator
  have hle : Module.annihilator R M ≤ p.asIdeal := Module.annihilator_le_of_mem_support hp
  exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

/-- If `R ⧸ Module.annihilator R M` is Artinian, then only finitely many maximal ideals lie in
`Module.support R M`. -/
theorem finite_support_maximalSpectrum_of_isArtinianRing_quotient
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M)) :
    Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M} := by
  let Q := R ⧸ Module.annihilator R M
  let π := Ideal.Quotient.mk (Module.annihilator R M)
  have : IsArtinianRing Q := hArt
  refine Finite.of_injective
    (fun m ↦ (⟨m.val.asIdeal.map π, by
      have hle : Module.annihilator R M ≤ m.val.asIdeal :=
        Module.annihilator_le_of_mem_support m.property
      have : (m.val.asIdeal.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
      exact IsArtinianRing.isMaximal_of_isPrime _⟩ : MaximalSpectrum Q)) ?_
  intro m₁ m₂ h
  ext1
  have hle₁ : Module.annihilator R M ≤ m₁.val.asIdeal :=
    Module.annihilator_le_of_mem_support m₁.property
  have hle₂ : Module.annihilator R M ≤ m₂.val.asIdeal :=
    Module.annihilator_le_of_mem_support m₂.property
  have hmap : m₁.val.asIdeal.map π = m₂.val.asIdeal.map π := congrArg MaximalSpectrum.asIdeal h
  have h1 : (m₁.val.asIdeal.map π).comap π = m₁.val.asIdeal := Ideal.comap_map_mk hle₁
  have h2 : (m₂.val.asIdeal.map π).comap π = m₂.val.asIdeal := Ideal.comap_map_mk hle₂
  exact MaximalSpectrum.ext (h1.symm.trans (congrArg (Ideal.comap π) hmap |>.trans h2))

/-- A finite-cardinality module has only finitely many maximal ideals in its support. -/
theorem finite_support_maximalSpectrum_of_finite [Finite M] :
    Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M} :=
  have : Finite (R ⧸ Module.annihilator R M) := Module.finite_quotient_annihilator
  finite_support_maximalSpectrum_of_isArtinianRing_quotient inferInstance

/-- A finite-length module has only finitely many maximal ideals in its support. -/
theorem finite_support_maximalSpectrum_of_isFiniteLength (hfl : IsFiniteLength R M) :
    Finite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M} :=
  finite_support_maximalSpectrum_of_isArtinianRing_quotient
    (isArtinianRing_quotient_annihilator hfl)

/-- If `R ⧸ Module.annihilator R M` is Artinian, then for every maximal ideal `m` of `R`, any
element of `m` acts nilpotently on `LocalizedModule m.asIdeal.primeCompl M` (uniformly over the
localization). -/
theorem exists_pow_smul_eq_zero_localizedModule_of_isArtinianRing_quotient
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M))
    (m : MaximalSpectrum R) {a : R} (ha : a ∈ m.asIdeal) :
    ∃ k : ℕ, ∀ y : LocalizedModule m.asIdeal.primeCompl M, a ^ k • y = 0 := by
  by_cases hle : Module.annihilator R M ≤ m.asIdeal
  · let Q := R ⧸ Module.annihilator R M
    let π := Ideal.Quotient.mk (Module.annihilator R M)
    have : IsArtinianRing Q := hArt
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical Q
    obtain ⟨e, _, _, he_notMem, he_kill⟩ := IsArtinianRing.exists_idempotent_lift Q n hn
    have : (m.asIdeal.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
    let q : MaximalSpectrum Q := ⟨m.asIdeal.map π, IsArtinianRing.isMaximal_of_isPrime _⟩
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e q)
    have hs_notMem : s ∉ m.asIdeal := by
      intro hsm
      exact he_notMem q (hs ▸ Ideal.mem_map_of_mem π hsm)
    have hkill_ann : s * a ^ (n + 1) ∈ Module.annihilator R M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (s * a ^ (n + 1)) = 0
      rw [map_mul, map_pow, hs, mul_comm]
      exact he_kill q (π a ^ (n + 1)) (Ideal.pow_mem_pow (Ideal.mem_map_of_mem π ha) _)
    refine ⟨n + 1, fun y ↦ ?_⟩
    refine y.induction_on fun x t ↦ ?_
    rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk t, LocalizedModule.mk_eq]
    refine ⟨⟨s, hs_notMem⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero]
    rw [smul_smul, smul_smul, mul_right_comm s (t : R), mul_smul]
    exact Module.mem_annihilator.mp hkill_ann ((t : R) • x)
  · obtain ⟨s, hs_ann, hs_notMem⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    refine ⟨0, fun y ↦ ?_⟩
    refine y.induction_on fun x t ↦ ?_
    rw [pow_zero, one_smul, ← LocalizedModule.zero_mk t, LocalizedModule.mk_eq]
    refine ⟨⟨s, hs_notMem⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero]
    exact Module.mem_annihilator.mp hs_ann ((t : R) • x)

private lemma isMaximal_comap_quotientMk {I : Ideal R} (q : MaximalSpectrum (R ⧸ I)) :
    (q.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private lemma mk_one_eq_of_quotient_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : MaximalSpectrum R) (x xm : M) (s : m.asIdeal.primeCompl)
    (q : MaximalSpectrum (R ⧸ Module.annihilator R M))
    (hmq : q.asIdeal.comap (Ideal.Quotient.mk (Module.annihilator R M)) = m.asIdeal)
    (hs_q : Ideal.Quotient.mk (Module.annihilator R M) (s : R) ∈ q.asIdeal.primeCompl)
    (hx_q : letI := Module.quotientAnnihilator (R := R) (M := M)
      LocalizedModule.mk x (1 : q.asIdeal.primeCompl) =
        LocalizedModule.mk xm
          ⟨Ideal.Quotient.mk (Module.annihilator R M) (s : R), hs_q⟩) :
    LocalizedModule.mk x (1 : m.asIdeal.primeCompl) = LocalizedModule.mk xm s := by
  let := Module.quotientAnnihilator (R := R) (M := M)
  rw [LocalizedModule.mk_eq] at hx_q
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx_q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hrm : r ∉ m.asIdeal := hmq ▸ hc
  have hrel : (⟨r, hrm⟩ : m.asIdeal.primeCompl) • s • x =
      (⟨r, hrm⟩ : m.asIdeal.primeCompl) • (1 : m.asIdeal.primeCompl) • xm := by
    simp only [Submonoid.smul_def, one_smul] at hcx ⊢
    exact hcx
  exact LocalizedModule.mk_eq.mpr ⟨⟨r, hrm⟩, hrel⟩

private lemma localized_mk_cast {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (y : ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
      LocalizedModule m.val.asIdeal.primeCompl M)
    {a b : MaximalSpectrum R} (ha : a.toPrimeSpectrum ∈ Module.support R M)
    (hb : b.toPrimeSpectrum ∈ Module.support R M) (hab : a = b) (x0 : M)
    (s0 : a.asIdeal.primeCompl) (hs0 : (s0 : R) ∈ b.asIdeal.primeCompl)
    (h0 : LocalizedModule.mk x0 s0 = y ⟨a, ha⟩) :
    LocalizedModule.mk x0 ⟨(s0 : R), hs0⟩ = y ⟨b, hb⟩ := by
  subst hab
  exact h0

/-- If `R ⧸ Module.annihilator R M` is Artinian, then `M` maps bijectively onto the product of
its localizations at the maximal ideals in `Module.support R M`. -/
theorem piMaximalSupport_bijective_of_isArtinianRing_quotient
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M)) :
    Function.Bijective (LocalizedModule.piMaximalSupport R M) := by
  classical
  refine ⟨LocalizedModule.piMaximalSupport_injective R M, fun y ↦ ?_⟩
  let Q := R ⧸ Module.annihilator R M
  let π := Ideal.Quotient.mk (Module.annihilator R M)
  let mkMax (q : MaximalSpectrum Q) : MaximalSpectrum R :=
    ⟨q.asIdeal.comap π, isMaximal_comap_quotientMk q⟩
  choose xm sm hysm using
    fun m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M} ↦
      IsArtinianRing.exists_mk (y m)
  let _ : Module Q M := Module.quotientAnnihilator
  let z (q : MaximalSpectrum Q) : LocalizedModule q.asIdeal.primeCompl M :=
    if h : (mkMax q).toPrimeSpectrum ∈ Module.support R M then
      LocalizedModule.mk (xm ⟨mkMax q, h⟩) ⟨π (sm ⟨mkMax q, h⟩),
        (sm ⟨mkMax q, h⟩).property⟩
    else 0
  obtain ⟨x, hx⟩ :=
    (@IsArtinianRing.piMaximal_bijective Q M _ hArt _ Module.quotientAnnihilator).2 z
  refine ⟨x, funext fun m ↦ ?_⟩
  have hle : Module.annihilator R M ≤ m.val.asIdeal :=
    Module.annihilator_le_of_mem_support m.property
  have : (m.val.asIdeal.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  let q : MaximalSpectrum Q := ⟨m.val.asIdeal.map π, IsArtinianRing.isMaximal_of_isPrime _⟩
  have hmq : mkMax q = m.val := MaximalSpectrum.ext (Ideal.comap_map_mk hle)
  have hm_supp : (mkMax q).toPrimeSpectrum ∈ Module.support R M := hmq ▸ m.property
  have hx_q : LocalizedModule.mk x (1 : q.asIdeal.primeCompl) = z q := congrFun hx q
  dsimp only [z] at hx_q
  rw [dite_eq_left hm_supp] at hx_q
  have hsm : (sm ⟨mkMax q, hm_supp⟩ : R) ∉ m.val.asIdeal :=
    hmq ▸ (sm ⟨mkMax q, hm_supp⟩).property
  have hm_eq := mk_one_eq_of_quotient_eq m.val x (xm ⟨mkMax q, hm_supp⟩)
    ⟨(sm ⟨mkMax q, hm_supp⟩ : R), hsm⟩ q (Ideal.comap_map_mk hle)
    (sm ⟨mkMax q, hm_supp⟩).property hx_q
  exact hm_eq.trans (localized_mk_cast y hm_supp m.property hmq
    (xm ⟨mkMax q, hm_supp⟩) (sm ⟨mkMax q, hm_supp⟩) hsm (hysm ⟨mkMax q, hm_supp⟩))

/-- When `R ⧸ Module.annihilator R M` is Artinian, `M` is canonically isomorphic to the product
of its localizations at the maximal ideals in `Module.support R M`. -/
noncomputable def piLocalizedSupportEquivOfIsArtinianRingQuotient
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M)) :
    M ≃ₗ[R]
      ∀ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  LinearEquiv.ofBijective (LocalizedModule.piMaximalSupport R M)
    (piMaximalSupport_bijective_of_isArtinianRing_quotient hArt)

@[simp]
theorem piLocalizedSupportEquivOfIsArtinianRingQuotient_apply
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M)) (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    piLocalizedSupportEquivOfIsArtinianRingQuotient hArt x m = LocalizedModule.mk x 1 :=
  rfl

/-- When `R ⧸ Module.annihilator R M` is Artinian, `M` is canonically isomorphic to the direct sum
of its localizations at the finitely many maximal ideals in `Module.support R M`. -/
noncomputable def directSumLocalizedSupportEquivOfIsArtinianRingQuotient
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M)) :
    M ≃ₗ[R]
      ⨁ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  have := finite_support_maximalSpectrum_of_isArtinianRing_quotient hArt
  letI := Fintype.ofFinite {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}
  (piLocalizedSupportEquivOfIsArtinianRingQuotient hArt).trans
    (DirectSum.linearEquivFunOnFintype R _ _).symm

@[simp]
theorem directSumLocalizedSupportEquivOfIsArtinianRingQuotient_apply
    (hArt : IsArtinianRing (R ⧸ Module.annihilator R M)) (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    directSumLocalizedSupportEquivOfIsArtinianRingQuotient hArt x m = LocalizedModule.mk x 1 :=
  rfl

/-- A finite-cardinality module is canonically isomorphic to the direct sum of its localizations
at the finitely many maximal ideals in its support. -/
noncomputable def directSumLocalizedSupportEquivOfFinite [Finite M] :
    M ≃ₗ[R]
      ⨁ m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M},
        LocalizedModule m.val.asIdeal.primeCompl M :=
  have : Finite (R ⧸ Module.annihilator R M) := Module.finite_quotient_annihilator
  directSumLocalizedSupportEquivOfIsArtinianRingQuotient inferInstance

@[simp]
theorem directSumLocalizedSupportEquivOfFinite_apply [Finite M] (x : M)
    (m : {m : MaximalSpectrum R // m.toPrimeSpectrum ∈ Module.support R M}) :
    directSumLocalizedSupportEquivOfFinite x m = LocalizedModule.mk x 1 :=
  rfl

end TauCeti

end QuotientArtinian
