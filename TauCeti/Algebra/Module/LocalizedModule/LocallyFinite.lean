/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import TauCeti.Algebra.Module.LocallyFinite
public import TauCeti.Algebra.Module.LocalizedModule.Artinian

import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Module.LocalizedModule.DirectSum

/-!
# Localization decomposition of locally finite modules along a ring homomorphism

Let `A →+* B` be a homomorphism of commutative rings and let `M` be a `B`-module that is locally
finite as a set (`TauCeti.IsLocallyFinite B M`).

* **Finite residue fields and maximal contraction.** Every prime `p ∈ Module.support B M` has a
  finite residue field `B ⧸ p.asIdeal` and is maximal; consequently its contraction
  `p.asIdeal.comap f` to `A` is maximal as well, with finite residue field
  (`TauCeti.finite_residueField_of_mem_support_of_isLocallyFinite`,
  `TauCeti.isMaximal_comap_of_mem_support_of_isLocallyFinite`).
* **Localization decomposition over `MaximalSpectrum A`.** When `[Algebra A B]` acts compatibly on
  `M`, localizing `M` at any `𝔪 : MaximalSpectrum A` decomposes `M_𝔪` as the direct sum of the
  localizations `M_𝔐` over all `𝔐 : MaximalSpectrum B` in the support of `M` lying over `𝔪`
  (`TauCeti.localizedEquivDirectSumOverMaximal`).
* **Torsion concentration transfer.** Localization `M_𝔪` vanishes if and only if `M_𝔐` vanishes for
  every `𝔐` lying over `𝔪` (`TauCeti.subsingleton_localizedModule_iff`), and for a graded locally
  finite module `M•`, concentration in a single degree transfers from `𝔪` to the maximal ideals
  `𝔐` over `𝔪` (`TauCeti.exists_maximalSpectrum_nontrivial_and_subsingleton_ne`).
* **Symmetry and polynomial compatibility.** Contraction commutes with compatible ring
  automorphisms (`TauCeti.comap_comap_ringEquiv`), polynomial reductions agree across the residue
  field embedding `A ⧸ 𝔪 →+* B ⧸ 𝔐` (`TauCeti.polynomialMap_quotientMk_eq`), and localizations
  transfer along any ring isomorphism `A ≃+* A₀` (`TauCeti.localizedMapOfRingEquiv`).

## Main definitions

* `TauCeti.directSumOverMaximal`: the canonical `A`-linear map from `M_𝔪` to
  `⨁ 𝔐, M_𝔐` indexed by maximal ideals `𝔐` in `Module.support B M` lying over `𝔪`.
* `TauCeti.localizedEquivDirectSumOverMaximal`: the resulting `A`-linear equivalence
  `M_𝔪 ≃ₗ[A] ⨁ 𝔐, M_𝔐`.
* `TauCeti.localizedMapOfRingEquiv`: the canonical `res`-semilinear map
  `M_𝔪 →ₛₗ[res] N_𝔪₀` induced by a semilinear map `M →ₛₗ[res] N` along `res : A ≃+* A₀`.

## Main results

* `TauCeti.isMaximal_of_mem_support_of_isLocallyFinite`: every prime in `Module.support B M` is
  maximal.
* `TauCeti.isMaximal_comap_of_mem_support_of_isLocallyFinite`: every prime in `Module.support B M`
  contracts to a maximal ideal of `A`.
* `TauCeti.directSumOverMaximal_bijective`: bijectivity of `TauCeti.directSumOverMaximal`.
* `TauCeti.subsingleton_localizedModule_iff`, `TauCeti.nontrivial_localizedModule_iff`:
  vanishing and nonvanishing of `M_𝔪` in terms of maximal ideals `𝔐` over `𝔪`.
* `TauCeti.localizedMapOfRingEquiv_bijective`: transfer of localization across a ring isomorphism.
-/

public section

open scoped DirectSum Polynomial

namespace TauCeti

section Support

variable {A B M : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module B M]

private lemma mem_support_span_singleton_of_annihilator_le {x : M} {p : PrimeSpectrum B}
    (hx : (Submodule.span B {x}).annihilator ≤ p.asIdeal) :
    p ∈ Module.support B (Submodule.span B {x}) := by
  rw [Module.mem_support_iff_of_finite]
  refine le_trans (fun r hr ↦ ?_) hx
  rw [Submodule.mem_annihilator]
  intro y hy
  exact Subtype.ext_iff.mp (Module.mem_annihilator.mp hr ⟨y, hy⟩)

/-- Every prime ideal in the support of a locally finite module has a finite residue field. -/
theorem finite_residueField_of_mem_support_of_isLocallyFinite [IsLocallyFinite B M]
    {p : PrimeSpectrum B} (hp : p ∈ Module.support B M) :
    Finite (B ⧸ p.asIdeal) := by
  obtain ⟨x, hx⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  have : Finite (Submodule.span B {x}) := IsLocallyFinite.finite_span_singleton x
  exact finite_residueField_of_mem_support_of_finite
    (mem_support_span_singleton_of_annihilator_le hx)

/-- Every prime ideal in the support of a locally finite module is maximal. -/
theorem isMaximal_of_mem_support_of_isLocallyFinite [IsLocallyFinite B M]
    {p : PrimeSpectrum B} (hp : p ∈ Module.support B M) :
    p.asIdeal.IsMaximal :=
  @Ideal.Quotient.maximal_of_isField B _ p.asIdeal
    (@Finite.isField_of_domain (B ⧸ p.asIdeal) _ (Ideal.Quotient.isDomain _)
      (finite_residueField_of_mem_support_of_isLocallyFinite hp))

/-- For a locally finite `B`-module `M` and any commutative ring homomorphism `f : A →+* B`,
every prime in `Module.support B M` contracts to an ideal with finite residue ring. -/
theorem finite_quotient_comap_of_mem_support_of_isLocallyFinite (f : A →+* B)
    [IsLocallyFinite B M] {p : PrimeSpectrum B} (hp : p ∈ Module.support B M) :
    Finite (A ⧸ p.asIdeal.comap f) :=
  have : Finite (B ⧸ p.asIdeal) := finite_residueField_of_mem_support_of_isLocallyFinite hp
  Finite.of_injective (Ideal.quotientMap p.asIdeal f le_rfl) Ideal.quotientMap_injective

/-- Every prime ideal in the support of a locally finite `B`-module contracts along any ring
homomorphism `f : A →+* B` to a maximal ideal of `A`. -/
theorem isMaximal_comap_of_mem_support_of_isLocallyFinite (f : A →+* B)
    [IsLocallyFinite B M] {p : PrimeSpectrum B} (hp : p ∈ Module.support B M) :
    (p.asIdeal.comap f).IsMaximal :=
  @Ideal.Quotient.maximal_of_isField A _ (p.asIdeal.comap f)
    (@Finite.isField_of_domain (A ⧸ p.asIdeal.comap f) _
      (@Ideal.Quotient.isDomain A _ (p.asIdeal.comap f) _ (p.isPrime.comap f))
      (finite_quotient_comap_of_mem_support_of_isLocallyFinite f hp))

/-- Specialization of `TauCeti.finite_quotient_comap_of_mem_support_of_isLocallyFinite` to a
maximal ideal `𝔐 : MaximalSpectrum B`. -/
theorem finite_quotient_comap_of_mem_support (f : A →+* B) [IsLocallyFinite B M]
    {𝔐 : MaximalSpectrum B} (h𝔐 : 𝔐.toPrimeSpectrum ∈ Module.support B M) :
    Finite (A ⧸ 𝔐.asIdeal.comap f) :=
  @finite_quotient_comap_of_mem_support_of_isLocallyFinite A B M _ _ _ _ f _
    𝔐.toPrimeSpectrum h𝔐

/-- Specialization of `TauCeti.isMaximal_comap_of_mem_support_of_isLocallyFinite` to a maximal
ideal `𝔐 : MaximalSpectrum B`. -/
theorem isMaximal_comap_of_mem_support (f : A →+* B) [IsLocallyFinite B M]
    {𝔐 : MaximalSpectrum B} (h𝔐 : 𝔐.toPrimeSpectrum ∈ Module.support B M) :
    (𝔐.asIdeal.comap f).IsMaximal :=
  isMaximal_comap_of_mem_support_of_isLocallyFinite f h𝔐

end Support

section DirectSumDecomposition

variable (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- For a module `M` such that `B ⧸ Module.annihilator B M` is Artinian, only finitely many
maximal ideals of `B` in `Module.support B M` lie over a given maximal ideal `𝔪` of `A`. -/
theorem finite_support_overMaximal_of_isArtinianRing_quotient
    (hArt : IsArtinianRing (B ⧸ Module.annihilator B M)) (𝔪 : MaximalSpectrum A) :
    Finite {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} := by
  have := finite_support_maximalSpectrum_of_isArtinianRing_quotient hArt
  exact Finite.of_injective
    (fun 𝔐 ↦ (⟨𝔐.val, 𝔐.property.1⟩ :
      {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B M}))
    fun 𝔐₁ 𝔐₂ h ↦ Subtype.ext (congrArg (fun p ↦ p.val) h)

/-- A finite-cardinality `B`-module has only finitely many maximal ideals in its support lying over
any maximal ideal `𝔪` of `A`. -/
theorem finite_support_overMaximal_of_finite [Finite M] (𝔪 : MaximalSpectrum A) :
    Finite {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} :=
  have : Finite (B ⧸ Module.annihilator B M) := Module.finite_quotient_annihilator
  finite_support_overMaximal_of_isArtinianRing_quotient A B M inferInstance 𝔪

variable {A B M} [Module A M] [IsScalarTower A B M]

private lemma mem_primeCompl_map_of_comap_eq {𝔪 : MaximalSpectrum A} {𝔐 : MaximalSpectrum B}
    (h : 𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal) {s : A} (hs : s ∈ 𝔪.asIdeal.primeCompl) :
    algebraMap A B s ∈ 𝔐.asIdeal.primeCompl :=
  fun hmem ↦ hs (Ideal.ext_iff.mp h _ |>.mp (Ideal.mem_comap.mpr hmem))

omit [Module A M] [IsScalarTower A B M] in
private lemma finite_nonzero_mk_overMaximal [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A)
    (x : M) :
    Set.Finite {𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B M ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} |
      LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) ≠ 0} := by
  have : Finite (Submodule.span B {x}) := IsLocallyFinite.finite_span_singleton x
  have : Finite {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B (Submodule.span B {x})} :=
    finite_support_maximalSpectrum_of_finite
  let f : ↥{𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} |
      LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) ≠ 0} →
    {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B (Submodule.span B {x})} := fun 𝔐 ↦
    ⟨𝔐.val.val, mem_support_span_singleton_of_annihilator_le fun r hr ↦ by
      by_contra hrm
      apply 𝔐.property
      rw [← LocalizedModule.zero_mk (1 : 𝔐.val.val.asIdeal.primeCompl), LocalizedModule.mk_eq]
      refine ⟨⟨r, hrm⟩, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero]
      exact (Submodule.mem_annihilator_span_singleton x r).mp hr⟩
  have hfin : Finite ↥{𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} |
      LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) ≠ 0} :=
    Finite.of_injective f fun 𝔐₁ 𝔐₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun p ↦ p.val) h))
  exact Set.toFinite _

private lemma smul_localizedModule_eq_algebraMap
    {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    {𝔪 : MaximalSpectrum A} {𝔐 : MaximalSpectrum B}
    (h : 𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal)
    (s : 𝔪.asIdeal.primeCompl) (y : LocalizedModule 𝔐.asIdeal.primeCompl N) :
    (s : A) • y = (⟨algebraMap A B s, mem_primeCompl_map_of_comap_eq h s.property⟩ :
      𝔐.asIdeal.primeCompl) • y := by
  refine y.induction_on fun m r ↦ ?_
  rw [LocalizedModule.smul'_mk, Submonoid.smul_def, LocalizedModule.smul'_mk, algebraMap_smul]

private noncomputable def directSumOverMaximalTo [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    M →ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B M ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
        LocalizedModule 𝔐.val.asIdeal.primeCompl M where
  toFun x :=
    ⟨fun 𝔐 ↦ LocalizedModule.mk x 1,
      Trunc.mk ⟨(finite_nonzero_mk_overMaximal 𝔪 x).toFinset.val, fun 𝔐 ↦ by
        by_cases hx : LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) = 0
        · exact Or.inr hx
        · exact Or.inl ((finite_nonzero_mk_overMaximal 𝔪 x).mem_toFinset.mpr hx)⟩⟩
  map_add' x y := by
    ext 𝔐
    rw [DFinsupp.add_apply, DFinsupp.coe_mk', DFinsupp.coe_mk', DFinsupp.coe_mk',
      ← LocalizedModule.mkLinearMap_apply 𝔐.val.asIdeal.primeCompl M (x + y),
      ← LocalizedModule.mkLinearMap_apply 𝔐.val.asIdeal.primeCompl M x,
      ← LocalizedModule.mkLinearMap_apply 𝔐.val.asIdeal.primeCompl M y,
      LinearMap.map_add]
  map_smul' a x := by
    ext 𝔐
    rw [RingHom.id_apply, DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.coe_mk', DFinsupp.coe_mk',
      LocalizedModule.smul'_mk]

private lemma directSumOverMaximalTo_apply [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) (x : M)
    (𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}) :
    directSumOverMaximalTo 𝔪 x 𝔐 = LocalizedModule.mk x 1 := rfl

private lemma isUnit_smul_directSumOverMaximal (𝔪 : MaximalSpectrum A) (s : 𝔪.asIdeal.primeCompl) :
    IsUnit (algebraMap A
      (Module.End A (⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B M ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
        LocalizedModule 𝔐.val.asIdeal.primeCompl M)) s) := by
  rw [Module.End.isUnit_iff]
  let inv : (⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔐.val.asIdeal.primeCompl M) →
    (⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔐.val.asIdeal.primeCompl M) :=
    DFinsupp.mapRange
      (fun 𝔐 ↦ LocalizedModule.divBy ⟨algebraMap A B s,
        mem_primeCompl_map_of_comap_eq 𝔐.property.2 s.property⟩)
      fun _ ↦ map_zero _
  refine ⟨fun z₁ z₂ h ↦ ?_, fun z ↦ ⟨inv z, ?_⟩⟩
  · ext 𝔐
    let t : 𝔐.val.asIdeal.primeCompl :=
      ⟨algebraMap A B s, mem_primeCompl_map_of_comap_eq 𝔐.property.2 s.property⟩
    have h𝔐 := congrArg (fun w ↦ LocalizedModule.divBy t (w 𝔐)) h
    dsimp only [Module.algebraMap_end_apply] at h𝔐
    rw [DFinsupp.coe_smul, Pi.smul_apply, smul_localizedModule_eq_algebraMap 𝔐.property.2 s,
      DFinsupp.coe_smul, Pi.smul_apply, smul_localizedModule_eq_algebraMap 𝔐.property.2 s] at h𝔐
    have hid (y : LocalizedModule 𝔐.val.asIdeal.primeCompl M) :
        LocalizedModule.divBy t (t • y) = y := by
      rw [Submonoid.smul_def]
      exact @LocalizedModule.divBy_mul_by B _ 𝔐.val.asIdeal.primeCompl M _ _ t y
    rw [hid, hid] at h𝔐
    exact h𝔐
  · ext 𝔐
    dsimp only [inv, Module.algebraMap_end_apply]
    rw [DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.mapRange_apply,
      smul_localizedModule_eq_algebraMap 𝔐.property.2 s, Submonoid.smul_def]
    exact @LocalizedModule.mul_by_divBy B _ 𝔐.val.asIdeal.primeCompl M _ _
      ⟨algebraMap A B s, mem_primeCompl_map_of_comap_eq 𝔐.property.2 s.property⟩ (z 𝔐)

variable (A B M) in
/-- The canonical `A`-linear map from the localization `M_𝔪` at a maximal ideal `𝔪` of `A` to the
direct sum of the localizations `M_𝔐` over all maximal ideals `𝔐` in `Module.support B M` lying
over `𝔪`. -/
noncomputable def directSumOverMaximal [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    LocalizedModule 𝔪.asIdeal.primeCompl M →ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B M ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
        LocalizedModule 𝔐.val.asIdeal.primeCompl M :=
  LocalizedModule.lift 𝔪.asIdeal.primeCompl (directSumOverMaximalTo 𝔪)
    (isUnit_smul_directSumOverMaximal 𝔪)

@[simp]
theorem directSumOverMaximal_mk [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A)
    (x : M) (s : 𝔪.asIdeal.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}) :
    directSumOverMaximal A B M 𝔪 (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x ⟨algebraMap A B s, fun hmem ↦
        s.property ((Ideal.ext_iff.mp 𝔐.property.2 _).mp (Ideal.mem_comap.mpr hmem))⟩ := by
  let t : 𝔐.val.asIdeal.primeCompl :=
    ⟨algebraMap A B s, mem_primeCompl_map_of_comap_eq 𝔐.property.2 s.property⟩
  have hmul : (s : A) • directSumOverMaximal A B M 𝔪 (LocalizedModule.mk x s) =
      directSumOverMaximalTo 𝔪 x := by
    rw [← LinearMap.map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
      LocalizedModule.mk_cancel, directSumOverMaximal, LocalizedModule.lift_mk_one]
  have h𝔐 := congrArg (fun w ↦ w 𝔐) hmul
  rw [DFinsupp.coe_smul, Pi.smul_apply, directSumOverMaximalTo_apply,
    smul_localizedModule_eq_algebraMap 𝔐.property.2 s,
    show LocalizedModule.mk x (1 : 𝔐.val.asIdeal.primeCompl) = t • LocalizedModule.mk x t by
      rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def t,
        LocalizedModule.mk_cancel]] at h𝔐
  exact IsLocalizedModule.smul_injective
    (LocalizedModule.mkLinearMap 𝔐.val.asIdeal.primeCompl M) t h𝔐

private lemma isLocalizedModule_id_of_comap_eq {𝔪 : MaximalSpectrum A} {𝔐 : MaximalSpectrum B}
    (h : 𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal)
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    IsLocalizedModule 𝔪.asIdeal.primeCompl
      (LinearMap.id :
        LocalizedModule 𝔐.asIdeal.primeCompl N →ₗ[A] LocalizedModule 𝔐.asIdeal.primeCompl N) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    let t : 𝔐.asIdeal.primeCompl := ⟨algebraMap A B s, mem_primeCompl_map_of_comap_eq h s.property⟩
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun y ↦ ⟨LocalizedModule.divBy t y, ?_⟩⟩
    · dsimp only [Module.algebraMap_end_apply] at heq
      rw [smul_localizedModule_eq_algebraMap h s y₁,
        smul_localizedModule_eq_algebraMap h s y₂] at heq
      exact IsLocalizedModule.smul_injective
        (LocalizedModule.mkLinearMap 𝔐.asIdeal.primeCompl N) t heq
    · induction y using LocalizedModule.induction_on with | h m r =>
      dsimp only [Module.algebraMap_end_apply]
      rw [smul_localizedModule_eq_algebraMap h s, Submonoid.smul_def, LocalizedModule.divBy_apply,
        LocalizedModule.liftOn_mk]
      dsimp only
      rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def (S := 𝔐.asIdeal.primeCompl) t m,
        LocalizedModule.mk_cancel_common_right]
  surj y := ⟨(y, 1), one_smul _ _⟩
  exists_of_eq h := ⟨1, congr_arg _ h⟩

private lemma subsingleton_localizedModule_of_comap_ne
    {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (hArt : IsArtinianRing (B ⧸ Module.annihilator B N))
    [IsLocallyFinite B N] {𝔪 : MaximalSpectrum A} {𝔐 : MaximalSpectrum B}
    (hsupp : 𝔐.toPrimeSpectrum ∈ Module.support B N)
    (hne : 𝔐.asIdeal.comap (algebraMap A B) ≠ 𝔪.asIdeal) :
    Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl
      (LocalizedModule 𝔐.asIdeal.primeCompl N)) := by
  have hmax : (𝔐.asIdeal.comap (algebraMap A B)).IsMaximal :=
    isMaximal_comap_of_mem_support (algebraMap A B) hsupp
  have hnotle : ¬ 𝔐.asIdeal.comap (algebraMap A B) ≤ 𝔪.asIdeal := fun hle ↦
    hne (hmax.eq_of_le 𝔪.isMaximal.ne_top hle)
  obtain ⟨a, ha_comap, ha_notMem⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_localizedModule_of_isArtinianRing_quotient
    hArt 𝔐 (Ideal.mem_comap.mp ha_comap)
  rw [LocalizedModule.subsingleton_iff]
  intro y
  refine ⟨a ^ k, 𝔪.asIdeal.primeCompl.pow_mem ha_notMem k, ?_⟩
  have hpow : a ^ k • y = algebraMap A B (a ^ k) • y := by
    refine y.induction_on fun m t ↦ ?_
    rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, algebraMap_smul]
  rw [hpow, map_pow]
  exact hk y

private noncomputable def directSumProj
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (𝔪 : MaximalSpectrum A)
    [Fintype {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}]
    (compIso : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B N ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔪.asIdeal.primeCompl (LocalizedModule 𝔐.val.asIdeal.primeCompl N) ≃ₗ[A]
        LocalizedModule 𝔐.val.asIdeal.primeCompl N) :
    (⨁ 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N},
        LocalizedModule 𝔪.asIdeal.primeCompl (LocalizedModule 𝔐.val.asIdeal.primeCompl N)) →ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B N ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
        LocalizedModule 𝔐.val.asIdeal.primeCompl N :=
  (DirectSum.linearEquivFunOnFintype A _ _).symm.toLinearMap.comp
    { toFun z 𝔐 := compIso 𝔐 (z ⟨𝔐.val, 𝔐.property.1⟩)
      map_add' z₁ z₂ := funext fun 𝔐 ↦ by
        simp only [Pi.add_apply, DirectSum.add_apply, map_add]
      map_smul' a z := funext fun 𝔐 ↦ by
        rw [Pi.smul_apply, DirectSum.smul_apply, map_smul, RingHom.id_apply] }

private lemma directSumProj_apply
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (𝔪 : MaximalSpectrum A)
    [Fintype {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}]
    (compIso : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B N ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔪.asIdeal.primeCompl (LocalizedModule 𝔐.val.asIdeal.primeCompl N) ≃ₗ[A]
        LocalizedModule 𝔐.val.asIdeal.primeCompl N)
    (z : ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N},
      LocalizedModule 𝔪.asIdeal.primeCompl (LocalizedModule 𝔐.val.asIdeal.primeCompl N))
    (𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}) :
    directSumProj N 𝔪 compIso z 𝔐 = compIso 𝔐 (z ⟨𝔐.val, 𝔐.property.1⟩) :=
  congrFun ((DirectSum.linearEquivFunOnFintype A _ _).apply_symm_apply
    (fun p ↦ compIso p (z ⟨p.val, p.property.1⟩))) 𝔐

private lemma directSumProj_bijective
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Finite N]
    (𝔪 : MaximalSpectrum A)
    [Fintype {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}]
    (compIso : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B N ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔪.asIdeal.primeCompl (LocalizedModule 𝔐.val.asIdeal.primeCompl N) ≃ₗ[A]
        LocalizedModule 𝔐.val.asIdeal.primeCompl N)
    (hcompOne : ∀ 𝔐 y, compIso 𝔐 (LocalizedModule.mk y 1) = y) :
    Function.Bijective (directSumProj N 𝔪 compIso) := by
  classical
  have : Finite (B ⧸ Module.annihilator B N) := Module.finite_quotient_annihilator
  have : Finite {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N} :=
    finite_support_maximalSpectrum_of_finite
  have := Fintype.ofFinite {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N}
  constructor
  · intro z₁ z₂ h
    ext 𝔐
    by_cases hc : 𝔐.val.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal
    · have h𝔐 := congrArg (fun w ↦ w ⟨𝔐.val, 𝔐.property, hc⟩) h
      rw [directSumProj_apply, directSumProj_apply] at h𝔐
      exact (compIso ⟨𝔐.val, 𝔐.property, hc⟩).injective h𝔐
    · have : Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl
          (LocalizedModule 𝔐.val.asIdeal.primeCompl N)) :=
        subsingleton_localizedModule_of_comap_ne inferInstance 𝔐.property hc
      exact Subsingleton.elim _ _
  · intro w
    let zFun : ∀ 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N},
        LocalizedModule 𝔪.asIdeal.primeCompl
          (LocalizedModule 𝔐.val.asIdeal.primeCompl N) := fun 𝔐 ↦
      if hc : 𝔐.val.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal then
        LocalizedModule.mk (w ⟨𝔐.val, 𝔐.property, hc⟩) 1
      else 0
    refine ⟨(DirectSum.linearEquivFunOnFintype A _ _).symm zFun, ?_⟩
    ext 𝔐
    rw [directSumProj_apply]
    have hz : ((DirectSum.linearEquivFunOnFintype A _ _).symm zFun) ⟨𝔐.val, 𝔐.property.1⟩ =
        zFun ⟨𝔐.val, 𝔐.property.1⟩ :=
      congrFun ((DirectSum.linearEquivFunOnFintype A _ _).apply_symm_apply zFun) _
    rw [hz]
    simp [zFun, 𝔐.property.2, hcompOne]

private noncomputable def directSumLocEquivOfFinite
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Finite N]
    (𝔪 : MaximalSpectrum A) :
    LocalizedModule 𝔪.asIdeal.primeCompl N ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N},
        LocalizedModule 𝔪.asIdeal.primeCompl (LocalizedModule 𝔐.val.asIdeal.primeCompl N) :=
  let eA : N ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N},
        LocalizedModule 𝔐.val.asIdeal.primeCompl N :=
    (directSumLocalizedSupportEquivOfFinite (R := B) (M := N)).restrictScalars A
  let locSum := DirectSum.lmap
    (fun 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N} ↦
      LocalizedModule.mkLinearMap 𝔪.asIdeal.primeCompl
        (LocalizedModule 𝔐.val.asIdeal.primeCompl N))
  have hloc : IsLocalizedModule 𝔪.asIdeal.primeCompl (locSum.comp eA.toLinearMap) := by
    have := IsLocalizedModule.directSum 𝔪.asIdeal.primeCompl
      (fun 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N} ↦
        LocalizedModule.mkLinearMap 𝔪.asIdeal.primeCompl
          (LocalizedModule 𝔐.val.asIdeal.primeCompl N))
    exact IsLocalizedModule.of_linearEquiv_right 𝔪.asIdeal.primeCompl locSum eA
  @IsLocalizedModule.iso _ _ 𝔪.asIdeal.primeCompl _ _ _ _ _ _ (locSum.comp eA.toLinearMap) hloc

private lemma directSumLocEquivOfFinite_mk_one
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Finite N]
    (𝔪 : MaximalSpectrum A) (x : N)
    (𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N}) :
    directSumLocEquivOfFinite N 𝔪 (LocalizedModule.mk x 1) 𝔐 =
      LocalizedModule.mk (LocalizedModule.mk x 1) 1 := by
  let eA : N ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N},
        LocalizedModule 𝔐.val.asIdeal.primeCompl N :=
    (directSumLocalizedSupportEquivOfFinite (R := B) (M := N)).restrictScalars A
  let locSum := DirectSum.lmap
    (fun 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N} ↦
      LocalizedModule.mkLinearMap 𝔪.asIdeal.primeCompl
        (LocalizedModule 𝔐.val.asIdeal.primeCompl N))
  have hloc : IsLocalizedModule 𝔪.asIdeal.primeCompl (locSum.comp eA.toLinearMap) := by
    have := IsLocalizedModule.directSum 𝔪.asIdeal.primeCompl
      (fun 𝔐 : {𝔐 : MaximalSpectrum B // 𝔐.toPrimeSpectrum ∈ Module.support B N} ↦
        LocalizedModule.mkLinearMap 𝔪.asIdeal.primeCompl
          (LocalizedModule 𝔐.val.asIdeal.primeCompl N))
    exact IsLocalizedModule.of_linearEquiv_right 𝔪.asIdeal.primeCompl locSum eA
  have hx : directSumLocEquivOfFinite N 𝔪 (LocalizedModule.mk x 1) =
      (locSum.comp eA.toLinearMap) x :=
    @IsLocalizedModule.iso_mk_one _ _ 𝔪.asIdeal.primeCompl _ _ _ _ _ _
      (locSum.comp eA.toLinearMap) hloc x
  rw [hx]
  dsimp only [LinearMap.comp_apply, locSum, DirectSum.lmap_apply, eA]
  rw [LocalizedModule.mkLinearMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_apply, directSumLocalizedSupportEquivOfFinite_apply]

private lemma directSumOverMaximal_bijective_of_finite
    (N : Type*) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Finite N]
    (𝔪 : MaximalSpectrum A) :
    Function.Bijective (directSumOverMaximal A B N 𝔪) := by
  classical
  have : Finite {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} :=
    finite_support_overMaximal_of_finite A B N 𝔪
  have := Fintype.ofFinite {𝔐 : MaximalSpectrum B //
    𝔐.toPrimeSpectrum ∈ Module.support B N ∧
      𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}
  let e1 := directSumLocEquivOfFinite (A := A) (B := B) N 𝔪
  let compIso (𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}) :=
    @IsLocalizedModule.iso _ _ 𝔪.asIdeal.primeCompl _ _ _ _ _ _
      (LinearMap.id : LocalizedModule 𝔐.val.asIdeal.primeCompl N →ₗ[A] _)
      (isLocalizedModule_id_of_comap_eq 𝔐.property.2 N)
  have hcompOne (𝔐) (y : LocalizedModule 𝔐.val.asIdeal.primeCompl N) :
      compIso 𝔐 (LocalizedModule.mk y 1) = y :=
    @IsLocalizedModule.iso_mk_one _ _ 𝔪.asIdeal.primeCompl _ _ _ _ _ _
      (LinearMap.id : LocalizedModule 𝔐.val.asIdeal.primeCompl N →ₗ[A] _)
      (isLocalizedModule_id_of_comap_eq 𝔐.property.2 N) y
  have hproj : Function.Bijective (directSumProj N 𝔪 compIso) :=
    directSumProj_bijective N 𝔪 compIso hcompOne
  have hcomp : (directSumProj N 𝔪 compIso).comp e1.toLinearMap =
      directSumOverMaximal A B N 𝔪 := by
    refine LocalizedModule.lift_unique 𝔪.asIdeal.primeCompl (directSumOverMaximalTo 𝔪)
      (isUnit_smul_directSumOverMaximal 𝔪) ((directSumProj N 𝔪 compIso).comp e1.toLinearMap)
      ?_ |>.symm
    ext x 𝔐
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1]
    rw [directSumProj_apply, LocalizedModule.mkLinearMap_apply,
      directSumLocEquivOfFinite_mk_one, hcompOne, directSumOverMaximalTo_apply]
  rw [← hcomp]
  exact hproj.comp e1.bijective

private lemma directSumOverMaximal_injective [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    Function.Injective (directSumOverMaximal A B M 𝔪) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using LocalizedModule.induction_on with | h x s =>
  let N := (Submodule.span B {x}).restrictScalars A
  have hNfin : Finite (Submodule.span B {x}) := IsLocallyFinite.finite_span_singleton x
  let eN : N ≃ₗ[B] Submodule.span B {x} :=
    Submodule.restrictScalarsEquiv (S := A) B M (Submodule.span B {x})
  have : Finite N := Finite.of_equiv (Submodule.span B {x}) eN.symm.toEquiv
  let ι : N →ₗ[B] M := (Submodule.span B {x}).subtype.comp eN.toLinearMap
  have hι_inj : Function.Injective ι :=
    (Submodule.injective_subtype _).comp eN.injective
  let x₀ : N := ⟨x, Submodule.mem_span_singleton_self x⟩
  have hzeroN : directSumOverMaximal A B N 𝔪 (LocalizedModule.mk x₀ s) = 0 := by
    ext 𝔐
    rw [directSumOverMaximal_mk, DirectSum.zero_apply]
    have hsupp : 𝔐.val.toPrimeSpectrum ∈ Module.support B M :=
      Module.support_subset_of_injective ι hι_inj 𝔐.property.1
    have hM := congrArg (fun w ↦ w ⟨𝔐.val, hsupp, 𝔐.property.2⟩) hz
    rw [directSumOverMaximal_mk, DirectSum.zero_apply] at hM
    apply LocalizedModule.map_injective 𝔐.val.asIdeal.primeCompl ι hι_inj
    rw [LocalizedModule.map_mk, map_zero]
    exact hM
  have hx₀ : LocalizedModule.mk x₀ s = 0 :=
    (directSumOverMaximal_bijective_of_finite N 𝔪).1
      (hzeroN.trans (map_zero _).symm)
  have hmap := congrArg (LocalizedModule.map 𝔪.asIdeal.primeCompl (ι.restrictScalars A)) hx₀
  have hιx : (ι.restrictScalars A) x₀ = x := rfl
  rw [LocalizedModule.map_mk, hιx, map_zero] at hmap
  exact hmap

private lemma mem_support_span_of_localized_mk_ne_zero {S₀ : Finset M}
    (𝔐 : MaximalSpectrum B) (rep : M × 𝔐.asIdeal.primeCompl)
    {zval : LocalizedModule 𝔐.asIdeal.primeCompl M}
    (hrep : LocalizedModule.mk rep.1 rep.2 = zval) (hzne : zval ≠ 0)
    (hmem : rep.1 ∈ (Submodule.span B (S₀ : Set M)).restrictScalars A) :
    𝔐.toPrimeSpectrum ∈
      Module.support B ((Submodule.span B (S₀ : Set M)).restrictScalars A) := by
  let N := (Submodule.span B (S₀ : Set M)).restrictScalars A
  let eN : N ≃ₗ[B] Submodule.span B (S₀ : Set M) :=
    Submodule.restrictScalarsEquiv (S := A) B M (Submodule.span B (S₀ : Set M))
  let ι : N →ₗ[B] M := (Submodule.span B (S₀ : Set M)).subtype.comp eN.toLinearMap
  have hnt : Nontrivial (LocalizedModule 𝔐.asIdeal.primeCompl N) :=
    ⟨⟨LocalizedModule.mk ⟨rep.1, hmem⟩ rep.2, 0, fun heq ↦ by
      have hmap := congrArg (LocalizedModule.map 𝔐.asIdeal.primeCompl ι) heq
      rw [LocalizedModule.map_mk, map_zero] at hmap
      have hι : ι ⟨rep.1, hmem⟩ = rep.1 := rfl
      rw [hι] at hmap
      exact hzne (hrep.symm.trans hmap)⟩⟩
  exact Module.mem_support_iff.mpr hnt

omit [IsScalarTower A B M] in
private lemma surjPreimageSum_apply_mem (𝔪 : MaximalSpectrum A)
    {N : Submodule A M} [Module B N]
    [DecidableEq {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}]
    (s : Finset {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal})
    (rep : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}, M × 𝔐.val.asIdeal.primeCompl)
    (hmemN : ∀ {𝔐}, 𝔐 ∈ s → (rep 𝔐).1 ∈ N)
    (hsuppN : ∀ {𝔐}, 𝔐 ∈ s → 𝔐.val.toPrimeSpectrum ∈ Module.support B N)
    {𝔐} (h𝔐 : 𝔐 ∈ s) :
    (∑ 𝔐' ∈ s.attach,
      DirectSum.of (fun 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B N ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} ↦
          LocalizedModule 𝔐.val.asIdeal.primeCompl N)
        ⟨𝔐'.val.val, hsuppN 𝔐'.property, 𝔐'.val.property.2⟩
        (LocalizedModule.mk ⟨(rep 𝔐'.val).1, hmemN 𝔐'.property⟩ (rep 𝔐'.val).2))
      ⟨𝔐.val, hsuppN h𝔐, 𝔐.property.2⟩ =
      LocalizedModule.mk ⟨(rep 𝔐).1, hmemN h𝔐⟩ (rep 𝔐).2 := by
  rw [DirectSum.sum_apply, Finset.sum_eq_single ⟨𝔐, h𝔐⟩]
  · exact DirectSum.of_eq_same _ _
  · intro 𝔐' _ hne
    refine DirectSum.of_eq_of_ne _ _ _ fun heq ↦ ?_
    exact hne (Subtype.ext (Subtype.ext (congrArg Subtype.val heq).symm))
  · exact fun hn ↦ absurd (Finset.mem_attach s ⟨𝔐, h𝔐⟩) hn

omit [IsScalarTower A B M] in
private lemma surjPreimageSum_apply_notMem (𝔪 : MaximalSpectrum A)
    {N : Submodule A M} [Module B N]
    [DecidableEq {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}]
    (s : Finset {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal})
    (rep : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}, M × 𝔐.val.asIdeal.primeCompl)
    (hmemN : ∀ {𝔐}, 𝔐 ∈ s → (rep 𝔐).1 ∈ N)
    (hsuppN : ∀ {𝔐}, 𝔐 ∈ s → 𝔐.val.toPrimeSpectrum ∈ Module.support B N)
    {𝔐} (h𝔐 : 𝔐 ∉ s) (hsN : 𝔐.val.toPrimeSpectrum ∈ Module.support B N) :
    (∑ 𝔐' ∈ s.attach,
      DirectSum.of (fun 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B N ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} ↦
          LocalizedModule 𝔐.val.asIdeal.primeCompl N)
        ⟨𝔐'.val.val, hsuppN 𝔐'.property, 𝔐'.val.property.2⟩
        (LocalizedModule.mk ⟨(rep 𝔐'.val).1, hmemN 𝔐'.property⟩ (rep 𝔐'.val).2))
      ⟨𝔐.val, hsN, 𝔐.property.2⟩ = 0 := by
  rw [DirectSum.sum_apply, Finset.sum_eq_zero]
  intro 𝔐' _
  have hne : 𝔐'.val ≠ 𝔐 := fun heq ↦ h𝔐 (heq ▸ 𝔐'.property)
  refine DirectSum.of_eq_of_ne _ _ _ fun heq ↦ ?_
  exact hne (Subtype.ext (congrArg Subtype.val heq).symm)

private lemma directSumOverMaximal_surj_map [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A)
    {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [IsLocallyFinite B N] (ι : N →ₗ[B] M)
    (z : ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B M ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔐.val.asIdeal.primeCompl M)
    (wN : LocalizedModule 𝔪.asIdeal.primeCompl N)
    (hmap_mem : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B M ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      ∀ hsupp : 𝔐.val.toPrimeSpectrum ∈ Module.support B N,
        LocalizedModule.map 𝔐.val.asIdeal.primeCompl ι
          (directSumOverMaximal A B N 𝔪 wN ⟨𝔐.val, hsupp, 𝔐.property.2⟩) = z 𝔐)
    (hzero : ∀ 𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.toPrimeSpectrum ∈ Module.support B M ∧
          𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      𝔐.val.toPrimeSpectrum ∉ Module.support B N → z 𝔐 = 0) :
    directSumOverMaximal A B M 𝔪
      (LocalizedModule.map 𝔪.asIdeal.primeCompl (ι.restrictScalars A) wN) = z := by
  induction wN using LocalizedModule.induction_on with | h y s =>
  ext 𝔐
  rw [LocalizedModule.map_mk, LinearMap.coe_restrictScalars, directSumOverMaximal_mk]
  by_cases hsN : 𝔐.val.toPrimeSpectrum ∈ Module.support B N
  · have h := hmap_mem 𝔐 hsN
    rw [directSumOverMaximal_mk, LocalizedModule.map_mk] at h
    exact h
  · rw [hzero 𝔐 hsN]
    have : Subsingleton (LocalizedModule 𝔐.val.asIdeal.primeCompl N) :=
      (Module.notMem_support_iff (p := 𝔐.val.toPrimeSpectrum)).mp hsN
    have hy : LocalizedModule.mk y
        (⟨algebraMap A B s, mem_primeCompl_map_of_comap_eq 𝔐.property.2 s.property⟩ :
          𝔐.val.asIdeal.primeCompl) = 0 :=
      Subsingleton.elim _ _
    have hmap := congrArg (LocalizedModule.map 𝔐.val.asIdeal.primeCompl ι) hy
    simpa only [LocalizedModule.map_mk, map_zero] using hmap

private lemma directSumOverMaximal_surjective [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    Function.Surjective (directSumOverMaximal A B M 𝔪) := by
  classical
  intro z
  let rep (𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}) :
      M × 𝔐.val.asIdeal.primeCompl :=
    let h := Classical.choose (Quot.exists_rep (z 𝔐))
    (h.1, h.2)
  have hrep (𝔐) : LocalizedModule.mk (rep 𝔐).1 (rep 𝔐).2 = z 𝔐 :=
    Classical.choose_spec (Quot.exists_rep (z 𝔐))
  let S₀ : Finset M := z.support.image (fun 𝔐 ↦ (rep 𝔐).1)
  let N := (Submodule.span B (S₀ : Set M)).restrictScalars A
  have hNfin : Finite (Submodule.span B (S₀ : Set M)) := IsLocallyFinite.finite_span S₀
  let eN : N ≃ₗ[B] Submodule.span B (S₀ : Set M) :=
    Submodule.restrictScalarsEquiv (S := A) B M (Submodule.span B (S₀ : Set M))
  have : Finite N := Finite.of_equiv (Submodule.span B (S₀ : Set M)) eN.symm.toEquiv
  let ι : N →ₗ[B] M := (Submodule.span B (S₀ : Set M)).subtype.comp eN.toLinearMap
  have hmemN {𝔐} (h𝔐 : 𝔐 ∈ z.support) : (rep 𝔐).1 ∈ N :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h𝔐))
  have hsuppN {𝔐} (h𝔐 : 𝔐 ∈ z.support) : 𝔐.val.toPrimeSpectrum ∈ Module.support B N :=
    mem_support_span_of_localized_mk_ne_zero 𝔐.val (rep 𝔐) (hrep 𝔐)
      (DFinsupp.mem_support_iff.mp h𝔐) (hmemN h𝔐)
  let zN : ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B N ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
      LocalizedModule 𝔐.val.asIdeal.primeCompl N :=
    ∑ 𝔐 ∈ z.support.attach,
      DirectSum.of (fun 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B N ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} ↦
          LocalizedModule 𝔐.val.asIdeal.primeCompl N)
        ⟨𝔐.val.val, hsuppN 𝔐.property, 𝔐.val.property.2⟩
        (LocalizedModule.mk ⟨(rep 𝔐.val).1, hmemN 𝔐.property⟩ (rep 𝔐.val).2)
  obtain ⟨wN, hwN⟩ := (directSumOverMaximal_bijective_of_finite N 𝔪).2 zN
  refine ⟨LocalizedModule.map 𝔪.asIdeal.primeCompl (ι.restrictScalars A) wN,
    directSumOverMaximal_surj_map 𝔪 ι z wN (fun 𝔐 hsN ↦ ?_) fun 𝔐 hnot ↦ ?_⟩
  · have h𝔐N := congrArg (fun w ↦ w ⟨𝔐.val, hsN, 𝔐.property.2⟩) hwN
    by_cases h𝔐 : 𝔐 ∈ z.support
    · rw [surjPreimageSum_apply_mem 𝔪 z.support rep hmemN hsuppN h𝔐] at h𝔐N
      have hmap := congrArg (LocalizedModule.map 𝔐.val.asIdeal.primeCompl ι) h𝔐N
      rw [LocalizedModule.map_mk] at hmap
      exact hmap.trans (hrep 𝔐)
    · rw [surjPreimageSum_apply_notMem 𝔪 z.support rep hmemN hsuppN h𝔐 hsN] at h𝔐N
      rw [h𝔐N, map_zero, DFinsupp.notMem_support_iff.mp h𝔐]
  · exact DFinsupp.notMem_support_iff.mp fun h𝔐 ↦ hnot (hsuppN h𝔐)

variable (A B M) in
/-- For a locally finite `B`-module `M` with compatible `A`-action, `TauCeti.directSumOverMaximal`
is bijective. -/
theorem directSumOverMaximal_bijective [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    Function.Bijective (directSumOverMaximal A B M 𝔪) :=
  ⟨directSumOverMaximal_injective 𝔪, directSumOverMaximal_surjective 𝔪⟩

variable (A B M) in
/-- A locally finite `B`-module `M` with compatible `A`-action satisfies
`M_𝔪 ≃ₗ[A] ⨁ 𝔐, M_𝔐` at every maximal ideal `𝔪` of `A`, indexed by the maximal ideals `𝔐`
in `Module.support B M` lying over `𝔪`. -/
noncomputable def localizedEquivDirectSumOverMaximal [IsLocallyFinite B M]
    (𝔪 : MaximalSpectrum A) :
    LocalizedModule 𝔪.asIdeal.primeCompl M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B M ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal},
        LocalizedModule 𝔐.val.asIdeal.primeCompl M :=
  LinearEquiv.ofBijective (directSumOverMaximal A B M 𝔪) (directSumOverMaximal_bijective A B M 𝔪)

@[simp]
theorem localizedEquivDirectSumOverMaximal_mk [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A)
    (x : M) (s : 𝔪.asIdeal.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
      𝔐.toPrimeSpectrum ∈ Module.support B M ∧
        𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal}) :
    localizedEquivDirectSumOverMaximal A B M 𝔪 (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x ⟨algebraMap A B s,
        fun hmem ↦ s.property ((Ideal.ext_iff.mp 𝔐.property.2 _).mp (Ideal.mem_comap.mpr hmem))⟩ :=
  directSumOverMaximal_mk 𝔪 x s 𝔐

end DirectSumDecomposition

section VanishingAndConcentration

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- For a locally finite `B`-module `M` with compatible `A`-action, `M_𝔪` is subsingleton iff
`M_𝔐` is subsingleton for every `𝔐 : MaximalSpectrum B` lying over `𝔪`. -/
theorem subsingleton_localizedModule_iff {M : Type*} [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl M) ↔
      ∀ 𝔐 : MaximalSpectrum B, 𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal →
        Subsingleton (LocalizedModule 𝔐.asIdeal.primeCompl M) := by
  classical
  let e := localizedEquivDirectSumOverMaximal A B M 𝔪
  rw [e.subsingleton_congr]
  constructor
  · intro h 𝔐 hcomap
    by_cases hsupp : 𝔐.toPrimeSpectrum ∈ Module.support B M
    · refine ⟨fun x y ↦ ?_⟩
      let idx : {𝔐 : MaximalSpectrum B //
          𝔐.toPrimeSpectrum ∈ Module.support B M ∧
            𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} := ⟨𝔐, hsupp, hcomap⟩
      have heq :
          DirectSum.of (fun p : {𝔐 : MaximalSpectrum B //
              𝔐.toPrimeSpectrum ∈ Module.support B M ∧
                𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} ↦
              LocalizedModule p.val.asIdeal.primeCompl M) idx x =
            DirectSum.of (fun p : {𝔐 : MaximalSpectrum B //
              𝔐.toPrimeSpectrum ∈ Module.support B M ∧
                𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal} ↦
              LocalizedModule p.val.asIdeal.primeCompl M) idx y :=
        Subsingleton.elim _ _
      simpa [DirectSum.of_eq_same] using congrArg (fun f ↦ f idx) heq
    · exact (Module.notMem_support_iff (p := 𝔐.toPrimeSpectrum)).mp hsupp
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    ext 𝔐
    have := h 𝔐.val 𝔐.property.2
    exact Subsingleton.elim _ _

/-- For a locally finite `B`-module `M` with compatible `A`-action, `M_𝔪` is nontrivial iff there
exists `𝔐 : MaximalSpectrum B` lying over `𝔪` such that `M_𝔐` is nontrivial. -/
theorem nontrivial_localizedModule_iff {M : Type*} [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [IsLocallyFinite B M] (𝔪 : MaximalSpectrum A) :
    Nontrivial (LocalizedModule 𝔪.asIdeal.primeCompl M) ↔
      ∃ 𝔐 : MaximalSpectrum B, 𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal ∧
        Nontrivial (LocalizedModule 𝔐.asIdeal.primeCompl M) := by
  rw [← not_subsingleton_iff_nontrivial,
    subsingleton_localizedModule_iff (A := A) (B := B) (M := M)]
  push Not
  exact Iff.rfl

/-- If a graded locally finite `B`-module `M` with compatible `A`-action is concentrated in a
single degree `i₀` at `𝔪 : MaximalSpectrum A` and nontrivial there, then there exists a maximal
ideal `𝔐` of `B` lying over `𝔪` at which `M i₀` is nontrivial while every other degree vanishes. -/
theorem exists_maximalSpectrum_nontrivial_and_subsingleton_ne {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [∀ i, Module B (M i)]
    [∀ i, IsScalarTower A B (M i)] [∀ i, IsLocallyFinite B (M i)]
    (𝔪 : MaximalSpectrum A) (i₀ : ι)
    (h0 : Nontrivial (LocalizedModule 𝔪.asIdeal.primeCompl (M i₀)))
    (hne : ∀ i ≠ i₀, Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (M i))) :
    ∃ 𝔐 : MaximalSpectrum B,
      𝔐.asIdeal.comap (algebraMap A B) = 𝔪.asIdeal ∧
        Nontrivial (LocalizedModule 𝔐.asIdeal.primeCompl (M i₀)) ∧
        ∀ i ≠ i₀, Subsingleton (LocalizedModule 𝔐.asIdeal.primeCompl (M i)) := by
  obtain ⟨𝔐, hcomap, h𝔐⟩ :=
    (nontrivial_localizedModule_iff (A := A) (B := B) (M := M i₀) 𝔪).mp h0
  exact ⟨𝔐, hcomap, h𝔐, fun i hi ↦
    (subsingleton_localizedModule_iff (A := A) (B := B) (M := M i) 𝔪).mp (hne i hi) 𝔐 hcomap⟩

end VanishingAndConcentration

section CompatibilityAndTransfer

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Contraction along a ring homomorphism `f : A →+* B` commutes with preimages under compatible
ring automorphisms. -/
theorem comap_comap_ringEquiv (f : A →+* B) (ιA : A ≃+* A) (ιB : B ≃+* B)
    (hcomm : ∀ a, f (ιA a) = ιB (f a)) (J : Ideal B) :
    (J.comap ιB.toRingHom).comap f = (J.comap f).comap ιA.toRingHom := by
  ext a
  simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hcomm]

/-- Contraction along a ring homomorphism `f : A →+* B` commutes with images under compatible ring
automorphisms. -/
theorem comap_map_ringEquiv (f : A →+* B) (ιA : A ≃+* A) (ιB : B ≃+* B)
    (hcomm : ∀ a, f (ιA a) = ιB (f a)) (J : Ideal B) :
    (J.map ιB.toRingHom).comap f = (J.comap f).map ιA.toRingHom := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective ιB.toRingHom ιB.surjective,
    Ideal.mem_map_iff_of_surjective ιA.toRingHom ιA.surjective]
  constructor
  · rintro ⟨b, hb, hfb⟩
    refine ⟨ιA.symm a, ?_, ιA.apply_symm_apply a⟩
    have hinv : f (ιA.symm a) = ιB.symm (f a) := by
      apply ιB.injective
      rw [ιB.apply_symm_apply, ← hcomm, ιA.apply_symm_apply]
    have hbinv : b = ιB.symm (f a) := by
      apply ιB.injective
      rw [ιB.apply_symm_apply]
      exact hfb
    simpa only [Ideal.mem_comap, hinv, ← hbinv] using hb
  · rintro ⟨a', ha', rfl⟩
    exact ⟨f a', ha', (hcomm a').symm⟩

/-- Reducing a polynomial `P : A[X]` along `f : A →+* B` and modulo `J : Ideal B` agrees with
reducing `P` modulo `I : Ideal A` and pushing coefficients forward along the induced residue map
`A ⧸ I →+* B ⧸ J`. -/
theorem polynomialMap_quotientMk_eq (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I ≤ J.comap f) (P : A[X]) :
    (P.map f).map (Ideal.Quotient.mk J) =
      (P.map (Ideal.Quotient.mk I)).map (Ideal.quotientMap J f h) := by
  rw [Polynomial.map_map, Polynomial.map_map, Ideal.quotientMap_comp_mk]

/-- Evaluation of the modulo-`J` reduction of `P.map f` at the image of `a : A ⧸ I` equals the
image of the evaluation of the modulo-`I` reduction of `P` at `a`. -/
theorem eval_polynomialMap_quotientMap (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I ≤ J.comap f) (P : A[X]) (a : A ⧸ I) :
    Polynomial.eval (Ideal.quotientMap J f h a) ((P.map f).map (Ideal.Quotient.mk J)) =
      Ideal.quotientMap J f h (Polynomial.eval a (P.map (Ideal.Quotient.mk I))) := by
  rw [polynomialMap_quotientMk_eq f h P, Polynomial.eval_map, ← Polynomial.eval₂_id]
  simpa only [RingHom.comp_id] using
    (Polynomial.hom_eval₂ (P.map (Ideal.Quotient.mk I)) (RingHom.id _)
      (Ideal.quotientMap J f h) a).symm

/-- Canonical residue-ring isomorphism `A ⧸ I₀.comap res ≃+* A₀ ⧸ I₀` induced by a ring
isomorphism `res : A ≃+* A₀`. -/
def quotientEquivComap {A₀ : Type*} [CommRing A₀] (res : A ≃+* A₀) (I₀ : Ideal A₀) :
    A ⧸ I₀.comap (res : A →+* A₀) ≃+* A₀ ⧸ I₀ :=
  Ideal.quotientEquiv (I₀.comap (res : A →+* A₀)) I₀ res
    (Ideal.map_comap_of_surjective (res : A →+* A₀) res.surjective I₀).symm

@[simp]
theorem quotientEquivComap_mk {A₀ : Type*} [CommRing A₀] (res : A ≃+* A₀) (I₀ : Ideal A₀)
    (a : A) :
    quotientEquivComap res I₀ (Ideal.Quotient.mk (I₀.comap (res : A →+* A₀)) a) =
      Ideal.Quotient.mk I₀ (res a) := by
  rw [quotientEquivComap, Ideal.quotientEquiv_mk]

section RingEquivTransfer

variable {A₀ M N : Type*} [CommRing A₀] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A₀ N] (res : A ≃+* A₀) (e : M →ₛₗ[(res : A →+* A₀)] N)

private noncomputable def localizedMapOfRingEquivBase (I₀ : Ideal A₀) [I₀.IsPrime] :
    letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
    M →ₗ[A] LocalizedModule I₀.primeCompl N :=
  letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
  have hsmul (a : A) (y : LocalizedModule I₀.primeCompl N) :
      a • y = res a • y := rfl
  { toFun x := LocalizedModule.mk (e x) 1
    map_add' x y := by
      rw [e.map_add, ← LocalizedModule.mkLinearMap_apply I₀.primeCompl N,
        ← LocalizedModule.mkLinearMap_apply I₀.primeCompl N (e x),
        ← LocalizedModule.mkLinearMap_apply I₀.primeCompl N (e y), map_add]
    map_smul' a x := by
      rw [RingHom.id_apply, e.map_smulₛₗ, RingEquiv.coe_toRingHom, hsmul,
        LocalizedModule.smul'_mk] }

private lemma localizedMapOfRingEquiv_isUnit (I₀ : Ideal A₀) [I₀.IsPrime]
    (s : (I₀.comap (res : A →+* A₀)).primeCompl) :
    letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
    IsUnit (algebraMap A (Module.End A (LocalizedModule I₀.primeCompl N)) s) := by
  let := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
  have hsmul (a : A) (y : LocalizedModule I₀.primeCompl N) :
      a • y = res a • y := rfl
  rw [Module.End.isUnit_iff]
  let t : I₀.primeCompl := ⟨res s, s.property⟩
  refine ⟨fun y₁ y₂ heq ↦ ?_, fun y ↦ ⟨LocalizedModule.divBy t y, ?_⟩⟩
  · dsimp only [Module.algebraMap_end_apply] at heq
    rw [hsmul, hsmul, ← Submonoid.smul_def t, ← Submonoid.smul_def t] at heq
    exact IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap I₀.primeCompl N) t heq
  · induction y using LocalizedModule.induction_on with | h n r =>
    dsimp only [Module.algebraMap_end_apply]
    rw [hsmul, LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk]
    dsimp only
    rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def t n,
      LocalizedModule.mk_cancel_common_right]

/-- Canonical `res`-semilinear map between localizations at `I₀.comap res` and `I₀` induced by
a `res`-semilinear map `e : M →ₛₗ[res] N`. -/
noncomputable def localizedMapOfRingEquiv (I₀ : Ideal A₀) [I₀.IsPrime] :
    LocalizedModule (I₀.comap (res : A →+* A₀)).primeCompl M →ₛₗ[(res : A →+* A₀)]
      LocalizedModule I₀.primeCompl N :=
  letI := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
  { toFun := LocalizedModule.lift (I₀.comap (res : A →+* A₀)).primeCompl
      (localizedMapOfRingEquivBase res e I₀) (localizedMapOfRingEquiv_isUnit (N := N) res I₀)
    map_add' := (LocalizedModule.lift (I₀.comap (res : A →+* A₀)).primeCompl
      (localizedMapOfRingEquivBase res e I₀)
      (localizedMapOfRingEquiv_isUnit (N := N) res I₀)).map_add
    map_smul' a x := (LocalizedModule.lift (I₀.comap (res : A →+* A₀)).primeCompl
      (localizedMapOfRingEquivBase res e I₀)
      (localizedMapOfRingEquiv_isUnit (N := N) res I₀)).map_smul a x }

@[simp]
theorem localizedMapOfRingEquiv_mk (I₀ : Ideal A₀) [I₀.IsPrime] (x : M)
    (s : (I₀.comap (res : A →+* A₀)).primeCompl) :
    localizedMapOfRingEquiv res e I₀ (LocalizedModule.mk x s) =
      LocalizedModule.mk (e x) ⟨res s, s.property⟩ := by
  let t : I₀.primeCompl := ⟨res s, s.property⟩
  have hmul : t • localizedMapOfRingEquiv res e I₀ (LocalizedModule.mk x s) =
      LocalizedModule.mk (e x) 1 := by
    let := Module.compHom (LocalizedModule I₀.primeCompl N) (res : A →+* A₀)
    have hs : localizedMapOfRingEquiv res e I₀ (s.val • LocalizedModule.mk x s) =
        res s • localizedMapOfRingEquiv res e I₀ (LocalizedModule.mk x s) :=
      (localizedMapOfRingEquiv res e I₀).map_smulₛₗ s.val _
    rw [Submonoid.smul_def, ← hs, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
      LocalizedModule.mk_cancel]
    exact LocalizedModule.lift_mk_one (S := (I₀.comap (res : A →+* A₀)).primeCompl)
      (g := localizedMapOfRingEquivBase res e I₀)
      (localizedMapOfRingEquiv_isUnit (N := N) res I₀) x
  rw [show LocalizedModule.mk (e x) (1 : I₀.primeCompl) = t • LocalizedModule.mk (e x) t by
    rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def t,
      LocalizedModule.mk_cancel]] at hmul
  exact IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap I₀.primeCompl N) t hmul

/-- When `e : M →ₛₗ[res] N` is bijective, `TauCeti.localizedMapOfRingEquiv res e I₀` is a
bijective `res`-semilinear map. -/
theorem localizedMapOfRingEquiv_bijective (I₀ : Ideal A₀) [I₀.IsPrime]
    (he : Function.Bijective e) :
    Function.Bijective (localizedMapOfRingEquiv res e I₀) := by
  constructor
  · intro z₁ z₂ h
    induction z₁ using LocalizedModule.induction_on with | h m₁ s₁ =>
    induction z₂ using LocalizedModule.induction_on with | h m₂ s₂ =>
    rw [localizedMapOfRingEquiv_mk, localizedMapOfRingEquiv_mk, LocalizedModule.mk_eq] at h
    obtain ⟨⟨c₀, hc₀⟩, hc⟩ := h
    have hcmem : res.symm c₀ ∈ (I₀.comap (res : A →+* A₀)).primeCompl := fun hmem ↦
      hc₀ (by simpa [Ideal.mem_comap] using hmem)
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨res.symm c₀, hcmem⟩, he.1 ?_⟩
    simp only [Submonoid.smul_def] at hc
    rw [Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
      e.map_smulₛₗ, e.map_smulₛₗ, e.map_smulₛₗ, e.map_smulₛₗ]
    change res (res.symm c₀) • res s₂ • e m₁ = res (res.symm c₀) • res s₁ • e m₂
    rw [res.apply_symm_apply]
    exact hc
  · intro w
    induction w using LocalizedModule.induction_on with | h n r =>
    obtain ⟨m, rfl⟩ := he.2 n
    have hsmem : res.symm r ∈ (I₀.comap (res : A →+* A₀)).primeCompl := fun hmem ↦
      r.property (by simpa [Ideal.mem_comap] using hmem)
    refine ⟨LocalizedModule.mk m ⟨res.symm r, hsmem⟩, ?_⟩
    rw [localizedMapOfRingEquiv_mk]
    congr 1
    exact Subtype.ext (res.apply_symm_apply r)

/-- Transfer of subsingleton localization along a bijective `res`-semilinear map. -/
theorem subsingleton_localizedModule_iff_of_ringEquiv (I₀ : Ideal A₀) [I₀.IsPrime]
    (he : Function.Bijective e) :
    Subsingleton (LocalizedModule (I₀.comap (res : A →+* A₀)).primeCompl M) ↔
      Subsingleton (LocalizedModule I₀.primeCompl N) :=
  (Equiv.ofBijective _ (localizedMapOfRingEquiv_bijective res e I₀ he)).subsingleton_congr

/-- Transfer of nontrivial localization along a bijective `res`-semilinear map. -/
theorem nontrivial_localizedModule_iff_of_ringEquiv (I₀ : Ideal A₀) [I₀.IsPrime]
    (he : Function.Bijective e) :
    Nontrivial (LocalizedModule (I₀.comap (res : A →+* A₀)).primeCompl M) ↔
      Nontrivial (LocalizedModule I₀.primeCompl N) :=
  (Equiv.ofBijective _ (localizedMapOfRingEquiv_bijective res e I₀ he)).nontrivial_congr

end RingEquivTransfer

end CompatibilityAndTransfer

end TauCeti
