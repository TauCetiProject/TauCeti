/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Support
public import TauCeti.Algebra.Module.LocalizedModule.AtMaximal

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Locally finite modules and localization along an algebra map

A module `M` over a semiring `R` is *locally finite* (`TauCeti.IsLocallyFinite R M`) if every
cyclic submodule `R ∙ x` is finite as a set, equivalently if `M` is the union of its finite
submodules. Over a commutative ring `R`, this is also equivalent to `R ⧸ (R ∙ x).annihilator`
being finite for every `x ∈ M`. In contrast, `TauCeti.IsLocallyFiniteModule k A M` asks for cyclic
`A`-submodules to be finitely generated over a base ring `k` rather than finite as sets.

This class is closed under submodules, quotients, binary products, finite products, arbitrary
direct sums, directed limits, and restriction of scalars. For a locally finite module `M` over a
commutative ring `B`, every prime `P` in `Module.support B M` is maximal with finite residue field,
and if `B` is an algebra over a commutative ring `A`, then `P.asIdeal.under A` is also maximal
because `A ⧸ (P.asIdeal.under A)` embeds into the finite field `B ⧸ P.asIdeal`. Combining this
with `LocalizedModule.atPrimeEquivDirectSumOver`, the localization of `M` at any prime ideal `𝔭` of
`A` decomposes as the direct sum of its localizations at the maximal ideals of `B` lying over `𝔭`
in the support of `M`.

We also record two general finiteness facts for module supports in namespace `Module`: a finite
`R`-module with Artinian quotient `R ⧸ Module.annihilator R M` has finite support, and in
particular every module that is finite as a set has finite support.

## Main definitions and results

* `Module.finite_support_of_isArtinianRing_quotient_annihilator`,
  `Module.finite_support_of_finite`: finiteness of `Module.support R M`.
* `TauCeti.IsLocallyFinite`: the mixin predicate asserting that every cyclic submodule is finite
  as a set.
* `TauCeti.isLocallyFinite_iff_exists_finite_submodule`,
  `TauCeti.isLocallyFinite_iff_biUnion_finite_submodule`,
  `TauCeti.isLocallyFinite_iff_finite_quotient_annihilator`: characterizations of locally finite
  modules.
* Closure properties and instances for `TauCeti.IsLocallyFinite`: finite modules, submodules,
  quotients, products, direct sums, directed limits, scalar restriction, injective preimages, and
  surjective images.
* `TauCeti.IsLocallyFinite.finite_quotient_of_mem_support`,
  `TauCeti.IsLocallyFinite.isMaximal_of_mem_support`,
  `TauCeti.IsLocallyFinite.isMaximal_under_of_mem_support`: residue fields and contractions at
  primes in the support.
* `TauCeti.IsLocallyFinite.atPrimeEquivDirectSumOver`,
  `TauCeti.IsLocallyFinite.atPrimeEquivDirectSumOver_mk`,
  `TauCeti.IsLocallyFinite.subsingleton_atPrime_iff_forall_over`,
  `TauCeti.IsLocallyFinite.nontrivial_atPrime_iff_exists_over`: localization of a locally finite
  `B`-module at a prime ideal of `A` along `A →+* B`.

## References

* [The Stacks Project, Lemma 10.53.6 (Tag 00JB)](https://stacks.math.columbia.edu/tag/00JB).
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, §2.8, proof of Theorem 1.1.
-/

public section

open DirectSum Submodule

namespace Module

/-- A finitely generated `R`-module whose annihilator quotient `R ⧸ Module.annihilator R M` is
Artinian has finite support in `PrimeSpectrum R`. -/
theorem finite_support_of_isArtinianRing_quotient_annihilator {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsArtinianRing (R ⧸ Module.annihilator R M)] :
    (Module.support R M).Finite := by
  rw [Module.support_eq_zeroLocus,
    show (Module.annihilator R M : Set R) =
      (RingHom.ker (Ideal.Quotient.mk (Module.annihilator R M)) : Set R) by rw [Ideal.mk_ker],
    ← range_comap_of_surjective _ (Ideal.Quotient.mk (Module.annihilator R M))
      Ideal.Quotient.mk_surjective]
  exact Set.finite_range _

/-- An `R`-module that is finite as a set has finite support in `PrimeSpectrum R`. -/
theorem finite_support_of_finite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite M] : (Module.support R M).Finite := by
  let I := Module.annihilator R M
  let φ : R →ₗ[R] (M → M) :=
    { toFun := fun r m ↦ r • m
      map_add' := fun r s ↦ funext fun m ↦ add_smul r s m
      map_smul' := fun r s ↦ funext fun m ↦ mul_smul r s m }
  have hker : LinearMap.ker φ = I := by
    ext r
    simp [φ, I, Module.mem_annihilator, funext_iff]
  have hinj : Function.Injective (I.liftQ φ (le_of_eq hker.symm)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
    exact hker.symm
  have : _root_.Finite (R ⧸ I) := _root_.Finite.of_injective _ hinj
  have : IsArtinianRing (R ⧸ I) := isArtinian_of_finite
  have : Module.Finite R M := Module.Finite.of_finite
  exact finite_support_of_isArtinianRing_quotient_annihilator

end Module

namespace TauCeti

/-- A module `M` over a semiring `R` is locally finite if every cyclic submodule `R ∙ x` is finite
as a set; equivalently, `M` is the union of its finite submodules. -/
class IsLocallyFinite (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every cyclic submodule of a locally finite module is finite as a set. -/
  finite_span_singleton : ∀ x : M, Finite (R ∙ x)

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Unfolding characterization of `TauCeti.IsLocallyFinite`. -/
theorem isLocallyFinite_iff_finite_span_singleton :
    IsLocallyFinite R M ↔ ∀ x : M, Finite (R ∙ x) :=
  ⟨fun h ↦ h.finite_span_singleton, fun h ↦ ⟨h⟩⟩

/-- A module is locally finite if and only if every element belongs to a finite submodule. -/
theorem isLocallyFinite_iff_exists_finite_submodule :
    IsLocallyFinite R M ↔
      ∀ x : M, ∃ S : Submodule R M, Set.Finite (S : Set M) ∧ x ∈ S := by
  constructor
  · intro h x
    have := h.finite_span_singleton x
    exact ⟨R ∙ x, Set.toFinite (R ∙ x : Set M), Submodule.mem_span_singleton_self x⟩
  · intro h
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨S, hS, hx⟩ := h x
    exact (hS.subset (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))).to_subtype

/-- A module is locally finite if and only if it is the union of its finite submodules. -/
theorem isLocallyFinite_iff_biUnion_finite_submodule :
    IsLocallyFinite R M ↔
      (⋃ (S : Submodule R M) (_ : Set.Finite (S : Set M)), (S : Set M)) = Set.univ := by
  rw [isLocallyFinite_iff_exists_finite_submodule, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

namespace IsLocallyFinite

/-- Every module that is finite as a set is locally finite. -/
instance of_finite [Finite M] : IsLocallyFinite R M where
  finite_span_singleton _ := inferInstance

/-- If every element of `M` lies in the image of some locally finite `R`-module under an
`R`-linear map, then `M` is locally finite. -/
theorem of_forall_exists_mem_range {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, IsLocallyFinite R (F i)]
    (f : ∀ i, F i →ₗ[R] M) (h : ∀ x : M, ∃ i y, f i y = x) :
    IsLocallyFinite R M where
  finite_span_singleton x := by
    obtain ⟨i, y, rfl⟩ := h x
    have := IsLocallyFinite.finite_span_singleton (R := R) y
    have hmap : Submodule.map (f i) (R ∙ y) = R ∙ f i y := by
      rw [Submodule.map_span, Set.image_singleton]
    have hfin : Set.Finite (f i '' (R ∙ y : Set (F i))) :=
      (Set.toFinite (R ∙ y : Set (F i))).image (f i)
    rw [← Submodule.map_coe, hmap] at hfin
    exact hfin.to_subtype

/-- A surjective `R`-linear image of a locally finite module is locally finite. -/
theorem of_surjective [IsLocallyFinite R M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsLocallyFinite R N :=
  of_forall_exists_mem_range (fun _ : Unit ↦ f) fun y ↦
    let ⟨x, hx⟩ := hf y
    ⟨(), x, hx⟩

/-- A module admitting an injective `R`-linear map into a locally finite module is locally
finite. -/
theorem of_injective [IsLocallyFinite R N] (f : M →ₗ[R] N)
    (hf : Function.Injective f) : IsLocallyFinite R M where
  finite_span_singleton x := by
    have := IsLocallyFinite.finite_span_singleton (R := R) (f x)
    refine Finite.of_injective (fun z : R ∙ x ↦
      (⟨f z.val, ?_⟩ : R ∙ f x)) ?_
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp z.property
      exact Submodule.mem_span_singleton.mpr ⟨r, by rw [← map_smul, hr]⟩
    · intro z₁ z₂ h
      exact Subtype.ext (hf (congrArg Subtype.val h))

/-- Restricting scalars preserves local finiteness. -/
theorem restrictScalars {A : Type*} [Semiring A] [SMul A R] [Module A M]
    [IsScalarTower A R M] [IsLocallyFinite R M] :
    IsLocallyFinite A M := by
  rw [isLocallyFinite_iff_exists_finite_submodule]
  intro x
  have := IsLocallyFinite.finite_span_singleton (R := R) x
  exact ⟨(R ∙ x).restrictScalars A, Set.toFinite (R ∙ x : Set M),
    Submodule.mem_span_singleton_self x⟩

/-- Every submodule of a locally finite module is locally finite. -/
instance submodule [IsLocallyFinite R M] (S : Submodule R M) :
    IsLocallyFinite R S :=
  of_injective S.subtype Subtype.val_injective

/-- The product of two locally finite modules is locally finite. -/
instance prod [IsLocallyFinite R M] [IsLocallyFinite R N] :
    IsLocallyFinite R (M × N) := by
  rw [isLocallyFinite_iff_exists_finite_submodule]
  intro ⟨x, y⟩
  have := IsLocallyFinite.finite_span_singleton (R := R) x
  have := IsLocallyFinite.finite_span_singleton (R := R) y
  refine ⟨(R ∙ x).prod (R ∙ y), ?_, Submodule.mem_span_singleton_self x,
    Submodule.mem_span_singleton_self y⟩
  exact (Set.toFinite (R ∙ x : Set M)).prod (Set.toFinite (R ∙ y : Set N))

/-- A finite product of locally finite modules is locally finite. -/
instance pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, IsLocallyFinite R (F i)] :
    IsLocallyFinite R (∀ i, F i) := by
  rw [isLocallyFinite_iff_exists_finite_submodule]
  intro x
  have hfin (i : ι) : Finite (R ∙ x i) := IsLocallyFinite.finite_span_singleton (x i)
  refine ⟨Submodule.pi Set.univ fun i ↦ R ∙ x i, ?_, fun i _ ↦ Submodule.mem_span_singleton_self _⟩
  exact Set.Finite.pi fun i ↦ Set.toFinite (R ∙ x i : Set (F i))

/-- An arbitrary direct sum of locally finite modules is locally finite. -/
instance directSum {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, IsLocallyFinite R (F i)] :
    IsLocallyFinite R (⨁ i, F i) := by
  classical
  rw [isLocallyFinite_iff_exists_finite_submodule]
  intro x
  have hfin_sup : Set.Finite ((⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i) :
      Submodule R (⨁ i, F i)) : Set (⨁ i, F i)) := by
    refine x.support.induction_on (by simp) fun i s _ ih ↦ ?_
    rw [Finset.iSup_insert]
    have := IsLocallyFinite.finite_span_singleton (R := R) (x i)
    have h1 : Set.Finite (((R ∙ x i).map (DirectSum.lof R ι F i) : Submodule R (⨁ i, F i)) :
        Set (⨁ i, F i)) := (Set.toFinite _).image (DirectSum.lof R ι F i)
    have hadd : Set.Finite ((fun p : (⨁ i, F i) × (⨁ i, F i) ↦ p.1 + p.2) ''
        (((R ∙ x i).map (DirectSum.lof R ι F i) : Set (⨁ i, F i)) ×ˢ
          ((⨆ j ∈ s, (R ∙ x j).map (DirectSum.lof R ι F j) : Submodule R (⨁ i, F i)) :
            Set (⨁ i, F i)))) := (h1.prod ih).image _
    refine hadd.subset fun z hz ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  refine ⟨⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i), hfin_sup, ?_⟩
  have hmem : (∑ i ∈ x.support, DirectSum.lof R ι F i (x i)) ∈
      ⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i) :=
    Submodule.sum_mem _ fun i hi ↦
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        ⟨x i, Submodule.mem_span_singleton_self _, rfl⟩)
  have hx : x = ∑ i ∈ x.support, DirectSum.lof R ι F i (x i) := (DFinsupp.sum_single (f := x)).symm
  exact Eq.mpr (congrArg (· ∈ ⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i)) hx) hmem

/-- A directed limit of locally finite modules is locally finite. -/
instance directLimit {ι : Type*} [Preorder ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] [∀ i, IsLocallyFinite R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) :
    IsLocallyFinite R (Module.DirectLimit G f) := by
  let q : (⨁ i, G i) →ₗ[R] Module.DirectLimit G f :=
    { toFun := AddCon.mk' (Module.DirectLimit.moduleCon f).toAddCon
      map_add' := fun x y ↦ map_add (AddCon.mk' _) x y
      map_smul' := fun _ _ ↦ rfl }
  exact of_surjective q fun y ↦ AddCon.mk'_surjective y

/-- Every cyclic submodule of a locally finite module is Artinian. -/
theorem isArtinian_span_singleton [IsLocallyFinite R M] (x : M) :
    IsArtinian R (R ∙ x) :=
  have := IsLocallyFinite.finite_span_singleton (R := R) x
  isArtinian_of_finite

end IsLocallyFinite

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every quotient of a locally finite module is locally finite. -/
instance IsLocallyFinite.quotient [IsLocallyFinite R M] (S : Submodule R M) :
    IsLocallyFinite R (M ⧸ S) :=
  IsLocallyFinite.of_surjective S.mkQ S.mkQ_surjective

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring, a module is locally finite if and only if the quotient by the
annihilator of every element is finite. -/
theorem isLocallyFinite_iff_finite_quotient_annihilator :
    IsLocallyFinite R M ↔ ∀ x : M, Finite (R ⧸ (R ∙ x).annihilator) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · have := h.finite_span_singleton x
    let e : (R ⧸ (R ∙ x).annihilator) ≃ₗ[R] (R ∙ x) :=
      (Submodule.quotEquivOfEq _ _ (Submodule.annihilator_span_singleton x)) ≪≫ₗ
        (LinearMap.toSpanSingleton R M x).quotKerEquivRange ≪≫ₗ
        LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton x)
    exact Finite.of_equiv _ e.symm.toEquiv
  · have := h x
    let e : (R ⧸ (R ∙ x).annihilator) ≃ₗ[R] (R ∙ x) :=
      (Submodule.quotEquivOfEq _ _ (Submodule.annihilator_span_singleton x)) ≪≫ₗ
        (LinearMap.toSpanSingleton R M x).quotKerEquivRange ≪≫ₗ
        LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton x)
    exact Finite.of_equiv _ e.toEquiv

namespace IsLocallyFinite

/-- Every prime ideal in the support of a locally finite module has finite residue quotient. -/
theorem finite_quotient_of_mem_support [IsLocallyFinite R M]
    {P : PrimeSpectrum R} (hP : P ∈ Module.support R M) : Finite (R ⧸ P.asIdeal) := by
  obtain ⟨x, hx⟩ := (Module.mem_support_iff_exists_annihilator (R := R) (M := M)).mp hP
  have := isLocallyFinite_iff_finite_quotient_annihilator.mp ‹_› x
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hx)

/-- Every prime ideal in the support of a locally finite module is maximal. -/
theorem isMaximal_of_mem_support [IsLocallyFinite R M]
    {P : PrimeSpectrum R} (hP : P ∈ Module.support R M) : P.asIdeal.IsMaximal := by
  have := finite_quotient_of_mem_support hP
  have : IsDomain (R ⧸ P.asIdeal) := Ideal.Quotient.isDomain P.asIdeal
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R ⧸ P.asIdeal))

/-- If `M` is a locally finite `B`-module and `B` is an `A`-algebra, then every prime ideal in
`Module.support B M` contracts to a maximal ideal of `A`. -/
theorem isMaximal_under_of_mem_support {A : Type*} [CommRing A] [Algebra A R]
    [IsLocallyFinite R M] {P : PrimeSpectrum R} (hP : P ∈ Module.support R M) :
    (P.asIdeal.under A).IsMaximal := by
  have := finite_quotient_of_mem_support hP
  have : Finite (A ⧸ P.asIdeal.under A) :=
    Finite.of_injective _ (Ideal.quotientMap_injective (I := P.asIdeal) (f := algebraMap A R))
  have : IsDomain (A ⧸ P.asIdeal.under A) := Ideal.Quotient.isDomain (P.asIdeal.under A)
  exact Ideal.Quotient.maximal_of_isField _
    (Finite.isField_of_domain (A ⧸ P.asIdeal.under A))

end IsLocallyFinite

end CommRing

section OverAlgebra

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [IsLocallyFinite B M]

namespace IsLocallyFinite

/-- Localization of a locally finite `B`-module `M` at a prime ideal `𝔭` of `A` decomposes as the
direct sum of its localizations at the maximal ideals of `B` lying over `𝔭` in its support. -/
noncomputable def atPrimeEquivDirectSumOver (𝔭 : Ideal A) [𝔭.IsPrime] :
    LocalizedModule.AtPrime 𝔭 M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  LocalizedModule.atPrimeEquivDirectSumOver
    (isArtinian_span_singleton (R := B) (M := M))
    (fun 𝔐 hnt ↦ isMaximal_under_of_mem_support (R := B) (M := M)
      (P := ⟨𝔐.asIdeal, 𝔐.isMaximal.isPrime⟩) hnt)
    𝔭

@[simp]
theorem atPrimeEquivDirectSumOver_mk (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) (s : 𝔭.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    atPrimeEquivDirectSumOver (A := A) (B := B) (M := M) 𝔭 (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x
        ⟨algebraMap A B s, fun hm ↦ s.property
          (Eq.mp (congrArg (fun I : Ideal A ↦ (s : A) ∈ I) 𝔐.property.1)
            ((Ideal.mem_under A 𝔐.val.asIdeal).mpr hm))⟩ :=
  LocalizedModule.atPrimeEquivDirectSumOver_mk
    (isArtinian_span_singleton (R := B) (M := M))
    (fun 𝔐 hnt ↦ isMaximal_under_of_mem_support (R := B) (M := M)
      (P := ⟨𝔐.asIdeal, 𝔐.isMaximal.isPrime⟩) hnt)
    𝔭 x s 𝔐

/-- For a locally finite `B`-module `M`, the localization at a prime ideal `𝔭` of `A` vanishes if
and only if the localization vanishes at every maximal ideal of `B` lying over `𝔭`. -/
theorem subsingleton_atPrime_iff_forall_over (𝔭 : Ideal A) [𝔭.IsPrime] :
    Subsingleton (LocalizedModule.AtPrime 𝔭 M) ↔
      ∀ (𝔐 : Ideal B) [𝔐.IsMaximal], 𝔐.under A = 𝔭 →
        Subsingleton (LocalizedModule.AtPrime 𝔐 M) :=
  LocalizedModule.subsingleton_atPrime_iff_forall_over
    (isArtinian_span_singleton (R := B) (M := M))
    (fun 𝔐 hnt ↦ isMaximal_under_of_mem_support (R := B) (M := M)
      (P := ⟨𝔐.asIdeal, 𝔐.isMaximal.isPrime⟩) hnt)
    𝔭

/-- For a locally finite `B`-module `M`, the localization at a prime ideal `𝔭` of `A` is nontrivial
if and only if the localization is nontrivial at some maximal ideal of `B` lying over `𝔭`. -/
theorem nontrivial_atPrime_iff_exists_over (𝔭 : Ideal A) [𝔭.IsPrime] :
    Nontrivial (LocalizedModule.AtPrime 𝔭 M) ↔
      ∃ (𝔐 : Ideal B) (_ : 𝔐.IsMaximal), 𝔐.under A = 𝔭 ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) :=
  LocalizedModule.nontrivial_atPrime_iff_exists_over
    (isArtinian_span_singleton (R := B) (M := M))
    (fun 𝔐 hnt ↦ isMaximal_under_of_mem_support (R := B) (M := M)
      (P := ⟨𝔐.asIdeal, 𝔐.isMaximal.isPrime⟩) hnt)
    𝔭

end IsLocallyFinite

end OverAlgebra

end TauCeti
