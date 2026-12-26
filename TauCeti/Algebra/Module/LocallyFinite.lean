/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Support
public import TauCeti.Algebra.Module.LocalizedModule.AtMaximal

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Colimit.Module.Range
import TauCeti.Algebra.DirectSum.Module
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Support.Basic

/-!
# Locally finite modules and localization along an algebra map

A module `M` over a semiring `R` is *locally finite* (`TauCeti.Module.IsLocallyFinite R M`) if every
cyclic submodule `R ∙ x` is finite as a set, equivalently if every finitely generated submodule is
finite as a set, or if `M` is the union of its finite submodules. Over a commutative ring `R`, this
is also equivalent to `R ⧸ (R ∙ x).annihilator` being finite for every `x ∈ M`. In contrast,
`TauCeti.IsLocallyFiniteModule k A M` asks for cyclic `A`-submodules to be finitely generated over a
base ring `k` rather than finite as sets.

This class is closed under submodules, quotients, binary products, finite products, arbitrary
direct sums, directed limits, and restriction of scalars. For a locally finite module `M` over a
commutative ring `B`, every prime `P` in `Module.support B M` is maximal with finite residue field,
and if `B` is an algebra over a commutative ring `A`, then `P.asIdeal.under A` is also maximal
because `A ⧸ (P.asIdeal.under A)` embeds into the finite field `B ⧸ P.asIdeal`. Combining this
with `LocalizedModule.atPrimeEquivDirectSumOver`, the localization of `M` at any prime ideal `𝔭` of
`A` decomposes as the direct sum of its localizations at the maximal ideals of `B` lying over `𝔭`
in the support of `M`.

## Main definitions and results

* `TauCeti.Module.IsLocallyFinite`: the mixin predicate asserting that every cyclic submodule is
  finite as a set.
* `TauCeti.Module.isLocallyFinite_iff_finite_span_singleton`,
  `TauCeti.Module.isLocallyFinite_iff_forall_fg`,
  `TauCeti.Module.isLocallyFinite_iff_exists_finite_submodule`,
  `TauCeti.Module.isLocallyFinite_iff_biUnion_finite_submodule_eq_univ`,
  `TauCeti.Module.isLocallyFinite_iff_finite_quotient_annihilator`: characterizations of locally
  finite modules.
* `TauCeti.Module.IsLocallyFinite.finite`: a finitely generated locally finite module is finite as
  a set.
* Closure properties and instances for `TauCeti.Module.IsLocallyFinite`: finite modules, submodules,
  quotients, products, direct sums, directed limits, scalar restriction, injective preimages, and
  surjective images.
* `TauCeti.Module.IsLocallyFinite.finite_quotient_of_mem_support`,
  `TauCeti.Module.IsLocallyFinite.isMaximal_of_mem_support`,
  `TauCeti.Module.IsLocallyFinite.isMaximal_under_of_mem_support`,
  `TauCeti.Module.IsLocallyFinite.under_eq_of_nontrivial_of_le`: residue fields and contractions
  at primes in the support.
* `TauCeti.Module.IsLocallyFinite.isLocalizedModule_toDirectSumAtMaximalOver`,
  `TauCeti.Module.IsLocallyFinite.atPrimeEquivDirectSumOver`,
  `TauCeti.Module.IsLocallyFinite.atPrimeEquivDirectSumOver_mk_one`,
  `TauCeti.Module.IsLocallyFinite.atPrimeEquivDirectSumOver_symm_toDirectSumAtMaximalOver`,
  `TauCeti.Module.IsLocallyFinite.atPrimeEquivDirectSumOver_mk_apply`,
  `TauCeti.Module.IsLocallyFinite.subsingleton_atPrime_iff_forall_over`,
  `TauCeti.Module.IsLocallyFinite.nontrivial_atPrime_iff_exists_over`: localization of a locally
  finite `B`-module at a prime ideal of `A` along `A →+* B`.

## References

* [The Stacks Project, Lemma 10.53.5 (Tag 00JA)](https://stacks.math.columbia.edu/tag/00JA).
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, §2.8, proof of Theorem 1.1.
-/

public section

open DirectSum Submodule

namespace TauCeti

/-- A module `M` over a semiring `R` is locally finite if every cyclic submodule `R ∙ x` is finite
as a set; equivalently, every finitely generated submodule is finite, or `M` is the union of its
finite submodules. -/
class Module.IsLocallyFinite (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every cyclic submodule of a locally finite module is finite as a set. -/
  finite_span_singleton : ∀ x : M, Finite (R ∙ x)

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Unfolding characterization of `TauCeti.Module.IsLocallyFinite`. -/
theorem Module.isLocallyFinite_iff_finite_span_singleton :
    Module.IsLocallyFinite R M ↔ ∀ x : M, Finite (R ∙ x) :=
  ⟨fun h ↦ h.finite_span_singleton, fun h ↦ ⟨h⟩⟩

/-- A module is locally finite if and only if every finitely generated submodule is finite as a
set. -/
theorem Module.isLocallyFinite_iff_forall_fg :
    Module.IsLocallyFinite R M ↔ ∀ S : Submodule R M, S.FG → Finite S := by
  constructor
  · intro h S hS
    obtain ⟨s, rfl⟩ := hS
    have hfin : Set.Finite ((Submodule.span R (s : Set M) : Submodule R M) : Set M) := by
      rw [Submodule.span_eq_iSup_of_singleton_spans]
      exact Submodule.finite_coe_biSup s.finite_toSet (fun a ↦ R ∙ a) fun a _ ↦
        have := h.finite_span_singleton a
        Set.toFinite (R ∙ a : Set M)
    exact hfin.to_subtype
  · intro h
    exact ⟨fun x ↦ h (R ∙ x) (Submodule.fg_span_singleton x)⟩

/-- A module is locally finite if and only if every element belongs to a finite submodule. -/
theorem Module.isLocallyFinite_iff_exists_finite_submodule :
    Module.IsLocallyFinite R M ↔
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
theorem Module.isLocallyFinite_iff_biUnion_finite_submodule_eq_univ :
    Module.IsLocallyFinite R M ↔
      (⋃ (S : Submodule R M) (_ : Set.Finite (S : Set M)), (S : Set M)) = Set.univ := by
  rw [Module.isLocallyFinite_iff_exists_finite_submodule, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

namespace Module.IsLocallyFinite

/-- Every module that is finite as a set is locally finite. -/
instance of_finite [Finite M] : Module.IsLocallyFinite R M where
  finite_span_singleton _ := inferInstance

variable (R) in
/-- A finitely generated locally finite module is finite as a set. -/
theorem finite [Module.IsLocallyFinite R M] [_root_.Module.Finite R M] : Finite M := by
  have := (Module.isLocallyFinite_iff_forall_fg (R := R) (M := M)).mp ‹_› ⊤
    _root_.Module.Finite.fg_top
  exact Finite.of_equiv (⊤ : Submodule R M) Submodule.topEquiv.toEquiv

/-- A surjective `R`-linear image of a locally finite module is locally finite. -/
theorem of_surjective [Module.IsLocallyFinite R M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : Module.IsLocallyFinite R N where
  finite_span_singleton y := by
    obtain ⟨x, rfl⟩ := hf y
    have := Module.IsLocallyFinite.finite_span_singleton (R := R) x
    have hmap : Submodule.map f (R ∙ x) = R ∙ f x := by
      rw [Submodule.map_span, Set.image_singleton]
    have hfin : Set.Finite (f '' (R ∙ x : Set M)) := (Set.toFinite (R ∙ x : Set M)).image f
    rw [← Submodule.map_coe, hmap] at hfin
    exact hfin.to_subtype

/-- A module admitting an injective `R`-linear map into a locally finite module is locally
finite. -/
theorem of_injective [Module.IsLocallyFinite R N] (f : M →ₗ[R] N)
    (hf : Function.Injective f) : Module.IsLocallyFinite R M where
  finite_span_singleton x := by
    have := Module.IsLocallyFinite.finite_span_singleton (R := R) (f x)
    refine Finite.of_injective (fun z : R ∙ x ↦
      (⟨f z.val, ?_⟩ : R ∙ f x)) ?_
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp z.property
      exact Submodule.mem_span_singleton.mpr ⟨r, by rw [← map_smul, hr]⟩
    · intro z₁ z₂ h
      exact Subtype.ext (hf (congrArg Subtype.val h))

variable (R) in
/-- Restricting scalars preserves local finiteness. -/
theorem restrictScalars {A : Type*} [Semiring A] [SMul A R] [Module A M]
    [IsScalarTower A R M] [Module.IsLocallyFinite R M] :
    Module.IsLocallyFinite A M := by
  rw [Module.isLocallyFinite_iff_exists_finite_submodule]
  intro x
  have := Module.IsLocallyFinite.finite_span_singleton (R := R) x
  exact ⟨(R ∙ x).restrictScalars A, Set.toFinite (R ∙ x : Set M),
    Submodule.mem_span_singleton_self x⟩

/-- Every submodule of a locally finite module is locally finite. -/
instance submodule [Module.IsLocallyFinite R M] (S : Submodule R M) :
    Module.IsLocallyFinite R S :=
  of_injective S.subtype Subtype.val_injective

/-- The product of two locally finite modules is locally finite. -/
instance prod [Module.IsLocallyFinite R M] [Module.IsLocallyFinite R N] :
    Module.IsLocallyFinite R (M × N) := by
  rw [Module.isLocallyFinite_iff_exists_finite_submodule]
  intro ⟨x, y⟩
  have := Module.IsLocallyFinite.finite_span_singleton (R := R) x
  have := Module.IsLocallyFinite.finite_span_singleton (R := R) y
  refine ⟨(R ∙ x).prod (R ∙ y), ?_, Submodule.mem_span_singleton_self x,
    Submodule.mem_span_singleton_self y⟩
  exact (Set.toFinite (R ∙ x : Set M)).prod (Set.toFinite (R ∙ y : Set N))

/-- A finite product of locally finite modules is locally finite. -/
instance pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, Module.IsLocallyFinite R (F i)] :
    Module.IsLocallyFinite R (∀ i, F i) := by
  rw [Module.isLocallyFinite_iff_exists_finite_submodule]
  intro x
  have hfin (i : ι) : Finite (R ∙ x i) := Module.IsLocallyFinite.finite_span_singleton (x i)
  refine ⟨Submodule.pi Set.univ fun i ↦ R ∙ x i, ?_, fun i _ ↦ Submodule.mem_span_singleton_self _⟩
  exact Set.Finite.pi fun i ↦ Set.toFinite (R ∙ x i : Set (F i))

/-- An arbitrary direct sum of locally finite modules is locally finite. -/
instance directSum {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, Module.IsLocallyFinite R (F i)] :
    Module.IsLocallyFinite R (⨁ i, F i) := by
  classical
  rw [Module.isLocallyFinite_iff_exists_finite_submodule]
  intro x
  have hfin_sup : Set.Finite ((⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i) :
      Submodule R (⨁ i, F i)) : Set (⨁ i, F i)) :=
    Submodule.finite_coe_biSup x.support.finite_toSet
      (fun i ↦ (R ∙ x i).map (DirectSum.lof R ι F i)) fun i _ ↦
      have := Module.IsLocallyFinite.finite_span_singleton (R := R) (x i)
      (Set.toFinite (R ∙ x i : Set (F i))).image (DirectSum.lof R ι F i)
  refine ⟨⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i), hfin_sup, ?_⟩
  have hmem : (∑ i ∈ x.support, DirectSum.of F i (x i)) ∈
      ⨆ i ∈ x.support, (R ∙ x i).map (DirectSum.lof R ι F i) :=
    Submodule.sum_mem _ fun i hi ↦
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        ⟨x i, Submodule.mem_span_singleton_self _, DirectSum.lof_eq_of R ι F i (x i)⟩)
  rwa [DirectSum.sum_support_of x] at hmem

/-- If the ranges of a family of `R`-linear maps from locally finite modules span `M`, then `M`
is locally finite. -/
theorem of_iSup_range_eq_top {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, Module.IsLocallyFinite R (F i)]
    (f : ∀ i, F i →ₗ[R] M) (h : ⨆ i, LinearMap.range (f i) = ⊤) :
    Module.IsLocallyFinite R M := by
  classical
  exact of_surjective (DirectSum.toModule R ι M f)
    (LinearMap.range_eq_top.mp ((DirectSum.range_toModule f).trans h))

/-- If a family of locally finite submodules spans `M`, then `M` is locally finite. -/
theorem of_iSup_eq_top {ι : Type*} (S : ι → Submodule R M) [∀ i, Module.IsLocallyFinite R (S i)]
    (h : ⨆ i, S i = ⊤) : Module.IsLocallyFinite R M :=
  of_iSup_range_eq_top (fun i ↦ (S i).subtype) (by simpa [Submodule.range_subtype] using h)

/-- If every element of `M` lies in the image of some locally finite `R`-module under an
`R`-linear map, then `M` is locally finite. -/
theorem of_forall_exists_mem_range {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] [∀ i, Module.IsLocallyFinite R (F i)]
    (f : ∀ i, F i →ₗ[R] M) (h : ∀ x : M, ∃ i y, f i y = x) :
    Module.IsLocallyFinite R M :=
  of_iSup_range_eq_top f <| eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨i, y, rfl⟩ := h x
    exact Submodule.mem_iSup_of_mem i ⟨y, rfl⟩

/-- A directed limit of locally finite modules is locally finite. -/
instance directLimit {ι : Type*} [Preorder ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] [∀ i, Module.IsLocallyFinite R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) :
    Module.IsLocallyFinite R (_root_.Module.DirectLimit G f) := by
  refine of_iSup_range_eq_top (_root_.Module.DirectLimit.of R ι G f) ?_
  rw [← _root_.Module.DirectLimit.range_lift_eq_iSup (_root_.Module.DirectLimit.of R ι G f)
    (fun _ _ _ _ ↦ _root_.Module.DirectLimit.of_f), _root_.Module.DirectLimit.lift_of',
    LinearMap.range_id]

/-- Every cyclic submodule of a locally finite module is Artinian. -/
theorem isArtinian_span_singleton [Module.IsLocallyFinite R M] (x : M) :
    IsArtinian R (R ∙ x) :=
  have := Module.IsLocallyFinite.finite_span_singleton (R := R) x
  isArtinian_of_finite

end Module.IsLocallyFinite

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every quotient of a locally finite module is locally finite. -/
instance Module.IsLocallyFinite.quotient [Module.IsLocallyFinite R M] (S : Submodule R M) :
    Module.IsLocallyFinite R (M ⧸ S) :=
  Module.IsLocallyFinite.of_surjective S.mkQ S.mkQ_surjective

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring, a module is locally finite if and only if the quotient by the
annihilator of every element is finite. -/
theorem Module.isLocallyFinite_iff_finite_quotient_annihilator :
    Module.IsLocallyFinite R M ↔ ∀ x : M, Finite (R ⧸ (R ∙ x).annihilator) := by
  rw [Module.isLocallyFinite_iff_finite_span_singleton]
  refine forall_congr' fun x ↦ ?_
  let e : (R ⧸ (R ∙ x).annihilator) ≃ₗ[R] (R ∙ x) :=
    Submodule.quotEquivOfEq _ _ (Ideal.annihilator_span_singleton_eq_torsionOf x) ≪≫ₗ
      Ideal.quotTorsionOfEquivSpanSingleton R M x
  exact (Equiv.finite_iff e.toEquiv).symm

namespace Module.IsLocallyFinite

/-- Every prime ideal in the support of a locally finite module has finite residue quotient. -/
theorem finite_quotient_of_mem_support [Module.IsLocallyFinite R M]
    {P : PrimeSpectrum R} (hP : P ∈ _root_.Module.support R M) : Finite (R ⧸ P.asIdeal) := by
  obtain ⟨x, hx⟩ := (_root_.Module.mem_support_iff_exists_annihilator (R := R) (M := M)).mp hP
  have := Module.isLocallyFinite_iff_finite_quotient_annihilator.mp ‹_› x
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hx)

/-- Every prime ideal in the support of a locally finite module is maximal. -/
theorem isMaximal_of_mem_support [Module.IsLocallyFinite R M]
    {P : PrimeSpectrum R} (hP : P ∈ _root_.Module.support R M) : P.asIdeal.IsMaximal :=
  _root_.Module.isMaximal_of_mem_support_of_isArtinian_span_singleton
    (isArtinian_span_singleton (R := R) (M := M)) hP

/-- If `M` is a locally finite `B`-module and `B` is an `A`-algebra, then every prime ideal in
`Module.support B M` contracts to a maximal ideal of `A`. -/
theorem isMaximal_under_of_mem_support {A : Type*} [CommRing A] [Algebra A R]
    [Module.IsLocallyFinite R M] {P : PrimeSpectrum R} (hP : P ∈ _root_.Module.support R M) :
    (P.asIdeal.under A).IsMaximal := by
  have := finite_quotient_of_mem_support hP
  have := Ideal.finite_quotient_of_liesOver (P.asIdeal.under A) P.asIdeal
  have : IsDomain (A ⧸ P.asIdeal.under A) := Ideal.Quotient.isDomain (P.asIdeal.under A)
  exact Ideal.Quotient.maximal_of_isField _
    (Finite.isField_of_domain (A ⧸ P.asIdeal.under A))

/-- If `M` is a locally finite `R`-module and `𝔐` is a prime ideal of `R` with nontrivial
localization whose contraction to `A` is contained in a proper ideal `𝔭` of `A`, then
`𝔐.under A = 𝔭`. -/
theorem under_eq_of_nontrivial_of_le {A : Type*} [CommRing A] [Algebra A R]
    [Module.IsLocallyFinite R M] {𝔭 : Ideal A} (h𝔭 : 𝔭 ≠ ⊤)
    {𝔐 : Ideal R} [𝔐.IsPrime] (hnt : Nontrivial (LocalizedModule.AtPrime 𝔐 M))
    (hle : 𝔐.under A ≤ 𝔭) : 𝔐.under A = 𝔭 :=
  (isMaximal_under_of_mem_support (R := R) (M := M) (P := ⟨𝔐, ‹_›⟩)
    (_root_.Module.mem_support_iff.mpr hnt)).eq_of_le h𝔭 hle

end Module.IsLocallyFinite

end CommRing

section OverAlgebra

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [Module.IsLocallyFinite B M]

namespace Module.IsLocallyFinite

variable (B M) in
/-- For a locally finite `B`-module `M` and a prime ideal `𝔭` of `A`, projecting `M` to the
direct sum of its localizations at the maximal ideals of `B` lying over `𝔭` in its support is a
localization map at `𝔭`. -/
theorem isLocalizedModule_toDirectSumAtMaximalOver (𝔭 : Ideal A) [𝔭.IsPrime] :
    IsLocalizedModule.AtPrime 𝔭
      ((LocalizedModule.toDirectSumAtMaximalOver
        (isArtinian_span_singleton (R := B) (M := M)) 𝔭).restrictScalars A) :=
  LocalizedModule.isLocalizedModule_toDirectSumAtMaximalOver
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top)

variable (B M) in
/-- Localization of a locally finite `B`-module `M` at a prime ideal `𝔭` of `A` decomposes as the
direct sum of its localizations at the maximal ideals of `B` lying over `𝔭` in its support. -/
noncomputable def atPrimeEquivDirectSumOver (𝔭 : Ideal A) [𝔭.IsPrime] :
    LocalizedModule.AtPrime 𝔭 M ≃ₗ[A]
      ⨁ 𝔐 : {𝔐 : MaximalSpectrum B //
          𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)},
        LocalizedModule.AtPrime 𝔐.val.asIdeal M :=
  LocalizedModule.atPrimeEquivDirectSumOver
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top)

@[simp]
theorem atPrimeEquivDirectSumOver_mk_one (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) :
    atPrimeEquivDirectSumOver B M 𝔭 (LocalizedModule.mk x 1) =
      LocalizedModule.toDirectSumAtMaximalOver
        (isArtinian_span_singleton (R := B) (M := M)) 𝔭 x :=
  LocalizedModule.atPrimeEquivDirectSumOver_mk_one
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top) x

@[simp]
theorem atPrimeEquivDirectSumOver_symm_toDirectSumAtMaximalOver (𝔭 : Ideal A) [𝔭.IsPrime]
    (x : M) :
    (atPrimeEquivDirectSumOver B M 𝔭).symm
      (LocalizedModule.toDirectSumAtMaximalOver
        (isArtinian_span_singleton (R := B) (M := M)) 𝔭 x) =
      LocalizedModule.mk x 1 :=
  LocalizedModule.atPrimeEquivDirectSumOver_symm_toDirectSumAtMaximalOver
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top) x

@[simp]
theorem atPrimeEquivDirectSumOver_mk_apply (𝔭 : Ideal A) [𝔭.IsPrime] (x : M) (s : 𝔭.primeCompl)
    (𝔐 : {𝔐 : MaximalSpectrum B //
        𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}) :
    atPrimeEquivDirectSumOver B M 𝔭 (LocalizedModule.mk x s) 𝔐 =
      LocalizedModule.mk x
        ⟨algebraMap A B s, Localization.le_comap_primeCompl_iff.mpr 𝔐.property.1.le s.property⟩ :=
  LocalizedModule.atPrimeEquivDirectSumOver_mk_apply
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top) x s 𝔐

variable (B M) in
/-- For a locally finite `B`-module `M`, the localization at a prime ideal `𝔭` of `A` vanishes if
and only if the localization vanishes at every maximal ideal of `B` lying over `𝔭`. -/
theorem subsingleton_atPrime_iff_forall_over (𝔭 : Ideal A) [𝔭.IsPrime] :
    Subsingleton (LocalizedModule.AtPrime 𝔭 M) ↔
      ∀ (𝔐 : Ideal B) [𝔐.IsMaximal], 𝔐.under A = 𝔭 →
        Subsingleton (LocalizedModule.AtPrime 𝔐 M) :=
  LocalizedModule.subsingleton_atPrime_iff_forall_over
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top)

variable (B M) in
/-- For a locally finite `B`-module `M`, the localization at a prime ideal `𝔭` of `A` is nontrivial
if and only if the localization is nontrivial at some maximal ideal of `B` lying over `𝔭`. -/
theorem nontrivial_atPrime_iff_exists_over (𝔭 : Ideal A) [𝔭.IsPrime] :
    Nontrivial (LocalizedModule.AtPrime 𝔭 M) ↔
      ∃ (𝔐 : Ideal B) (_ : 𝔐.IsMaximal), 𝔐.under A = 𝔭 ∧
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) :=
  LocalizedModule.nontrivial_atPrime_iff_exists_over
    (isArtinian_span_singleton (R := B) (M := M)) 𝔭
    (fun _ ↦ under_eq_of_nontrivial_of_le ‹𝔭.IsPrime›.ne_top)

end Module.IsLocallyFinite

end OverAlgebra

end TauCeti
