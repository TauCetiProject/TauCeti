/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.BigradedDifferential

/-!
# Filtrations of complexes of modules by submodules, and their first two pages

Let `K` be an `ℕ`-indexed cochain complex of modules over a commutative ring `R` with a decreasing
filtration `F^s K`, `s ∈ ℤ`, by subcomplexes (`CochainComplex.SubmoduleFiltration`). Its
spectral sequence starts with the page

`E₁^{s,n} = Hⁿ(F^s K / F^{s+1} K)`   (`CochainComplex.SubmoduleFiltration.firstPage`)

in filtration degree `s` and total degree `n`, whose differential `d₁ : E₁^{s,n} → E₁^{s+1,n+1}` is
the connecting map of the short exact sequence of complexes

`0 ⟶ F^{s+1}/F^{s+2} ⟶ F^s/F^{s+2} ⟶ F^s/F^{s+1} ⟶ 0`

(`CochainComplex.SubmoduleFiltration.firstPageD`). This is McCleary's description of the
first page; the same description of the first differential of the spectral sequence of a
filtration by subobjects is `CochainComplex.spectralSequence_first_page_d_eq`, which is not compared
with the construction here. The differentials compose to zero
(`CochainComplex.SubmoduleFiltration.firstPageD_comp_firstPageD`), and the second page is
`E₂^{s,n} = ker d₁ / im d₁` (`CochainComplex.SubmoduleFiltration.secondPage`), the cohomology
`TauCeti.BigradedDifferential.homology` of `d₁`.

The filtration is given degreewise by submodules rather than by subobjects of `K` in the category of
complexes, as in `CochainComplex.filtrationFunctor`, so that conditions on elements can be stated
directly, such as the multiplicativity of a product in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative`.

A chain map `f : K ⟶ L` to a second filtered complex is a **filtered map** when it sends `F^s K`
into `G^s L` for every `s`. It then induces maps of the quotient complexes
`F^s K / F^{s'} K ⟶ G^s L / G^{s'} L` (`CochainComplex.SubmoduleFiltration.mapQuotient`), hence of
the first pages, and these commute with `d₁`
(`CochainComplex.SubmoduleFiltration.firstPageD_comp_homologyMap_mapQuotient`), because `f` maps
the short exact sequence defining `d₁` to the corresponding one for `L` and connecting maps are
natural. So `f` induces a map of second pages
(`CochainComplex.SubmoduleFiltration.secondPageMap`).

## Main definitions

* `CochainComplex.SubmoduleFiltration.liftSubcomplex`: a map `K ⟶ L` with values in `G^s L`, as a
  map to that subcomplex.
* `CochainComplex.SubmoduleFiltration.mapSubcomplex`: the map `F^s K ⟶ G^s L` of subcomplexes.

In the namespace `CochainComplex.SubmoduleFiltration`:

* `quotient`: the quotient complex `F^s K / F^{s'} K`, and `quotientMap`: the maps between these
  quotients induced by inclusions.
* `subcomplex`: the subcomplex `F^s K`, with its inclusion `subcomplexι` into `K`, the inclusions
  `subcomplexMap` between the subcomplexes and the projections `subcomplexπ` onto the quotient
  complexes.
* `quotientHomologyClass`: the class in `Hⁿ(F^a/F^b)` of an element `x ∈ F^a Kⁿ` with
  `dx ∈ F^b K^{n+1}`.
* `firstPage`, `firstPageD`: the first page and its differential.
* `secondPage`: the second page `ker d₁ / im d₁`.
* `mapQuotient`: the map of quotient complexes induced by a filtered map.
* `secondPageMap`: the map of second pages induced by a filtered map.

## Main results

* `shortExact`: the short exact sequences `F^b/F^c ⟶ F^a/F^c ⟶ F^a/F^b` of quotient complexes.
* `shortExact_subcomplex`: the short exact sequences `F^{s'} K ⟶ F^s K ⟶ F^s K / F^{s'} K`.
* `firstPageD_comp_firstPageD`: `d₁ ∘ d₁ = 0`.
* `firstPageD_comp_homologyMap_mapQuotient`: `d₁` commutes with the maps of first pages induced by
  a filtered map.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapter 2: the spectral sequence
  of a filtered differential graded module.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- A decreasing filtration `F^s K`, `s ∈ ℤ`, of an `ℕ`-indexed cochain complex of modules `K` by
subcomplexes, given in each degree `n` by submodules `F^s Kⁿ`. -/
@[ext]
structure SubmoduleFiltration (K : CochainComplex (ModuleCat.{v} R) ℕ) : Type v where
  /-- The submodule `F^s Kⁿ`. -/
  F : ℤ → ∀ n : ℕ, Submodule R (K.X n)
  /-- The filtration is decreasing: `F^{s'} ⊆ F^s` for `s ≤ s'`. -/
  antitone (n : ℕ) : Antitone fun s ↦ F s n
  /-- Each `F^s K` is a subcomplex. -/
  d_mem (s : ℤ) (n : ℕ) {x : K.X n} : x ∈ F s n → (K.d n (n + 1)).hom x ∈ F s (n + 1)

namespace SubmoduleFiltration

section Quotient

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-- The differential of `K` restricted to the subcomplex `F^s K`. -/
def restrictD (s : ℤ) (n : ℕ) : 𝓕.F s n →ₗ[R] 𝓕.F s (n + 1) :=
  (K.d n (n + 1)).hom.restrict fun _ ↦ 𝓕.d_mem s n

@[simp]
theorem coe_restrictD_apply (s : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    (𝓕.restrictD s n x : K.X (n + 1)) = (K.d n (n + 1)).hom x :=
  (rfl)

/-- The module `(F^s / F^{s'})ⁿ`, the quotient of `F^s Kⁿ` by its intersection with `F^{s'} Kⁿ`. -/
abbrev QuotientX (s s' : ℤ) (n : ℕ) : Type v :=
  𝓕.F s n ⧸ (𝓕.F s' n).comap (𝓕.F s n).subtype

/-- Two elements of `F^s Kⁿ` have the same class in `(F^s / F^{s'})ⁿ` exactly when their
difference lies in `F^{s'} Kⁿ`. -/
theorem quotientX_mk_eq_mk_iff {s s' : ℤ} {n : ℕ} (x y : 𝓕.F s n) :
    (Submodule.Quotient.mk x : 𝓕.QuotientX s s' n) = Submodule.Quotient.mk y ↔
      (x : K.X n) - y ∈ 𝓕.F s' n := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub]

/-- The differential of the quotient complex `F^s / F^{s'}`. -/
def quotientD (s s' : ℤ) (n : ℕ) : 𝓕.QuotientX s s' n →ₗ[R] 𝓕.QuotientX s s' (n + 1) :=
  Submodule.mapQ _ _ (𝓕.restrictD s n) fun _ ↦ 𝓕.d_mem s' n

@[simp]
theorem quotientD_mk (s s' : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    𝓕.quotientD s s' n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (𝓕.restrictD s n x) :=
  (rfl)

theorem quotientD_comp_quotientD (s s' : ℤ) (n : ℕ) :
    𝓕.quotientD s s' (n + 1) ∘ₗ 𝓕.quotientD s s' n = 0 := by
  ext x
  -- The class of `d (d x) = 0`.
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, quotientD_mk,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  have : 𝓕.restrictD s (n + 1) (𝓕.restrictD s n x) = 0 :=
    Subtype.ext (K.d_comp_d_apply n (n + 1) (n + 1 + 1) x)
  rw [this]
  exact zero_mem _

/-- The quotient complex `F^s K / F^{s'} K`. For `s ≤ s'` this is the quotient of the subcomplex
`F^s K` by the subcomplex `F^{s'} K`; in general it is the quotient by `F^s K ∩ F^{s'} K`. -/
abbrev quotient (s s' : ℤ) : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (𝓕.QuotientX s s' n))
    (fun n ↦ ModuleCat.ofHom (𝓕.quotientD s s' n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, 𝓕.quotientD_comp_quotientD]
      rfl

theorem quotient_d (s s' : ℤ) (n : ℕ) :
    (𝓕.quotient s s').d n (n + 1) = ModuleCat.ofHom (𝓕.quotientD s s' n) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of R (𝓕.QuotientX s s' n))
    (fun n ↦ ModuleCat.ofHom (𝓕.quotientD s s' n)) n

theorem quotient_d_mk (s s' : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    ((𝓕.quotient s s').d n (n + 1)).hom (Submodule.Quotient.mk x : 𝓕.QuotientX s s' n) =
      (Submodule.Quotient.mk (𝓕.restrictD s n x) : 𝓕.QuotientX s s' (n + 1)) := by
  rw [quotient_d]
  rfl

/-- The map `F^a / F^{a'} ⟶ F^b / F^{b'}` induced by the inclusion `F^a ⊆ F^b`, for `b ≤ a` and
`b' ≤ a'`. -/
def quotientMap {a a' b b' : ℤ} (hb : b ≤ a) (hb' : b' ≤ a') :
    𝓕.quotient a a' ⟶ 𝓕.quotient b b' where
  f n := ModuleCat.ofHom <| Submodule.mapQ _ _ (Submodule.inclusion (𝓕.antitone n hb))
    fun _ hx ↦ 𝓕.antitone n hb' hx
  comm' := by
    rintro n _ rfl
    rw [quotient_d, quotient_d]
    ext x
    rfl

@[simp]
theorem quotientMap_f_mk {a a' b b' : ℤ} (hb : b ≤ a) (hb' : b' ≤ a') (n : ℕ) (x : 𝓕.F a n) :
    ((𝓕.quotientMap hb hb').f n).hom (Submodule.Quotient.mk x : 𝓕.QuotientX a a' n) =
      (Submodule.Quotient.mk (Submodule.inclusion (𝓕.antitone n hb) x) : 𝓕.QuotientX b b' n) :=
  (rfl)

@[simp]
theorem quotientMap_refl (a a' : ℤ) : 𝓕.quotientMap (le_refl a) (le_refl a') = 𝟙 _ := by
  ext n x
  rfl

@[reassoc (attr := simp)]
theorem quotientMap_comp_quotientMap {a a' b b' c c' : ℤ} (hb : b ≤ a) (hb' : b' ≤ a')
    (hc : c ≤ b) (hc' : c' ≤ b') :
    𝓕.quotientMap hb hb' ≫ 𝓕.quotientMap hc hc' = 𝓕.quotientMap (hc.trans hb) (hc'.trans hb') := by
  ext n x
  rfl

/-- The short complex of filtered pieces `F^b/F^c ⟶ F^a/F^c ⟶ F^a/F^{b'}`, for `a ≤ b = b' ≤ c`.
The index `b'` is a second name for `b`, so that the third term can be written as a graded piece
`F^s/F^{s+1}` while the first one is `F^{s'}/F^{s'+1}` with `s' = s + 1`. -/
abbrev shortComplex (a b b' c : ℤ) (hab : a ≤ b) (hb : b = b') (hbc : b ≤ c) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) where
  X₁ := 𝓕.quotient b c
  X₂ := 𝓕.quotient a c
  X₃ := 𝓕.quotient a b'
  f := 𝓕.quotientMap hab le_rfl
  g := 𝓕.quotientMap le_rfl (hb ▸ hbc)
  zero := by
    subst hb
    ext n x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.property

/-- The inclusion `F^b/F^c ⟶ F^a/F^c` is injective. -/
theorem injective_quotientMap_f {a b c : ℤ} (hab : a ≤ b) (n : ℕ) :
    Function.Injective ((𝓕.quotientMap hab (le_refl c)).f n).hom := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotientMap_f_mk, quotientMap_f_mk, Submodule.Quotient.eq] at hxy
  exact (Submodule.Quotient.eq _).2 hxy

/-- The projection `F^a/F^c ⟶ F^a/F^b` is surjective. -/
theorem surjective_quotientMap_f {a b c : ℤ} (hbc : b ≤ c) (n : ℕ) :
    Function.Surjective ((𝓕.quotientMap (le_refl a) hbc).f n).hom := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- An element of `F^a/F^c` dies in `F^a/F^b` exactly when it comes from `F^b/F^c`. -/
theorem exact_quotientMap_f {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    Function.Exact ((𝓕.quotientMap hab (le_refl c)).f n).hom
      ((𝓕.quotientMap (le_refl a) hbc).f n).hom := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, quotientMap_f_mk, Submodule.Quotient.mk_eq_zero] at hx
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.property

/-- The short complex `F^b/F^c ⟶ F^a/F^c ⟶ F^a/F^b` of filtered pieces, `a ≤ b ≤ c`, is short
exact. -/
theorem shortExact (a b b' c : ℤ) (hab : a ≤ b) (hb : b = b') (hbc : b ≤ c) :
    (𝓕.shortComplex a b b' c hab hb hbc).ShortExact := by
  subst hb
  exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _ (𝓕.exact_quotientMap_f hab hbc n)
      (𝓕.injective_quotientMap_f hab n) (𝓕.surjective_quotientMap_f hbc n)

/-! ### The subcomplexes of the filtration -/

/-- The differential of the subcomplex `F^s K` squares to zero. -/
theorem restrictD_comp_restrictD (s : ℤ) (n : ℕ) :
    𝓕.restrictD s (n + 1) ∘ₗ 𝓕.restrictD s n = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (by
    rw [LinearMap.comp_apply, coe_restrictD_apply, coe_restrictD_apply, LinearMap.zero_apply,
      ZeroMemClass.coe_zero]
    exact K.d_comp_d_apply n (n + 1) (n + 1 + 1) x)

/-- The subcomplex `F^s K` of `K`. -/
abbrev subcomplex (s : ℤ) : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (𝓕.F s n))
    (fun n ↦ ModuleCat.ofHom (𝓕.restrictD s n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, 𝓕.restrictD_comp_restrictD, ModuleCat.ofHom_zero]

theorem subcomplex_d (s : ℤ) (n : ℕ) :
    (𝓕.subcomplex s).d n (n + 1) = ModuleCat.ofHom (𝓕.restrictD s n) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of R (𝓕.F s n))
    (fun n ↦ ModuleCat.ofHom (𝓕.restrictD s n)) n

/-- The inclusion of the subcomplex `F^s K` into `K`. -/
def subcomplexι (s : ℤ) : 𝓕.subcomplex s ⟶ K where
  f n := ModuleCat.ofHom (𝓕.F s n).subtype
  comm' := by
    rintro n _ rfl
    rw [subcomplex_d]
    ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Submodule.coe_subtype, coe_restrictD_apply]

@[simp]
theorem subcomplexι_f_apply (s : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    ((𝓕.subcomplexι s).f n).hom x = (x : K.X n) :=
  (rfl)

instance (s : ℤ) : Mono (𝓕.subcomplexι s) :=
  mono_of_mono_f _ fun _ ↦ (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- The inclusion `F^{s'} K ⟶ F^s K` of subcomplexes, for `s ≤ s'`. -/
def subcomplexMap {s s' : ℤ} (h : s ≤ s') : 𝓕.subcomplex s' ⟶ 𝓕.subcomplex s where
  f n := ModuleCat.ofHom (Submodule.inclusion (𝓕.antitone n h))
  comm' := by
    rintro n _ rfl
    rw [subcomplex_d, subcomplex_d]
    ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Submodule.coe_inclusion, coe_restrictD_apply]

@[simp]
theorem subcomplexMap_f_apply {s s' : ℤ} (h : s ≤ s') (n : ℕ) (x : 𝓕.F s' n) :
    ((𝓕.subcomplexMap h).f n).hom x = Submodule.inclusion (𝓕.antitone n h) x :=
  (rfl)

@[reassoc (attr := simp)]
theorem subcomplexMap_comp_subcomplexι {s s' : ℤ} (h : s ≤ s') :
    𝓕.subcomplexMap h ≫ 𝓕.subcomplexι s = 𝓕.subcomplexι s' := by
  ext n x
  rfl

/-- The projection `F^s K ⟶ F^s K / F^{s'} K`. -/
def subcomplexπ (s s' : ℤ) : 𝓕.subcomplex s ⟶ 𝓕.quotient s s' where
  f n := ModuleCat.ofHom (Submodule.mkQ _)
  comm' := by
    rintro n _ rfl
    rw [subcomplex_d, quotient_d]
    ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.mkQ_apply,
      quotientD_mk]

@[simp]
theorem subcomplexπ_f_apply (s s' : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    ((𝓕.subcomplexπ s s').f n).hom x = (Submodule.Quotient.mk x : 𝓕.QuotientX s s' n) :=
  (rfl)

instance (s s' : ℤ) : Epi (𝓕.subcomplexπ s s') :=
  epi_of_epi_f _ fun n ↦ (ModuleCat.epi_iff_surjective _).2 fun y ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨x, 𝓕.subcomplexπ_f_apply s s' n x⟩

@[reassoc (attr := simp)]
theorem subcomplexMap_comp_subcomplexπ {s s' : ℤ} (h : s ≤ s') :
    𝓕.subcomplexMap h ≫ 𝓕.subcomplexπ s s' = 0 := by
  ext n x
  exact (Submodule.Quotient.mk_eq_zero _).2 x.property

/-- The projections onto the quotient complexes commute with the maps induced by the inclusions. -/
@[reassoc]
theorem subcomplexπ_comp_quotientMap {a a' b b' : ℤ} (ha : a ≤ a') (hb : b ≤ b') :
    𝓕.subcomplexπ a' b' ≫ 𝓕.quotientMap ha hb = 𝓕.subcomplexMap ha ≫ 𝓕.subcomplexπ a b := by
  ext n x
  rw [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, subcomplexπ_f_apply, quotientMap_f_mk,
    comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, subcomplexMap_f_apply, subcomplexπ_f_apply]

/-- The short exact sequence `F^{s'} K ⟶ F^s K ⟶ F^s K / F^{s'} K`, for `s ≤ s'`. -/
theorem shortExact_subcomplex {s s' : ℤ} (h : s ≤ s') :
    (ShortComplex.mk _ _ (𝓕.subcomplexMap_comp_subcomplexπ h)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _
      (fun y ↦ by
        -- The kernel of the projection `F^s ⟶ F^s/F^{s'}` is `F^{s'}`.
        dsimp
        rw [subcomplexπ_f_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype]
        refine ⟨fun hy ↦ ⟨⟨_, hy⟩, Subtype.ext ?_⟩, ?_⟩
        · rw [subcomplexMap_f_apply, Submodule.coe_inclusion]
        · rintro ⟨x, rfl⟩
          rw [subcomplexMap_f_apply, Submodule.coe_inclusion]
          exact x.property)
      (Submodule.inclusion_injective (𝓕.antitone n h)) (Submodule.mkQ_surjective _)

end Quotient

/-! ### Classes in the cohomology of the quotient complexes -/

section QuotientHomology

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)
  {a b : ℤ} {n : ℕ} {S : Submodule R (K.X n)} (hS : S ≤ 𝓕.F a n)
  (hd : ∀ x ∈ S, (K.d n (n + 1)).hom x ∈ 𝓕.F b (n + 1))

/-- The image in `(F^a/F^b)ⁿ` of an element of a submodule `S ≤ F^a Kⁿ`. -/
def toQuotientX : S →ₗ[R] (𝓕.quotient a b).X n :=
  Submodule.mkQ _ ∘ₗ Submodule.inclusion hS

theorem toQuotientX_apply (x : S) :
    𝓕.toQuotientX hS x =
      (Submodule.Quotient.mk ⟨x, hS x.property⟩ : 𝓕.QuotientX a b n) :=
  (rfl)

include hd in
/-- The image in `F^a/F^b` of an element `x ∈ F^a` with `dx ∈ F^b` is a cycle. -/
theorem d_toQuotientX (x : S) :
    (𝓕.quotient a b).d n (n + 1) (𝓕.toQuotientX hS x) = 0 := by
  rw [toQuotientX_apply, quotient_d_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, coe_restrictD_apply]
  exact hd x x.property

/-- The cohomology class in `Hⁿ(F^a/F^b)` of the image of an element `x` of a submodule
`S ≤ F^a Kⁿ` all of whose elements have their differential in `F^b`. -/
def quotientHomologyClass : S →ₗ[R] (𝓕.quotient a b).homology n :=
  (𝓕.quotient a b).moduleCatHomologyClass (CochainComplex.next ℕ n) (𝓕.toQuotientX hS)
    (𝓕.d_toQuotientX hS hd)

/-- The class of `x` is the cohomology class of the cycle of `F^a/F^b` given by the image of `x`. -/
theorem quotientHomologyClass_apply (x : S) :
    𝓕.quotientHomologyClass hS hd x =
      (𝓕.quotient a b).homologyπ n ((𝓕.quotient a b).moduleCatCyclesMk (𝓕.toQuotientX hS x)
        (n + 1) (CochainComplex.next ℕ n) (𝓕.d_toQuotientX hS hd x)) :=
  (𝓕.quotient a b).moduleCatHomologyClass_apply _ _ _ x

/-- Every class of `Hⁿ(F^a/F^b)` is the class of an element of `S` as soon as `S` contains every
`x ∈ F^a` with `dx ∈ F^b`. -/
theorem quotientHomologyClass_surjective
    (hS' : ∀ x ∈ 𝓕.F a n, (K.d n (n + 1)).hom x ∈ 𝓕.F b (n + 1) → x ∈ S) :
    Function.Surjective (𝓕.quotientHomologyClass hS hd) := by
  refine (𝓕.quotient a b).moduleCatHomologyClass_surjective _ _ _ fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, quotient_d_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, coe_restrictD_apply] at hy
  exact ⟨⟨x, hS' x x.property hy⟩, rfl⟩

/-- In degree `0` the class of `x` vanishes exactly when `x ∈ F^b`. -/
theorem quotientHomologyClass_eq_zero_iff_mem_F {S : Submodule R (K.X 0)} (hS : S ≤ 𝓕.F a 0)
    (hd : ∀ x ∈ S, (K.d 0 (0 + 1)).hom x ∈ 𝓕.F b (0 + 1)) (x : S) :
    𝓕.quotientHomologyClass hS hd x = 0 ↔ (x : K.X 0) ∈ 𝓕.F b 0 := by
  rw [quotientHomologyClass,
    (𝓕.quotient a b).moduleCatHomologyClass_eq_zero_iff _ _ _ CochainComplex.prev_nat_zero]
  have hd0 (y : (𝓕.quotient a b).X 0) : (𝓕.quotient a b).d 0 0 y = 0 := by
    rw [(𝓕.quotient a b).shape 0 0 (by simp)]
    simp
  simp only [hd0, exists_const]
  rw [eq_comm, toQuotientX_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype]

/-- In degree `n + 1` the class of `x` vanishes exactly when `x - dw ∈ F^b` for some `w ∈ F^a`. -/
theorem quotientHomologyClass_eq_zero_iff_exists_sub_d_mem {m : ℕ} {S : Submodule R (K.X (m + 1))}
    (hS : S ≤ 𝓕.F a (m + 1)) (hd : ∀ x ∈ S, (K.d (m + 1) (m + 1 + 1)).hom x ∈ 𝓕.F b (m + 1 + 1))
    (x : S) :
    𝓕.quotientHomologyClass hS hd x = 0 ↔
      ∃ w ∈ 𝓕.F a m, (x : K.X (m + 1)) - (K.d m (m + 1)).hom w ∈ 𝓕.F b (m + 1) := by
  rw [quotientHomologyClass,
    (𝓕.quotient a b).moduleCatHomologyClass_eq_zero_iff _ _ _ (CochainComplex.prev_nat_succ m)]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.mkQ_apply, quotient_d_mk, toQuotientX_apply, quotientX_mk_eq_mk_iff,
      coe_restrictD_apply] at hy
    refine ⟨w, w.property, ?_⟩
    rw [← neg_sub]
    exact neg_mem hy
  · rintro ⟨w, hw, hxw⟩
    refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
    rw [quotient_d_mk, toQuotientX_apply, quotientX_mk_eq_mk_iff, coe_restrictD_apply, ← neg_sub]
    exact neg_mem hxw

/-- The map `Hⁿ(F^a/F^b) → Hⁿ(F^{a'}/F^{b'})` induced by the inclusions sends the class of `x` to
the class of `x`. -/
theorem homologyMap_quotientMap_quotientHomologyClass {a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {S' : Submodule R (K.X n)} (hS' : S' ≤ 𝓕.F a' n)
    (hd' : ∀ x ∈ S', (K.d n (n + 1)).hom x ∈ 𝓕.F b' (n + 1)) (hSS' : S ≤ S') (x : S) :
    homologyMap (𝓕.quotientMap ha hb) n (𝓕.quotientHomologyClass hS hd x) =
      𝓕.quotientHomologyClass hS' hd' (Submodule.inclusion hSS' x) :=
  homologyMap_moduleCatHomologyClass (CochainComplex.next ℕ n) (𝓕.toQuotientX hS)
    (𝓕.d_toQuotientX hS hd) (𝓕.quotientMap ha hb) (𝓕.toQuotientX hS') (𝓕.d_toQuotientX hS' hd')
    (Submodule.inclusion hSS') (fun _ ↦ by
      -- Both sides are the class of `x`, read in `F^{a'}`.
      rw [toQuotientX_apply, quotientMap_f_mk, toQuotientX_apply]
      exact congrArg _ (Subtype.ext (Submodule.coe_inclusion hSS' _).symm)) x

end QuotientHomology

section Pages

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-- The graded piece `F^s K / F^{s+1} K`. -/
abbrev gr (s : ℤ) : CochainComplex (ModuleCat.{v} R) ℕ :=
  𝓕.quotient s (s + 1)

/-- **The first page** `E₁^{s,n} = Hⁿ(F^s K / F^{s+1} K)` of the spectral sequence of the
filtration, in filtration degree `s` and total degree `n`. -/
abbrev firstPage (s : ℤ) (n : ℕ) : ModuleCat.{v} R :=
  (𝓕.gr s).homology n

/-- The short exact sequence `0 ⟶ F^{s'}/F^{s'+1} ⟶ F^s/F^{s'+1} ⟶ F^s/F^{s+1} ⟶ 0`,
`s' = s + 1`, whose connecting map is the first differential. -/
theorem shortExact_gr (s s' : ℤ) (hs : s + 1 = s') :
    (𝓕.shortComplex s s' (s + 1) (s' + 1) (by omega) hs.symm (by omega)).ShortExact :=
  𝓕.shortExact _ _ _ _ _ _ _

/-- **The first differential** `d₁ : E₁^{s,n} → E₁^{s',n'}`, `s' = s + 1`, `n' = n + 1`: the
connecting map of the short exact sequence `0 ⟶ F^{s'}/F^{s'+1} ⟶ F^s/F^{s'+1} ⟶ F^s/F^{s+1} ⟶ 0`.
-/
def firstPageD (s s' : ℤ) (hs : s + 1 = s') (n n' : ℕ) (hn : n + 1 = n') :
    𝓕.firstPage s n ⟶ 𝓕.firstPage s' n' :=
  (𝓕.shortExact_gr s s' hs).δ n n' hn

/-- The first differential is the connecting map of the short exact sequence
`0 ⟶ F^{s'}/F^{s'+1} ⟶ F^s/F^{s'+1} ⟶ F^s/F^{s+1} ⟶ 0`. -/
theorem firstPageD_eq (s s' : ℤ) (hs : s + 1 = s') (n n' : ℕ) (hn : n + 1 = n') :
    𝓕.firstPageD s s' hs n n' hn = (𝓕.shortExact_gr s s' hs).δ n n' hn :=
  (rfl)

/-- The first differentials compose to zero: `d₁ ∘ d₁ = 0`. -/
@[reassoc (attr := simp)]
theorem firstPageD_comp_firstPageD (s s' s'' : ℤ) (hs : s + 1 = s') (hs' : s' + 1 = s'')
    (n n' n'' : ℕ) (hn : n + 1 = n') (hn' : n' + 1 = n'') :
    𝓕.firstPageD s s' hs n n' hn ≫ 𝓕.firstPageD s' s'' hs' n' n'' hn' = 0 := by
  -- The sequence `0 ⟶ F^{s'}/F^{s''+1} ⟶ F^s/F^{s''+1} ⟶ F^s/F^{s+1} ⟶ 0` maps to the one
  -- ending at `F^{s'+1}`, by the identity on `F^s/F^{s+1}`, so the first differential factors
  -- through its connecting map, followed by the projection onto `F^{s'}/F^{s'+1}`.
  have hφ := HomologicalComplex.HomologySequence.δ_naturality
    (S₁ := 𝓕.shortComplex s s' (s + 1) (s'' + 1) (by omega) hs.symm (by omega))
    (S₂ := 𝓕.shortComplex s s' (s + 1) (s' + 1) (by omega) hs.symm (by omega))
    { τ₁ := 𝓕.quotientMap le_rfl (show s' + 1 ≤ s'' + 1 by omega)
      τ₂ := 𝓕.quotientMap le_rfl (show s' + 1 ≤ s'' + 1 by omega)
      τ₃ := 𝓕.quotientMap le_rfl le_rfl
      comm₁₂ := by simp [shortComplex]
      comm₂₃ := by simp [shortComplex] }
    (𝓕.shortExact _ _ _ _ _ hs.symm _) (𝓕.shortExact_gr s s' hs) n n' hn
  dsimp only at hφ
  simp only [quotientMap_refl, HomologicalComplex.homologyMap_id, Category.id_comp] at hφ
  -- The projection `F^{s'}/F^{s''+1} ⟶ F^{s'}/F^{s'+1}` is the second map of the next sequence,
  -- so the next connecting map kills it.
  have hg : homologyMap (𝓕.quotientMap (le_refl s') (show s' + 1 ≤ s'' + 1 by omega)) n' ≫
      𝓕.firstPageD s' s'' hs' n' n'' hn' = 0 :=
    (𝓕.shortExact_gr s' s'' hs').comp_δ n' n'' hn'
  rw [firstPageD_eq, ← hφ, Category.assoc, hg, comp_zero]

/-- **The second page** `E₂^{s,n} = ker d₁ / im d₁` of the spectral sequence of the filtration. -/
abbrev secondPage (s : ℤ) (n : ℕ) : Type v :=
  TauCeti.BigradedDifferential.homology
    (fun s s' hs n ↦ (𝓕.firstPageD s s' hs n (n + 1) rfl).hom) s n

end Pages

/-! ### Maps of filtered complexes -/

section Map

variable {K L M : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕 : SubmoduleFiltration K}
  {𝓖 : SubmoduleFiltration L} {𝓗 : SubmoduleFiltration M} (f : K ⟶ L)
  (hf : ∀ (s : ℤ) (n : ℕ) {x : K.X n}, x ∈ 𝓕.F s n → (f.f n).hom x ∈ 𝓖.F s n)

/-- The map of quotient complexes `F^s K / F^{s'} K ⟶ G^s L / G^{s'} L` induced by a chain map
`f : K ⟶ L` sending `F^s K` into `G^s L` for every `s`. -/
def mapQuotient (s s' : ℤ) : 𝓕.quotient s s' ⟶ 𝓖.quotient s s' where
  f n := ModuleCat.ofHom <| Submodule.mapQ _ _ ((f.f n).hom.restrict fun _ ↦ hf s n)
    fun _ hx ↦ hf s' n hx
  comm' := by
    rintro n _ rfl
    rw [quotient_d, quotient_d]
    ext x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Hom.comm_apply f n (n + 1) (x : K.X n)))

@[simp]
theorem mapQuotient_f_mk (s s' : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    ((mapQuotient f hf s s').f n).hom (Submodule.Quotient.mk x : 𝓕.QuotientX s s' n) =
      (Submodule.Quotient.mk ⟨(f.f n).hom x, hf s n x.property⟩ : 𝓖.QuotientX s s' n) :=
  (rfl)

/-- The identity of a filtered complex induces the identity of its quotient complexes. -/
@[simp]
theorem mapQuotient_id (s s' : ℤ) :
    mapQuotient (𝓕 := 𝓕) (𝓖 := 𝓕) (𝟙 K) (fun _ _ _ hx ↦ hx) s s' = 𝟙 _ := by
  ext n x
  rfl

/-- The maps of quotient complexes induced by a composite of filtered maps compose. -/
@[simp, reassoc]
theorem mapQuotient_comp (g : L ⟶ M)
    (hg : ∀ (s : ℤ) (n : ℕ) {x : L.X n}, x ∈ 𝓖.F s n → (g.f n).hom x ∈ 𝓗.F s n) (s s' : ℤ) :
    mapQuotient (f ≫ g) (fun s n _ hx ↦ hg s n (hf s n hx)) s s' =
      mapQuotient f hf s s' ≫ mapQuotient g hg s s' := by
  ext n x
  rfl

/-- The maps of quotient complexes induced by a filtered map commute with the maps induced by the
inclusions of the filtrations. -/
@[reassoc (attr := simp)]
theorem quotientMap_comp_mapQuotient {a a' b b' : ℤ} (hb : b ≤ a) (hb' : b' ≤ a') :
    𝓕.quotientMap hb hb' ≫ mapQuotient f hf b b' =
      mapQuotient f hf a a' ≫ 𝓖.quotientMap hb hb' := by
  ext n x
  rfl

/-- **The first differential is natural**: a filtered map `f` commutes with `d₁` through the maps
`Hⁿ(F^s K / F^{s+1} K) ⟶ Hⁿ(G^s L / G^{s+1} L)` it induces on the first pages. -/
@[reassoc]
theorem firstPageD_comp_homologyMap_mapQuotient (s s' : ℤ) (hs : s + 1 = s') (n n' : ℕ)
    (hn : n + 1 = n') :
    𝓕.firstPageD s s' hs n n' hn ≫ homologyMap (mapQuotient f hf s' (s' + 1)) n' =
      homologyMap (mapQuotient f hf s (s + 1)) n ≫ 𝓖.firstPageD s s' hs n n' hn := by
  -- `f` maps the short exact sequence of `F` defining `d₁` to that of `G`, and connecting maps
  -- are natural.
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    (S₁ := 𝓕.shortComplex s s' (s + 1) (s' + 1) (by omega) hs.symm (by omega))
    (S₂ := 𝓖.shortComplex s s' (s + 1) (s' + 1) (by omega) hs.symm (by omega))
    { τ₁ := mapQuotient f hf s' (s' + 1)
      τ₂ := mapQuotient f hf s (s' + 1)
      τ₃ := mapQuotient f hf s (s + 1)
      comm₁₂ := by simp [shortComplex]
      comm₂₃ := by simp [shortComplex] }
    (𝓕.shortExact_gr s s' hs) (𝓖.shortExact_gr s s' hs) n n' hn
  dsimp only at hδ
  rw [firstPageD_eq, firstPageD_eq, hδ]

/-- The map `E₂^{s,n}(F) → E₂^{s,n}(G)` of second pages induced by a filtered map, through the
maps it induces on the first pages, which commute with `d₁`. -/
abbrev secondPageMap (s : ℤ) (n : ℕ) : 𝓕.secondPage s n →ₗ[R] 𝓖.secondPage s n :=
  TauCeti.BigradedDifferential.homologyMap
    (fun s n ↦ (homologyMap (mapQuotient f hf s (s + 1)) n).hom)
    (fun s s' hs n x ↦ (congrArg (fun φ ↦ φ.hom x)
      (firstPageD_comp_homologyMap_mapQuotient f hf s s' hs n (n + 1) rfl)).symm) s n

/-- A chain map `f : K ⟶ L` with values in `G^s L`, as a map to the subcomplex `G^s L`. -/
def liftSubcomplex (s : ℤ) (h : ∀ (n : ℕ) (x : K.X n), (f.f n).hom x ∈ 𝓖.F s n) :
    K ⟶ 𝓖.subcomplex s where
  f n := ModuleCat.ofHom ((f.f n).hom.codRestrict (𝓖.F s n) (h n))
  comm' := by
    rintro n _ rfl
    rw [subcomplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      coe_restrictD_apply, LinearMap.codRestrict_apply]
    exact Hom.comm_apply f n (n + 1) x

/-- The map to the subcomplex `G^s L` has the values of the given chain map. -/
@[simp]
theorem liftSubcomplex_f_apply (s : ℤ) (h : ∀ (n : ℕ) (x : K.X n), (f.f n).hom x ∈ 𝓖.F s n)
    (n : ℕ) (x : K.X n) :
    ((liftSubcomplex f s h).f n).hom x = (⟨(f.f n).hom x, h n x⟩ : 𝓖.F s n) :=
  (rfl)

/-- A chain map with values in `G^s L` factors through the inclusion of `G^s L`. -/
@[reassoc (attr := simp)]
theorem liftSubcomplex_comp_subcomplexι (s : ℤ)
    (h : ∀ (n : ℕ) (x : K.X n), (f.f n).hom x ∈ 𝓖.F s n) :
    liftSubcomplex f s h ≫ 𝓖.subcomplexι s = f := by
  ext n x
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, liftSubcomplex_f_apply,
    subcomplexι_f_apply]

/-- The map of subcomplexes `F^s K ⟶ G^s L` induced by a chain map `f : K ⟶ L` sending `F^s K` into
`G^s L` for every `s`. -/
def mapSubcomplex (s : ℤ) : 𝓕.subcomplex s ⟶ 𝓖.subcomplex s :=
  liftSubcomplex (𝓕.subcomplexι s ≫ f) s fun n x ↦ by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, subcomplexι_f_apply]
    exact hf s n x.property

/-- The map of subcomplexes induced by a filtered map `f` applies `f`. -/
@[simp]
theorem mapSubcomplex_f_apply (s : ℤ) (n : ℕ) (x : 𝓕.F s n) :
    ((mapSubcomplex f hf s).f n).hom x = (⟨(f.f n).hom x, hf s n x.property⟩ : 𝓖.F s n) := by
  refine (liftSubcomplex_f_apply ..).trans (Subtype.ext ?_)
  exact congrArg (f.f n).hom (𝓕.subcomplexι_f_apply s n x)

/-- The map of subcomplexes induced by a filtered map `f` is the restriction of `f`. -/
@[reassoc (attr := simp)]
theorem mapSubcomplex_comp_subcomplexι (s : ℤ) :
    mapSubcomplex f hf s ≫ 𝓖.subcomplexι s = 𝓕.subcomplexι s ≫ f :=
  liftSubcomplex_comp_subcomplexι _ s _

/-- The map of quotient complexes induced by a filtered map is induced by the map of
subcomplexes. -/
@[reassoc (attr := simp)]
theorem subcomplexπ_comp_mapQuotient (s s' : ℤ) :
    𝓕.subcomplexπ s s' ≫ mapQuotient f hf s s' = mapSubcomplex f hf s ≫ 𝓖.subcomplexπ s s' := by
  ext n x
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, mapSubcomplex_f_apply, subcomplexπ_f_apply,
    subcomplexπ_f_apply, mapQuotient_f_mk]

/-- Restriction of the identity map is the identity at every stage. -/
@[simp]
theorem mapSubcomplex_id (s : ℤ) :
    mapSubcomplex (𝓕 := 𝓕) (𝓖 := 𝓕) (𝟙 K) (fun _ _ _ hx ↦ hx) s = 𝟙 _ := by
  rw [← cancel_mono (𝓕.subcomplexι s)]
  refine (mapSubcomplex_comp_subcomplexι (𝓕 := 𝓕) (𝓖 := 𝓕) (𝟙 K) (fun _ _ _ hx ↦ hx) s).trans ?_
  rw [Category.comp_id, Category.id_comp]

/-- Restriction of a composite is the composite of the restrictions. -/
@[simp, reassoc]
theorem mapSubcomplex_comp (g : L ⟶ M)
    (hg : ∀ (s : ℤ) (n : ℕ) {x : L.X n}, x ∈ 𝓖.F s n → (g.f n).hom x ∈ 𝓗.F s n) (s : ℤ) :
    mapSubcomplex (f ≫ g) (fun s n _ hx ↦ hg s n (hf s n hx)) s =
      mapSubcomplex f hf s ≫ mapSubcomplex g hg s := by
  rw [← cancel_mono (𝓗.subcomplexι s)]
  refine (mapSubcomplex_comp_subcomplexι (𝓕 := 𝓕) (𝓖 := 𝓗) (f ≫ g)
    (fun s n _ hx ↦ hg s n (hf s n hx)) s).trans ?_
  rw [Category.assoc, mapSubcomplex_comp_subcomplexι, mapSubcomplex_comp_subcomplexι_assoc]

/-- Restricting a filtered map commutes with the inclusions of filtration stages. -/
@[reassoc (attr := simp)]
theorem subcomplexMap_comp_mapSubcomplex {s s' : ℤ} (h : s ≤ s') :
    𝓕.subcomplexMap h ≫ mapSubcomplex f hf s =
      mapSubcomplex f hf s' ≫ 𝓖.subcomplexMap h := by
  rw [← cancel_mono (𝓖.subcomplexι s)]
  simp

end Map

end SubmoduleFiltration

end CochainComplex
