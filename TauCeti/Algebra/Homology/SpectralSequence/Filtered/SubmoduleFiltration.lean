/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ModuleCat.Basic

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
`E₂^{s,n} = ker d₁ / im d₁` (`CochainComplex.SubmoduleFiltration.secondPage`).

The filtration is given degreewise by submodules rather than by subobjects of `K` in the category of
complexes, as in `CochainComplex.filtrationFunctor`, so that conditions on elements can be stated
directly, such as the multiplicativity of a product in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative`.

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `quotient`: the quotient complex `F^s K / F^{s'} K`, and `quotientMap`: the maps between these
  quotients induced by inclusions.
* `firstPage`, `firstPageD`: the first page and its differential.
* `firstPageCycles`, `firstPageBoundaries`, `secondPage`: the second page `ker d₁ / im d₁`.

## Main results

* `shortExact`: the short exact sequences `F^b/F^c ⟶ F^a/F^c ⟶ F^a/F^b` of quotient complexes.
* `firstPageD_comp_firstPageD`: `d₁ ∘ d₁ = 0`.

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

end Quotient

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

/-- The `d₁`-cycles of `E₁^{s,n}`: the kernel of `d₁ : E₁^{s,n} → E₁^{s+1,n+1}`. -/
def firstPageCycles (s : ℤ) (n : ℕ) : Submodule R (𝓕.firstPage s n) :=
  LinearMap.ker (𝓕.firstPageD s (s + 1) rfl n (n + 1) rfl).hom

/-- The `d₁`-boundaries of `E₁^{s,n}`: the image of `d₁ : E₁^{s-1,n-1} → E₁^{s,n}`, and `0` in
total degree `0`. -/
def firstPageBoundaries (s : ℤ) : ∀ n : ℕ, Submodule R (𝓕.firstPage s n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (𝓕.firstPageD (s - 1) s (by omega) n (n + 1) rfl).hom

theorem mem_firstPageCycles_iff {s : ℤ} {n : ℕ} (x : 𝓕.firstPage s n) :
    x ∈ 𝓕.firstPageCycles s n ↔ (𝓕.firstPageD s (s + 1) rfl n (n + 1) rfl).hom x = 0 :=
  Iff.rfl

theorem mem_firstPageBoundaries_succ_iff {s : ℤ} {n : ℕ} (x : 𝓕.firstPage s (n + 1)) :
    x ∈ 𝓕.firstPageBoundaries s (n + 1) ↔
      ∃ w, (𝓕.firstPageD (s - 1) s (by omega) n (n + 1) rfl).hom w = x :=
  Iff.rfl

@[simp]
theorem firstPageBoundaries_zero (s : ℤ) : 𝓕.firstPageBoundaries s 0 = ⊥ :=
  (rfl)

theorem firstPageBoundaries_le_firstPageCycles (s : ℤ) (n : ℕ) :
    𝓕.firstPageBoundaries s n ≤ 𝓕.firstPageCycles s n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨w, rfl⟩
    rw [mem_firstPageCycles_iff, ← ModuleCat.comp_apply, firstPageD_comp_firstPageD]
    simp

/-- **The second page** `E₂^{s,n} = ker d₁ / im d₁` of the spectral sequence of the filtration. -/
abbrev secondPage (s : ℤ) (n : ℕ) : Type v :=
  𝓕.firstPageCycles s n ⧸ (𝓕.firstPageBoundaries s n).comap (𝓕.firstPageCycles s n).subtype

end Pages

end SubmoduleFiltration

end CochainComplex
