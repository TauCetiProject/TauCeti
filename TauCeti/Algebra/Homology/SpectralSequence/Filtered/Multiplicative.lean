/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear

/-!
# Products on the first two pages of a multiplicatively filtered complex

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

Now let `K₁`, `K₂`, `K₀` be three filtered complexes and `μ : K₁ × K₂ → K₀` a family of bilinear
products obeying the Leibniz rule `d (μ a b) = μ (d a) b + (-1)ᵖ μ a (d b)`, as for the products of
`TauCeti.CochainComplex.moduleCatHomologyMap₂`, which is **multiplicative** for the filtrations:
`μ (F^s K₁) (F^t K₂) ⊆ F^{s+t} K₀`. Cup products of cochains on a filtered space, for a cellular
model of the diagonal, are the motivating example: the multiplicative structure of the Serre
spectral sequence comes from such a product. Then:

* `μ` induces products of the quotient complexes `F^s/F^{s'}`, again obeying the Leibniz rule,
  and hence a product `E₁^{s,p} × E₁^{t,q} → E₁^{s+t,p+q}` on the first page
  (`CochainComplex.SubmoduleFiltration.firstPageProduct`);
* `d₁` is a derivation for it
  (`CochainComplex.SubmoduleFiltration.firstPageD_firstPageProduct`):

  `d₁ (x y) = (d₁ x) y + (-1)ᵖ x (d₁ y)`   for `x` of total degree `p`,

  since `d₁` is a connecting map and connecting maps are derivations of compatible products
  (`TauCeti.CochainComplex.δ_moduleCatHomologyMap₂`);
* so the product of two `d₁`-cycles is a `d₁`-cycle, and the product of a `d₁`-cycle with a
  `d₁`-boundary, in either order, is a `d₁`-boundary. The product descends to the second page,
  `E₂^{s,p} × E₂^{t,q} → E₂^{s+t,p+q}`
  (`CochainComplex.SubmoduleFiltration.secondPageProduct`), computed on classes by the
  product on the first page
  (`CochainComplex.SubmoduleFiltration.secondPageProduct_mk`).

The filtration is given degreewise by submodules rather than by subobjects of `K` in the category of
complexes, as in `CochainComplex.filtrationFunctor`, because multiplicativity is a condition on
elements.

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `quotient`: the quotient complex `F^s K / F^{s'} K`.
* `firstPage`, `firstPageD`: the first page and its differential.
* `firstPageProduct`: the product on the first page.
* `secondPage`, `secondPageProduct`: the second page and its product.

## Main results

* `firstPageD_comp_firstPageD`: `d₁ ∘ d₁ = 0`.
* `firstPageD_firstPageProduct`: `d₁` is a derivation of the product on the first page.
* `secondPageProduct_mk`: the product on the second page on classes of `d₁`-cycles.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapter 2: the spectral sequence
  of a filtered differential graded module, and its products for a filtered differential graded
  algebra.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open TauCeti.CochainComplex (moduleCatHomologyMap₂ moduleCatCyclesMap₂
  moduleCatHomologyMap₂_homologyπ δ_moduleCatHomologyMap₂)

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

section Product

variable {K₁ K₂ K₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  {𝓕₁ : SubmoduleFiltration K₁} {𝓕₂ : SubmoduleFiltration K₂} {𝓕₀ : SubmoduleFiltration K₀}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hμF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → μ p q n h a b ∈ 𝓕₀.F (s + t) n)

/-- The product `F^s K₁ × F^t K₂ → F^u K₀` of a multiplicative product, for `u ≤ s + t`. -/
def filteredProduct {s t u : ℤ} (hu : u ≤ s + t) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.F s p →ₗ[R] 𝓕₂.F t q →ₗ[R] 𝓕₀.F u n :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨μ p q n h a b, 𝓕₀.antitone n hu (hμF s t p q n h a.property b.property)⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem coe_filteredProduct_apply {s t u : ℤ} (hu : u ≤ s + t) (p q n : ℕ) (h : p + q = n)
    (a : 𝓕₁.F s p) (b : 𝓕₂.F t q) :
    (filteredProduct μ hμF hu p q n h a b : K₀.X n) = μ p q n h a b :=
  (rfl)

/-- The product `F^s/F^{s'} × F^t/F^{t'} → F^u/F^{u'}` induced by a multiplicative product, for
`u ≤ s + t`, `u' ≤ s' + t` and `u' ≤ s + t'`. -/
def quotientProduct {s s' t t' u u' : ℤ} (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t)
    (hu₂ : u' ≤ s + t') (p q n : ℕ) (h : p + q = n) :
    (𝓕₁.quotient s s').X p →ₗ[R] (𝓕₂.quotient t t').X q →ₗ[R] (𝓕₀.quotient u u').X n :=
  LinearMap.liftQ₂ _ _ ((filteredProduct μ hμF hu p q n h).compr₂ (Submodule.mkQ _))
    (fun _ ha ↦ LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).2
      (𝓕₀.antitone n hu₁ (hμF s' t p q n h ha b.property)))
    (fun _ hb ↦ LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).2
      (𝓕₀.antitone n hu₂ (hμF s t' p q n h a.property hb)))

@[simp]
theorem quotientProduct_mk {s s' t t' u u' : ℤ} (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t)
    (hu₂ : u' ≤ s + t') (p q n : ℕ) (h : p + q = n) (a : 𝓕₁.F s p) (b : 𝓕₂.F t q) :
    quotientProduct μ hμF hu hu₁ hu₂ p q n h
        (Submodule.Quotient.mk a : 𝓕₁.QuotientX s s' p)
        (Submodule.Quotient.mk b : 𝓕₂.QuotientX t t' q) =
      (Submodule.Quotient.mk (filteredProduct μ hμF hu p q n h a b) : 𝓕₀.QuotientX u u' n) :=
  (rfl)

include hμ in
/-- The induced product of quotient complexes obeys the Leibniz rule. -/
theorem quotient_d_quotientProduct {s s' t t' u u' : ℤ} (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t)
    (hu₂ : u' ≤ s + t') (p q n : ℕ) (h : p + q = n) (a : (𝓕₁.quotient s s').X p)
    (b : (𝓕₂.quotient t t').X q) :
    ((𝓕₀.quotient u u').d n (n + 1)).hom (quotientProduct μ hμF hu hu₁ hu₂ p q n h a b) =
      quotientProduct μ hμF hu hu₁ hu₂ (p + 1) q (n + 1)
          ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((𝓕₁.quotient s s').d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • quotientProduct μ hμF hu hu₁ hu₂ p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((𝓕₂.quotient t t').d q (q + 1)).hom b) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  simp only [CochainComplex.of_d, ModuleCat.hom_ofHom, quotientD_mk]
  rw [quotientProduct_mk, quotientProduct_mk, quotientProduct_mk, quotientD_mk,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  congr 1
  ext
  simp [hμ]

/-- The products of quotient complexes are compatible with the maps induced by inclusions on the
target: mapping `F^u/F^{u'} ⟶ F^v/F^{v'}` after the product into `F^u/F^{u'}` is the product into
`F^v/F^{v'}`. -/
theorem quotientMap_f_quotientProduct {s s' t t' u u' v v' : ℤ} (hu : u ≤ s + t)
    (hu₁ : u' ≤ s' + t) (hu₂ : u' ≤ s + t') (hv : v ≤ u) (hv' : v' ≤ u') (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.QuotientX s s' p) (b : 𝓕₂.QuotientX t t' q) :
    ((𝓕₀.quotientMap hv hv').f n).hom (quotientProduct μ hμF hu hu₁ hu₂ p q n h a b) =
      quotientProduct μ hμF (hv.trans hu) (hv'.trans hu₁) (hv'.trans hu₂) p q n h a b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotientProduct_mk, quotientMap_f_mk, quotientProduct_mk]
  congr 1

/-- The products of quotient complexes are compatible with the maps induced by inclusions on the
left factor: the product of the image of `a` under `F^σ/F^{σ'} ⟶ F^s/F^{s'}` is the product of
`a`. -/
theorem quotientProduct_quotientMap_f_left {σ σ' s s' t t' u u' : ℤ} (hs : s ≤ σ)
    (hs' : s' ≤ σ') (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t) (hu₂ : u' ≤ s + t') (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.QuotientX σ σ' p) (b : 𝓕₂.QuotientX t t' q) :
    quotientProduct μ hμF hu hu₁ hu₂ p q n h (((𝓕₁.quotientMap hs hs').f p).hom a) b =
      quotientProduct μ hμF (by omega) (by omega) (by omega) p q n h a b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotientMap_f_mk, quotientProduct_mk, quotientProduct_mk]
  congr 1

/-- The products of quotient complexes are compatible with the maps induced by inclusions on the
right factor: the product with the image of `b` under `F^τ/F^{τ'} ⟶ F^t/F^{t'}` is the product
with `b`. -/
theorem quotientProduct_quotientMap_f_right {τ τ' s s' t t' u u' : ℤ} (ht : t ≤ τ)
    (ht' : t' ≤ τ') (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t) (hu₂ : u' ≤ s + t') (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.QuotientX s s' p) (b : 𝓕₂.QuotientX τ τ' q) :
    quotientProduct μ hμF hu hu₁ hu₂ p q n h a (((𝓕₂.quotientMap ht ht').f q).hom b) =
      quotientProduct μ hμF (by omega) (by omega) (by omega) p q n h a b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotientMap_f_mk, quotientProduct_mk, quotientProduct_mk]
  congr 1

/-- The product of graded pieces `F^s/F^{s+1} × F^t/F^{t+1} → F^u/F^{u+1}`, `u = s + t`. -/
abbrev grProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    (𝓕₁.gr s).X p →ₗ[R] (𝓕₂.gr t).X q →ₗ[R] (𝓕₀.gr u).X n :=
  quotientProduct μ hμF hu.ge (by omega) (by omega) p q n h

/-- **The product on the first page** `E₁^{s,p} × E₁^{t,q} → E₁^{u,n}`, for `u = s + t` and
`n = p + q`, induced by a multiplicative product obeying the Leibniz rule. -/
def firstPageProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.firstPage s p →ₗ[R] 𝓕₂.firstPage t q →ₗ[R] 𝓕₀.firstPage u n :=
  moduleCatHomologyMap₂ (grProduct μ hμF s t u hu)
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega)) p q n h

/-- The product on the first page on classes: the class of the product of representing cycles of
the graded pieces. -/
@[simp]
theorem firstPageProduct_homologyπ (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (a : (𝓕₁.gr s).cycles p) (b : (𝓕₂.gr t).cycles q) :
    firstPageProduct μ hμ hμF s t u hu p q n h ((𝓕₁.gr s).homologyπ p a)
        ((𝓕₂.gr t).homologyπ q b) =
      (𝓕₀.gr u).homologyπ n (moduleCatCyclesMap₂ (grProduct μ hμF s t u hu)
        (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega)) p q n h a b) :=
  moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- **The first differential is a derivation** of the product on the first page: for `x` in
`E₁^{s,p}` and `y` in `E₁^{t,q}`,

`d₁ (x y) = (d₁ x) y + (-1)ᵖ x (d₁ y)`   in `E₁^{s+t+1,p+q+1}`. -/
theorem firstPageD_firstPageProduct {s s' t t' u u' : ℤ} (hs : s + 1 = s') (ht : t + 1 = t')
    (hu : s + t = u) (hu' : u + 1 = u') {p p' q q' n n' : ℕ} (hp : p + 1 = p') (hq : q + 1 = q')
    (h : p + q = n) (hn : n + 1 = n') (x : 𝓕₁.firstPage s p) (y : 𝓕₂.firstPage t q) :
    (𝓕₀.firstPageD u u' hu' n n' hn).hom (firstPageProduct μ hμ hμF s t u hu p q n h x y) =
      firstPageProduct μ hμ hμF s' t u' (by omega) p' q n' (by omega)
          ((𝓕₁.firstPageD s s' hs p p' hp).hom x) y +
        (-1 : ℤ) ^ p • firstPageProduct μ hμ hμF s t' u' (by omega) p q' n' (by omega) x
          ((𝓕₂.firstPageD t t' ht q q' hq).hom y) := by
  subst hs ht hu hu' hp hq h hn
  -- The products of `F^s/F^{s+2} × F^t/F^{t+2} → F^{s+t}/F^{s+t+2}` lift those of the graded
  -- pieces, and their products with elements of the kernels lie in the kernel: all three
  -- compatibilities are instances of the naturality of `quotientProduct` under `quotientMap`.
  refine δ_moduleCatHomologyMap₂ (𝓕₁.shortExact_gr s (s + 1) rfl)
    (𝓕₂.shortExact_gr t (t + 1) rfl) (𝓕₀.shortExact_gr (s + t) (s + t + 1) rfl)
    (quotientProduct μ hμF le_rfl (by omega) (by omega))
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    (grProduct μ hμF s t (s + t) rfl)
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    (grProduct μ hμF (s + 1) t (s + t + 1) (by omega))
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    (grProduct μ hμF s (t + 1) (s + t + 1) (by omega))
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    ?_ ?_ ?_ p q (p + q) rfl x y
  all_goals
    intros
    rw [quotientMap_f_quotientProduct, quotientProduct_quotientMap_f_left,
      quotientProduct_quotientMap_f_right]

include hμ in
/-- The product of two `d₁`-cycles is a `d₁`-cycle. -/
theorem firstPageProduct_mem_firstPageCycles {s t u : ℤ} (hu : s + t = u) {p q n : ℕ}
    (h : p + q = n) {x : 𝓕₁.firstPage s p} {y : 𝓕₂.firstPage t q}
    (hx : x ∈ 𝓕₁.firstPageCycles s p) (hy : y ∈ 𝓕₂.firstPageCycles t q) :
    firstPageProduct μ hμ hμF s t u hu p q n h x y ∈ 𝓕₀.firstPageCycles u n := by
  rw [mem_firstPageCycles_iff] at hx hy ⊢
  rw [firstPageD_firstPageProduct μ hμ hμF rfl rfl hu rfl rfl rfl h rfl, hx, hy]
  simp

include hμ in
/-- The product of a `d₁`-boundary with a `d₁`-cycle is a `d₁`-boundary. -/
theorem firstPageProduct_mem_firstPageBoundaries_left {s t u : ℤ} (hu : s + t = u) {p q n : ℕ}
    (h : p + q = n) {x : 𝓕₁.firstPage s p} {y : 𝓕₂.firstPage t q}
    (hx : x ∈ 𝓕₁.firstPageBoundaries s p) (hy : y ∈ 𝓕₂.firstPageCycles t q) :
    firstPageProduct μ hμ hμF s t u hu p q n h x y ∈ 𝓕₀.firstPageBoundaries u n := by
  cases p with
  | zero =>
    simp only [firstPageBoundaries_zero, Submodule.mem_bot] at hx
    simp [hx]
  | succ p =>
    obtain rfl : n = (p + q) + 1 := by omega
    obtain ⟨w, rfl⟩ := hx
    refine ⟨firstPageProduct μ hμ hμF (s - 1) t (u - 1) (by omega) p q (p + q) rfl w y, ?_⟩
    rw [firstPageD_firstPageProduct μ hμ hμF (s := s - 1) (s' := s) (t' := t + 1) (u := u - 1)
      (u' := u) (by omega) rfl (by omega) (by omega) rfl rfl rfl rfl,
      (𝓕₂.mem_firstPageCycles_iff y).1 hy]
    simp

include hμ in
/-- The product of a `d₁`-cycle with a `d₁`-boundary is a `d₁`-boundary. -/
theorem firstPageProduct_mem_firstPageBoundaries_right {s t u : ℤ} (hu : s + t = u) {p q n : ℕ}
    (h : p + q = n) {x : 𝓕₁.firstPage s p} {y : 𝓕₂.firstPage t q}
    (hx : x ∈ 𝓕₁.firstPageCycles s p) (hy : y ∈ 𝓕₂.firstPageBoundaries t q) :
    firstPageProduct μ hμ hμF s t u hu p q n h x y ∈ 𝓕₀.firstPageBoundaries u n := by
  cases q with
  | zero =>
    simp only [firstPageBoundaries_zero, Submodule.mem_bot] at hy
    simp [hy]
  | succ q =>
    obtain rfl : n = (p + q) + 1 := by omega
    obtain ⟨w, rfl⟩ := hy
    -- `d₁ (x w) = (d₁ x) w + (-1)ᵖ x (d₁ w) = (-1)ᵖ x (d₁ w)`.
    refine ⟨(-1 : ℤ) ^ p •
      firstPageProduct μ hμ hμF s (t - 1) (u - 1) (by omega) p q (p + q) rfl x w, ?_⟩
    rw [map_zsmul, firstPageD_firstPageProduct μ hμ hμF (s' := s + 1) (t := t - 1) (t' := t)
      (u := u - 1) (u' := u) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl,
      (𝓕₁.mem_firstPageCycles_iff x).1 hx, map_zero, LinearMap.zero_apply, zero_add,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The product of `d₁`-cycles `ker d₁ × ker d₁ → ker d₁`. -/
def firstPageCyclesProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.firstPageCycles s p →ₗ[R] 𝓕₂.firstPageCycles t q →ₗ[R] 𝓕₀.firstPageCycles u n :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨firstPageProduct μ hμ hμF s t u hu p q n h x y,
      firstPageProduct_mem_firstPageCycles μ hμ hμF hu h x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem coe_firstPageCyclesProduct_apply (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : 𝓕₁.firstPageCycles s p) (y : 𝓕₂.firstPageCycles t q) :
    (firstPageCyclesProduct μ hμ hμF s t u hu p q n h x y : 𝓕₀.firstPage u n) =
      firstPageProduct μ hμ hμF s t u hu p q n h x y :=
  (rfl)

/-- **The product on the second page** `E₂^{s,p} × E₂^{t,q} → E₂^{u,n}`, for `u = s + t` and
`n = p + q`, induced by the product on the first page. -/
def secondPageProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.secondPage s p →ₗ[R] 𝓕₂.secondPage t q →ₗ[R] 𝓕₀.secondPage u n :=
  LinearMap.liftQ₂ _ _
    ((firstPageCyclesProduct μ hμ hμF s t u hu p q n h).compr₂ (Submodule.mkQ _))
    (fun _ hx ↦ LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).2
      (firstPageProduct_mem_firstPageBoundaries_left μ hμ hμF hu h hx y.property))
    (fun _ hy ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2
      (firstPageProduct_mem_firstPageBoundaries_right μ hμ hμF hu h x.property hy))

/-- The product on the second page on classes: the class of the product on the first page of
representing `d₁`-cycles. -/
@[simp]
theorem secondPageProduct_mk (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : 𝓕₁.firstPageCycles s p) (y : 𝓕₂.firstPageCycles t q) :
    secondPageProduct μ hμ hμF s t u hu p q n h
        (Submodule.Quotient.mk x : 𝓕₁.secondPage s p)
        (Submodule.Quotient.mk y : 𝓕₂.secondPage t q) =
      (Submodule.Quotient.mk ⟨firstPageProduct μ hμ hμF s t u hu p q n h x y,
        firstPageProduct_mem_firstPageCycles μ hμ hμF hu h x.property y.property⟩ :
        𝓕₀.secondPage u n) :=
  (rfl)

end Product

end SubmoduleFiltration

end CochainComplex
