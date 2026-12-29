/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Detection
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.Cup

/-!
# The abutment of the multiplicative Serre spectral sequence

Let `p : E ⟶ B` be a continuous map. The filtration by the simplicial degree `s` of the total
complex of Dress's bicomplex `Cᵗ(simplexLifts p s; M)` gives a spectral sequence with products
(`TopCat.Hom.simplexLiftsPairing`), and the quasi-isomorphism `TopCat.Hom.simplexLiftsTotalπ`
identifies the cohomology of the total complex with `H^•(E; M)`. This file transports the filtration
to `H^•(E; M)` and identifies the limit of the spectral sequence, with its products.

* The **Dress filtration** `F^s Hⁿ(E; M)` (`TopCat.Hom.dressFiltration`) is decreasing, equal to
  `Hⁿ(E; M)` for `s ≤ 0` and to zero for `s > n`. For a Serre fibration, it is the filtration on
  the abutment of the Serre spectral sequence.
* The cup product maps `F^s Hᵃ(E; M) × F^{s'} Hᵇ(E; N)` to `F^{s+s'} H^{a+b}(E; P)`
  (`TopCat.Hom.singularCup_mem_dressFiltration`), so it induces products of the graded pieces
  `gr^s Hⁿ(E; M) = F^s / F^{s+1}` (`TopCat.Hom.dressGrProduct`).
* In filtration degree `s` and total degree `n`, page `r` is `gr^s Hⁿ(E; M)` as soon as `s < r` and
  `n + 1 < s + r` (`TopCat.Hom.pageEquivDressGr`). The product on such a page is the one induced by
  the cup product of `E` (`TopCat.Hom.pageEquivDressGr_pageProduct`).

These statements hold for every continuous map. If `p` is a Serre fibration, the second page is
`E₂^{s,s+t} ≅ Hˢ(B; Hᵗ(F; M))`, and this file also describes the passage from it to `H^•(E; M)`
without the intermediate pages. A class `ξ ∈ H^{s+t}(E; M)` is **detected** by
`α ∈ Hˢ(B; Hᵗ(F; M))` (`TauCeti.TopCat.IsDressDetectedBy`) if a cocycle of filtration `s` represents
both of them.

* Every class of `F^s H^{s+t}(E; M)` is detected by some `α`
  (`TauCeti.TopCat.exists_isDressDetectedBy_iff`), and those detected by `0` are the classes of
  `F^{s+1} H^{s+t}(E; M)` (`TauCeti.TopCat.isDressDetectedBy_zero_iff`).
* If `ξ` is detected by `α ∈ Hˢ(B; Hᵗ(F; M))` and `η` by `β ∈ H^{s'}(B; H^{t'}(F; N))`, then
  `ξ ⌣ η` is detected by `(-1)^{t s'} α ⌣ β`, the cup product with local coefficients
  (`TauCeti.TopCat.IsDressDetectedBy.cup`).
* The filtration does not jump where the second page vanishes
  (`TauCeti.TopCat.dressFiltration_eq_succ_of_subsingleton`). In particular a cup product of
  classes of filtrations `s` and `s'` vanishes if `Hⁱ(B; Hʲ(F; P)) = 0` for all `i ≥ s + s'` in its
  total degree (`TauCeti.TopCat.singularCup_eq_zero_of_subsingleton`).

The ring `k` lies in the universe of the morphisms of `C` for the products, as in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.Cup`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505,
  Chapter II.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, Theorem 1.14 and the
  multiplicative structure of the cohomological Serre spectral sequence after it.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti MonoidalCategory HomologicalComplex₂
  ComplexShape CochainComplex.SubmoduleFiltration

universe w v u

namespace TopCat.Hom

variable {E B : TopCat.{w}} (p : E ⟶ B)

/-! ### The Dress filtration -/

section Filtration

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [CommRing k] [Linear k C] (M : C)

/-- **The Dress filtration** `F^s Hⁿ(E; M)` of the cohomology of the source of a continuous map
`p : E ⟶ B`: the classes represented in the total complex of Dress's bicomplex
`Cᵗ(simplexLifts p s'; M)` by a cocycle with components in the columns `s' ≥ s`. For a Serre
fibration, it is the filtration on the abutment of the Serre spectral sequence. -/
def dressFiltration (s : ℤ) (n : ℕ) : Submodule k (E.singularCohomology R k M n) :=
  ((p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n).map
    (p.simplexLiftsTotalHomologyEquiv R k M n).toLinearMap

variable {R k M} in
/-- The Dress filtration corresponds to the filtration of the cohomology of the total complex. -/
@[simp]
lemma simplexLiftsTotalHomologyEquiv_mem_dressFiltration_iff {s : ℤ} {n : ℕ}
    {x : ((p.simplexLiftsBicomplex R k M).total (up ℕ)).homology n} :
    p.simplexLiftsTotalHomologyEquiv R k M n x ∈ p.dressFiltration R k M s n ↔
      x ∈ (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n :=
  (p.simplexLiftsTotalHomologyEquiv R k M n).injective.mem_set_image

variable {R k M} in
/-- Membership in the Dress filtration, on the cohomology of the total complex. -/
lemma mem_dressFiltration_iff {s : ℤ} {n : ℕ} {ξ : E.singularCohomology R k M n} :
    ξ ∈ p.dressFiltration R k M s n ↔ (p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ ∈
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n := by
  rw [← p.simplexLiftsTotalHomologyEquiv_mem_dressFiltration_iff, LinearEquiv.apply_symm_apply]

/-- The Dress filtration is decreasing. -/
lemma dressFiltration_antitone (n : ℕ) : Antitone fun s ↦ p.dressFiltration R k M s n :=
  fun _ _ h ↦ Submodule.map_mono (homologyFiltration_le_homologyFiltration _ h n)

/-- The Dress filtration is exhaustive: `F^s Hⁿ(E; M) = Hⁿ(E; M)` for `s ≤ 0`. -/
lemma dressFiltration_eq_top_of_nonpos {s : ℤ} (hs : s ≤ 0) (n : ℕ) :
    p.dressFiltration R k M s n = ⊤ := by
  rw [dressFiltration, homologyFiltration_eq_top_of_F_eq_top _
    (totalColumnFiltration_F_eq_top_of_nonpos _ hs n), Submodule.map_top]
  exact LinearEquiv.range _

/-- The Dress filtration is finite: `F^s Hⁿ(E; M) = 0` for `s > n`. -/
lemma dressFiltration_eq_bot_of_lt {s : ℤ} {n : ℕ} (hs : n < s) :
    p.dressFiltration R k M s n = ⊥ := by
  rw [dressFiltration, homologyFiltration_eq_bot_of_F_eq_bot _
    (totalColumnFiltration_F_eq_bot_of_lt _ hs), Submodule.map_bot]

/-- The **graded piece** `gr^s Hⁿ(E; M) = F^s Hⁿ(E; M) / F^{s+1} Hⁿ(E; M)` of the Dress
filtration. -/
abbrev dressGr (s : ℤ) (n : ℕ) : Type v :=
  p.dressFiltration R k M s n ⧸
    (p.dressFiltration R k M (s + 1) n).comap (p.dressFiltration R k M s n).subtype

/-- The graded pieces of the cohomology of the total complex are those of the Dress filtration. -/
def homologyGrEquivDressGr (s : ℤ) (n : ℕ) :
    (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyGr s n ≃ₗ[k]
      p.dressGr R k M s n :=
  Submodule.Quotient.equiv _ _ ((p.simplexLiftsTotalHomologyEquiv R k M n).submoduleMap _) (by
    ext ⟨_, x, hx, rfl⟩
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, congrArg Subtype.val hzy⟩
    · exact fun hy ↦ ⟨⟨x, hx⟩, p.simplexLiftsTotalHomologyEquiv_mem_dressFiltration_iff.1 hy, rfl⟩)

/-- The comparison of graded pieces is induced by `TopCat.Hom.simplexLiftsTotalHomologyEquiv`. -/
@[simp]
lemma homologyGrEquivDressGr_mk (s : ℤ) (n : ℕ)
    (x : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n) :
    p.homologyGrEquivDressGr R k M s n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨p.simplexLiftsTotalHomologyEquiv R k M n x,
        p.simplexLiftsTotalHomologyEquiv_mem_dressFiltration_iff.2 x.property⟩ :=
  (rfl)

/-- **The limit of the spectral sequence**: page `r` is the graded piece `gr^s Hⁿ(E; M)` of the
Dress filtration in filtration degree `s < r` and total degree `n < s + r - 1`, where no
differential `d_{r'}`, `r' ≥ r`, enters or leaves. -/
def pageEquivDressGr {r s : ℤ} {n : ℕ} (hs : s < r) (hn : n + 1 < s + r) :
    (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s n ≃ₗ[k]
      p.dressGr R k M s n :=
  pageEquivHomologyGr _ (totalColumnFiltration_F_inf_map_d_eq_bot _ hn)
      ((filtrationBoundaries_le_almostBoundaries _ fun m _ ↦
        totalColumnFiltration_F_eq_top_of_nonpos _ (by omega) m).trans le_sup_right) ≪≫ₗ
    p.homologyGrEquivDressGr R k M s n

variable {R k M} in
/-- The identification of the limit page with the graded piece of the Dress filtration sends `e` to
the class of `ξ` exactly when `ξ` is detected by `e`. -/
theorem pageEquivDressGr_eq_mk_iff {r s : ℤ} {n : ℕ} (hs : s < r) (hn : n + 1 < s + r)
    (e : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s n)
    (ξ : p.dressFiltration R k M s n) :
    p.pageEquivDressGr R k M hs hn e = Submodule.Quotient.mk ξ ↔
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy r s n
        ((p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ) e := by
  obtain ⟨ξ, hξ⟩ := ξ
  obtain ⟨x, rfl⟩ := (p.simplexLiftsTotalHomologyEquiv R k M n).surjective ξ
  have hx := p.simplexLiftsTotalHomologyEquiv_mem_dressFiltration_iff.1 hξ
  simp only [LinearEquiv.symm_apply_apply]
  rw [pageEquivDressGr, LinearEquiv.trans_apply, coe_pageEquivHomologyGr,
    ← p.homologyGrEquivDressGr_mk R k M s n ⟨x, hx⟩, EmbeddingLike.apply_eq_iff_eq]
  exact (isDetectedBy_iff_pageToHomologyGr_eq (totalColumnFiltration_F_inf_map_d_eq_bot _ hn)
    ⟨x, hx⟩ e).symm

end Filtration

/-! ### Cup products and the Dress filtration -/

section Cup

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type v) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

/-- **The cup product respects the Dress filtration**:
`F^s Hᵃ(E; M) ⌣ F^{s'} Hᵇ(E; N) ⊆ F^{s''} H^{a+b}(E; P)` for `s'' ≤ s + s'`. -/
theorem singularCup_mem_dressFiltration {s s' s'' : ℤ} (hs : s'' ≤ s + s') {a b n : ℕ}
    (h : a + b = n) {ξ : E.singularCohomology R k M a} {η : E.singularCohomology S k N b}
    (hξ : ξ ∈ p.dressFiltration R k M s a) (hη : η ∈ p.dressFiltration S k N s' b) :
    E.singularCup k u μ a b n h ξ η ∈ p.dressFiltration T k P s'' n := by
  obtain ⟨x, hx, rfl⟩ := hξ
  obtain ⟨y, hy, rfl⟩ := hη
  exact ⟨_, moduleCatHomologyMap₂_mem_homologyFiltration _ (p.simplexLiftsPairing k u μ).d_total
    (fun _ _ _ _ _ h _ _ ↦ (p.simplexLiftsPairing k u μ).total_mem h) hs h hx hy,
    p.simplexLiftsTotalHomologyEquiv_homologyProduct k u μ a b n h x y⟩

/-- The cup product `F^s Hᵃ(E; M) × F^{s'} Hᵇ(E; N) → F^{s''} Hⁿ(E; P)` of the Dress filtrations,
for `s'' ≤ s + s'`. -/
def dressFiltrationProduct {s s' s'' : ℤ} (hs : s'' ≤ s + s') (a b n : ℕ) (h : a + b = n) :
    p.dressFiltration R k M s a →ₗ[k] p.dressFiltration S k N s' b →ₗ[k]
      p.dressFiltration T k P s'' n :=
  ((E.singularCup k u μ a b n h).domRestrict₁₂ _ _).codRestrict₂ (Submodule.subtype _)
    (Submodule.subtype_injective _) fun ξ η ↦
      ⟨⟨_, p.singularCup_mem_dressFiltration k u μ hs h ξ.property η.property⟩, rfl⟩

/-- The product of the Dress filtrations is the cup product of the underlying classes. -/
@[simp]
lemma coe_dressFiltrationProduct_apply {s s' s'' : ℤ} (hs : s'' ≤ s + s') (a b n : ℕ)
    (h : a + b = n) (ξ : p.dressFiltration R k M s a) (η : p.dressFiltration S k N s' b) :
    (p.dressFiltrationProduct k u μ hs a b n h ξ η : E.singularCohomology T k P n) =
      E.singularCup k u μ a b n h ξ η :=
  LinearMap.codRestrict₂_apply (M₂ := p.dressFiltration S k N s' b) (i := Submodule.subtype _) _ _ _
    ξ η

/-- **The product of the graded pieces of the Dress filtration**
`gr^s Hᵃ(E; M) × gr^{s'} Hᵇ(E; N) → gr^{s''} Hⁿ(E; P)`, for `s'' = s + s'` and `n = a + b`, induced
by the cup product of `E`. -/
def dressGrProduct (s s' s'' : ℤ) (hs : s + s' = s'') (a b n : ℕ) (h : a + b = n) :
    p.dressGr R k M s a →ₗ[k] p.dressGr S k N s' b →ₗ[k] p.dressGr T k P s'' n :=
  LinearMap.liftQ₂ _ _
    ((p.dressFiltrationProduct k u μ hs.ge a b n h).compr₂ (Submodule.mkQ _))
    (fun ξ hξ ↦ LinearMap.ext fun η ↦ (Submodule.Quotient.mk_eq_zero _).2 <| by
      rw [Submodule.mem_comap, Submodule.coe_subtype, coe_dressFiltrationProduct_apply]
      exact p.singularCup_mem_dressFiltration k u μ (by omega) h hξ η.property)
    (fun η hη ↦ LinearMap.ext fun ξ ↦ (Submodule.Quotient.mk_eq_zero _).2 <| by
      rw [Submodule.mem_comap, Submodule.coe_subtype, coe_dressFiltrationProduct_apply]
      exact p.singularCup_mem_dressFiltration k u μ (by omega) h ξ.property hη)

/-- The product of the graded pieces on classes is the class of the cup product. -/
@[simp]
lemma dressGrProduct_mk (s s' s'' : ℤ) (hs : s + s' = s'') (a b n : ℕ) (h : a + b = n)
    (ξ : p.dressFiltration R k M s a) (η : p.dressFiltration S k N s' b) :
    p.dressGrProduct k u μ s s' s'' hs a b n h (Submodule.Quotient.mk ξ)
        (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (p.dressFiltrationProduct k u μ hs.ge a b n h ξ η) :=
  (rfl)

/-- **Detection is multiplicative on the cohomology of `E`**: if `e` detects the class of the total
complex corresponding to `ξ` and `e'` the one corresponding to `η`, then the product of `e` and `e'`
on page `r` detects the class corresponding to `ξ ⌣ η`. -/
theorem isDetectedBy_symm_singularCup_pageProduct {r s s' s'' : ℤ} (hs : s + s' = s'')
    {a b n : ℕ} (h : a + b = n) {ξ : E.singularCohomology R k M a}
    {η : E.singularCohomology S k N b}
    {e : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s a}
    {e' : (p.simplexLiftsBicomplex S k N).totalColumnFiltration.page r s' b}
    (hξ : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy r s a
      ((p.simplexLiftsTotalHomologyEquiv R k M a).symm ξ) e)
    (hη : (p.simplexLiftsBicomplex S k N).totalColumnFiltration.IsDetectedBy r s' b
      ((p.simplexLiftsTotalHomologyEquiv S k N b).symm η) e') :
    (p.simplexLiftsBicomplex T k P).totalColumnFiltration.IsDetectedBy r s'' n
      ((p.simplexLiftsTotalHomologyEquiv T k P n).symm (E.singularCup k u μ a b n h ξ η))
      ((p.simplexLiftsPairing k u μ).pageProduct r s s' s'' hs a b n h e e') := by
  convert hξ.product (p.simplexLiftsPairing k u μ).total (p.simplexLiftsPairing k u μ).d_total
    (fun _ _ _ _ _ h _ _ ↦ (p.simplexLiftsPairing k u μ).total_mem h) hs h hη
  rw [LinearEquiv.symm_apply_eq, simplexLiftsTotalHomologyEquiv_homologyProduct,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **The product on the limit page is induced by the cup product of `E`**: where the pages have
stopped changing, the identification of page `r` with the graded pieces of the Dress filtration
carries the product of the spectral sequence to the product induced by the cup product. -/
theorem pageEquivDressGr_pageProduct {r s s' s'' : ℤ} (hs : s + s' = s'') {a b n : ℕ}
    (h : a + b = n) (h₁ : s < r) (h₁' : a + 1 < s + r) (h₂ : s' < r) (h₂' : b + 1 < s' + r)
    (h₀ : s'' < r) (h₀' : n + 1 < s'' + r)
    (x : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s a)
    (y : (p.simplexLiftsBicomplex S k N).totalColumnFiltration.page r s' b) :
    p.pageEquivDressGr T k P h₀ h₀'
        ((p.simplexLiftsPairing k u μ).pageProduct r s s' s'' hs a b n h x y) =
      p.dressGrProduct k u μ s s' s'' hs a b n h (p.pageEquivDressGr R k M h₁ h₁' x)
        (p.pageEquivDressGr S k N h₂ h₂' y) := by
  obtain ⟨ξ, hξ⟩ := Submodule.mkQ_surjective _ (p.pageEquivDressGr R k M h₁ h₁' x)
  obtain ⟨η, hη⟩ := Submodule.mkQ_surjective _ (p.pageEquivDressGr S k N h₂ h₂' y)
  rw [← hξ, ← hη, Submodule.mkQ_apply, Submodule.mkQ_apply, dressGrProduct_mk,
    pageEquivDressGr_eq_mk_iff, coe_dressFiltrationProduct_apply]
  exact p.isDetectedBy_symm_singularCup_pageProduct k u μ hs h
    ((p.pageEquivDressGr_eq_mk_iff h₁ h₁' x ξ).1 hξ.symm)
    ((p.pageEquivDressGr_eq_mk_iff h₂ h₂' y η).1 hη.symm)

end Cup

end TopCat.Hom

/-! ### Detection on the second page of a Serre fibration -/

namespace TauCeti.TopCat

open LocalCoefficientSystem

variable {E B : TopCat.{w}} {p : E ⟶ B} (hp : serreFibrations p)

section Detection

variable {A : Type*} [Ring A] (R : ModuleCat.{w} A) (k : Type*) [CommRing k]
  [Linear k (ModuleCat.{w} A)] (M : ModuleCat.{w} A) (s t n : ℕ) (h : s + t = n)

/-- For a Serre fibration `p : E ⟶ B`, a class `ξ ∈ H^{s+t}(E; M)` is **detected** by
`α ∈ Hˢ(B; Hᵗ(F; M))` if a cocycle of filtration `s` represents `ξ` in the cohomology of `E` and `α`
on the second page of the Serre spectral sequence. -/
def IsDressDetectedBy (ξ : E.singularCohomology R k M n)
    (α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s) : Prop :=
  (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy 2 s n
    ((p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ) (cohomologyEquivPageTwo hp R k M s t n h α)

variable {hp R k M s t n h}

/-- A class of `H^{s+t}(E; M)` is detected by an element of `Hˢ(B; Hᵗ(F; M))` exactly when the class
of the total complex to which it corresponds is detected by the corresponding element of the second
page. -/
lemma isDressDetectedBy_iff {ξ : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s} :
    IsDressDetectedBy hp R k M s t n h ξ α ↔
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy 2 s n
        ((p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ)
        (cohomologyEquivPageTwo hp R k M s t n h α) :=
  Iff.rfl

variable (hp h) in
/-- The classes of `H^{s+t}(E; M)` detected by some element of `Hˢ(B; Hᵗ(F; M))` are those of
filtration `s`. -/
theorem exists_isDressDetectedBy_iff {ξ : E.singularCohomology R k M n} :
    (∃ α, IsDressDetectedBy hp R k M s t n h ξ α) ↔ ξ ∈ p.dressFiltration R k M s n :=
  ((cohomologyEquivPageTwo hp R k M s t n h).surjective.exists
    (p := (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy 2 s n _)).symm.trans
      (exists_isDetectedBy_iff.trans p.mem_dressFiltration_iff.symm)

/-- A class detected by an element of `Hˢ(B; Hᵗ(F; M))` has filtration `s`. -/
lemma IsDressDetectedBy.mem_dressFiltration {ξ : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsDressDetectedBy hp R k M s t n h ξ α) : ξ ∈ p.dressFiltration R k M s n :=
  (exists_isDressDetectedBy_iff hp h).1 ⟨α, hξ⟩

/-- The classes of `H^{s+t}(E; M)` detected by `0 ∈ Hˢ(B; Hᵗ(F; M))` are those of filtration
`s + 1`. -/
@[simp]
theorem isDressDetectedBy_zero_iff {ξ : E.singularCohomology R k M n} :
    IsDressDetectedBy hp R k M s t n h ξ 0 ↔ ξ ∈ p.dressFiltration R k M (s + 1) n := by
  rw [isDressDetectedBy_iff, map_zero, isDetectedBy_zero_iff, p.mem_dressFiltration_iff]

/-- Detection on the second page is compatible with sums. -/
lemma IsDressDetectedBy.add {ξ ξ' : E.singularCohomology R k M n}
    {α α' : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsDressDetectedBy hp R k M s t n h ξ α) (hξ' : IsDressDetectedBy hp R k M s t n h ξ' α') :
    IsDressDetectedBy hp R k M s t n h (ξ + ξ') (α + α') := by
  rw [isDressDetectedBy_iff, map_add, map_add]
  exact CochainComplex.SubmoduleFiltration.IsDetectedBy.add hξ hξ'

/-- Detection on the second page is compatible with differences. -/
lemma IsDressDetectedBy.sub {ξ ξ' : E.singularCohomology R k M n}
    {α α' : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsDressDetectedBy hp R k M s t n h ξ α) (hξ' : IsDressDetectedBy hp R k M s t n h ξ' α') :
    IsDressDetectedBy hp R k M s t n h (ξ - ξ') (α - α') := by
  rw [isDressDetectedBy_iff, map_sub, map_sub]
  exact CochainComplex.SubmoduleFiltration.IsDetectedBy.sub hξ hξ'

/-- Detection on the second page is compatible with scalar multiplication. -/
lemma IsDressDetectedBy.smul {ξ : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsDressDetectedBy hp R k M s t n h ξ α) (c : k) :
    IsDressDetectedBy hp R k M s t n h (c • ξ) (c • α) := by
  rw [isDressDetectedBy_iff, map_smul, map_smul]
  exact CochainComplex.SubmoduleFiltration.IsDetectedBy.smul hξ c

/-- An element of `Hˢ(B; Hᵗ(F; M))` determines the classes it detects up to filtration `s + 1`. -/
theorem IsDressDetectedBy.iff_sub_mem {ξ ξ' : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsDressDetectedBy hp R k M s t n h ξ α) :
    IsDressDetectedBy hp R k M s t n h ξ' α ↔ ξ' - ξ ∈ p.dressFiltration R k M (s + 1) n := by
  rw [isDressDetectedBy_iff, CochainComplex.SubmoduleFiltration.IsDetectedBy.iff_sub_mem hξ,
    ← map_sub, p.mem_dressFiltration_iff]

variable (hp h) in
include h in
/-- **The Dress filtration does not jump where the second page vanishes**: if `Hˢ(B; Hᵗ(F; M)) = 0`,
then `F^s H^{s+t}(E; M) = F^{s+1} H^{s+t}(E; M)`. -/
theorem dressFiltration_eq_succ_of_subsingleton
    [Subsingleton (cohomology (serreFiberCohomologyLocalSystem hp R k M t) s)] :
    p.dressFiltration R k M s n = p.dressFiltration R k M (s + 1) n := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (p.dressFiltration_antitone R k M n (by omega))
  obtain ⟨α, hα⟩ := (exists_isDressDetectedBy_iff hp h).2 hξ
  rwa [Subsingleton.elim α 0, isDressDetectedBy_zero_iff] at hα

variable (hp) in
/-- If `Hⁱ(B; Hʲ(F; M)) = 0` for all `i ≥ s` with `i + j = n`, then `F^s Hⁿ(E; M) = 0`. -/
theorem dressFiltration_eq_bot_of_subsingleton {s n : ℕ}
    (H : ∀ i j : ℕ, i + j = n → s ≤ i →
      Subsingleton (cohomology (serreFiberCohomologyLocalSystem hp R k M j) i)) :
    p.dressFiltration R k M s n = ⊥ := by
  by_cases hs : n < s
  · exact p.dressFiltration_eq_bot_of_lt R k M (by exact_mod_cast hs)
  · have := H s (n - s) (by omega) le_rfl
    rw [dressFiltration_eq_succ_of_subsingleton hp (show s + (n - s) = n by omega)]
    exact_mod_cast dressFiltration_eq_bot_of_subsingleton (s := s + 1)
      fun i j hij hi ↦ H i j hij (by omega)
termination_by n + 1 - s

end Detection

section Cup

variable {A : Type w} [CommRing A] {R S T M N P : ModuleCat.{w} A} (k : Type w) [CommRing k]
  [Linear k (ModuleCat.{w} A)] [MonoidalLinear k (ModuleCat.{w} A)] (v : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

variable {hp} in
/-- **The cup product of `E` and the product of the second page.** If `ξ ∈ H^{s+t}(E; M)` is
detected by `α ∈ Hˢ(B; Hᵗ(F; M))` and `η ∈ H^{s'+t'}(E; N)` by `β ∈ H^{s'}(B; H^{t'}(F; N))`, then
`ξ ⌣ η` is detected by `(-1)^{t s'}` times the cup product of `α` and `β` with local
coefficients. -/
theorem IsDressDetectedBy.cup {s t s' t' s'' t'' a b n : ℕ} (h : a + b = n) {ha : s + t = a}
    {hb : s' + t' = b} (hs : s + s' = s'') (ht : t + t' = t'')
    {ξ : E.singularCohomology R k M a} {η : E.singularCohomology S k N b}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    {β : cohomology (serreFiberCohomologyLocalSystem hp S k N t') s'}
    (hξ : IsDressDetectedBy hp R k M s t a ha ξ α)
    (hη : IsDressDetectedBy hp S k N s' t' b hb η β) :
    IsDressDetectedBy hp T k P s'' t'' n (by omega) (E.singularCup k v μ a b n h ξ η)
      ((-1 : ℤ) ^ (t * s') •
        cup.{w, w} (serreFiberCohomologyLocalSystemCup hp k v μ t t' t'' ht) s s' s'' hs α β) := by
  rw [isDressDetectedBy_iff, map_zsmul,
    ← simplexLiftsPairing_pageProduct_cohomologyEquivPageTwo hp k v μ h ha hb hs ht α β]
  exact p.isDetectedBy_symm_singularCup_pageProduct k v μ (s'' := s'') (by omega) h hξ hη

/-- **Vanishing of cup products by filtration.** If `Hⁱ(B; Hʲ(F; P)) = 0` for all `i ≥ s + s'` with
`i + j = n`, the cup product of a class of filtration `s` and a class of filtration `s'` of total
degree `n` vanishes. -/
theorem singularCup_eq_zero_of_subsingleton {s s' a b n : ℕ} (h : a + b = n)
    (H : ∀ i j : ℕ, i + j = n → s + s' ≤ i →
      Subsingleton (cohomology (serreFiberCohomologyLocalSystem hp T k P j) i))
    {ξ : E.singularCohomology R k M a} {η : E.singularCohomology S k N b}
    (hξ : ξ ∈ p.dressFiltration R k M s a) (hη : η ∈ p.dressFiltration S k N s' b) :
    E.singularCup k v μ a b n h ξ η = 0 := by
  have := p.singularCup_mem_dressFiltration k v μ (s'' := (s + s' : ℕ)) (by push_cast; rfl) h hξ hη
  rwa [dressFiltration_eq_bot_of_subsingleton hp H, Submodule.mem_bot] at this

end Cup

end TauCeti.TopCat
