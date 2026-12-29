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

* The **Serre filtration** `F^s Hⁿ(E; M)` (`TopCat.Hom.serreFiltration`) is decreasing, equal to
  `Hⁿ(E; M)` for `s ≤ 0` and to zero for `s > n`.
* The cup product maps `F^s Hᵃ(E; M) × F^{s'} Hᵇ(E; N)` to `F^{s+s'} H^{a+b}(E; P)`
  (`TopCat.Hom.singularCup_mem_serreFiltration`), so it induces products of the graded pieces
  `gr^s Hⁿ(E; M) = F^s / F^{s+1}` (`TopCat.Hom.serreGrProduct`).
* In filtration degree `s` and total degree `n`, page `r` is `gr^s Hⁿ(E; M)` as soon as `s < r` and
  `n + 1 < s + r` (`TopCat.Hom.pageEquivSerreGr`). The product on such a page is the one induced by
  the cup product of `E` (`TopCat.Hom.pageEquivSerreGr_pageProduct`).

These statements hold for every continuous map. If `p` is a Serre fibration, the second page is
`E₂^{s,s+t} ≅ Hˢ(B; Hᵗ(F; M))`, and this file also describes the passage from it to `H^•(E; M)`
without the intermediate pages. A class `ξ ∈ H^{s+t}(E; M)` is **detected** by
`α ∈ Hˢ(B; Hᵗ(F; M))` (`TauCeti.TopCat.IsSerreDetectedBy`) if a cocycle of filtration `s` represents
both of them.

* Every class of `F^s H^{s+t}(E; M)` is detected by some `α`
  (`TauCeti.TopCat.exists_isSerreDetectedBy_iff`), and those detected by `0` are the classes of
  `F^{s+1} H^{s+t}(E; M)` (`TauCeti.TopCat.isSerreDetectedBy_zero_iff`).
* If `ξ` is detected by `α ∈ Hˢ(B; Hᵗ(F; M))` and `η` by `β ∈ H^{s'}(B; H^{t'}(F; N))`, then
  `ξ ⌣ η` is detected by `(-1)^{t s'} α ⌣ β`, the cup product with local coefficients
  (`TauCeti.TopCat.IsSerreDetectedBy.cup`).
* The filtration does not jump where the second page vanishes
  (`TauCeti.TopCat.serreFiltration_eq_succ_of_subsingleton`). In particular a cup product of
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

/-! ### The Serre filtration -/

section Filtration

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [CommRing k] [Linear k C] (M : C)

/-- The isomorphism from the cohomology of the total complex of Dress's bicomplex to the cohomology
of `E` induced by `TopCat.Hom.simplexLiftsTotalπ`. -/
def simplexLiftsTotalHomologyEquiv (n : ℕ) :
    ((p.simplexLiftsBicomplex R k M).total (up ℕ)).homology n ≃ₗ[k]
      E.singularCohomology R k M n :=
  (asIso (HomologicalComplex.homologyMap (p.simplexLiftsTotalπ R k M) n)).toLinearEquiv

/-- The isomorphism with the cohomology of `E` is the map induced by
`TopCat.Hom.simplexLiftsTotalπ`. -/
lemma simplexLiftsTotalHomologyEquiv_apply (n : ℕ)
    (x : ((p.simplexLiftsBicomplex R k M).total (up ℕ)).homology n) :
    p.simplexLiftsTotalHomologyEquiv R k M n x =
      HomologicalComplex.homologyMap (p.simplexLiftsTotalπ R k M) n x :=
  (rfl)

/-- **The Serre filtration** `F^s Hⁿ(E; M)` of the cohomology of the source of a continuous map
`p : E ⟶ B`: the classes represented in the total complex of Dress's bicomplex
`Cᵗ(simplexLifts p s'; M)` by a cocycle with components in the columns `s' ≥ s`. -/
def serreFiltration (s : ℤ) (n : ℕ) : Submodule k (E.singularCohomology R k M n) :=
  ((p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n).map
    (p.simplexLiftsTotalHomologyEquiv R k M n).toLinearMap

variable {R k M} in
/-- The Serre filtration corresponds to the filtration of the cohomology of the total complex. -/
@[simp]
lemma simplexLiftsTotalHomologyEquiv_mem_serreFiltration_iff {s : ℤ} {n : ℕ}
    {x : ((p.simplexLiftsBicomplex R k M).total (up ℕ)).homology n} :
    p.simplexLiftsTotalHomologyEquiv R k M n x ∈ p.serreFiltration R k M s n ↔
      x ∈ (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n :=
  (p.simplexLiftsTotalHomologyEquiv R k M n).injective.mem_set_image

/-- The Serre filtration is decreasing. -/
lemma serreFiltration_antitone (n : ℕ) : Antitone fun s ↦ p.serreFiltration R k M s n :=
  fun _ _ h ↦ Submodule.map_mono (homologyFiltration_le_homologyFiltration _ h n)

/-- The Serre filtration is exhaustive: `F^s Hⁿ(E; M) = Hⁿ(E; M)` for `s ≤ 0`. -/
lemma serreFiltration_eq_top_of_nonpos {s : ℤ} (hs : s ≤ 0) (n : ℕ) :
    p.serreFiltration R k M s n = ⊤ := by
  rw [serreFiltration, homologyFiltration_eq_top_of_F_eq_top _
    (totalColumnFiltration_F_eq_top_of_nonpos _ hs n), Submodule.map_top]
  exact LinearEquiv.range _

/-- The Serre filtration is finite: `F^s Hⁿ(E; M) = 0` for `s > n`. -/
lemma serreFiltration_eq_bot_of_lt {s : ℤ} {n : ℕ} (hs : n < s) :
    p.serreFiltration R k M s n = ⊥ := by
  rw [serreFiltration, homologyFiltration_eq_bot_of_F_eq_bot _
    (totalColumnFiltration_F_eq_bot_of_lt _ hs), Submodule.map_bot]

/-- The **graded piece** `gr^s Hⁿ(E; M) = F^s Hⁿ(E; M) / F^{s+1} Hⁿ(E; M)` of the Serre
filtration. -/
abbrev serreGr (s : ℤ) (n : ℕ) : Type v :=
  p.serreFiltration R k M s n ⧸
    (p.serreFiltration R k M (s + 1) n).comap (p.serreFiltration R k M s n).subtype

/-- The graded pieces of the cohomology of the total complex are those of the Serre filtration. -/
def homologyGrEquivSerreGr (s : ℤ) (n : ℕ) :
    (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyGr s n ≃ₗ[k]
      p.serreGr R k M s n :=
  Submodule.Quotient.equiv _ _ ((p.simplexLiftsTotalHomologyEquiv R k M n).submoduleMap _) (by
    ext ⟨_, x, hx, rfl⟩
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, congrArg Subtype.val hzy⟩
    · exact fun hy ↦ ⟨⟨x, hx⟩, p.simplexLiftsTotalHomologyEquiv_mem_serreFiltration_iff.1 hy, rfl⟩)

/-- The comparison of graded pieces is induced by `TopCat.Hom.simplexLiftsTotalHomologyEquiv`. -/
@[simp]
lemma homologyGrEquivSerreGr_mk (s : ℤ) (n : ℕ)
    (x : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n) :
    p.homologyGrEquivSerreGr R k M s n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨p.simplexLiftsTotalHomologyEquiv R k M n x,
        p.simplexLiftsTotalHomologyEquiv_mem_serreFiltration_iff.2 x.property⟩ :=
  (rfl)

variable {R k M} in
/-- No differential `d_{r'}`, `r' ≥ r`, leaves the position `(s, n)` when `n + 1 < s + r`. -/
private lemma F_inf_map_eq_bot {r s : ℤ} {n : ℕ} (h : n + 1 < s + r) :
    (p.simplexLiftsBicomplex R k M).totalColumnFiltration.F (s + r) (n + 1) ⊓
      ((p.simplexLiftsBicomplex R k M).totalColumnFiltration.F s n).map
        (((p.simplexLiftsBicomplex R k M).total (up ℕ)).d n (n + 1)).hom = ⊥ := by
  rw [totalColumnFiltration_F_eq_bot_of_lt _ (by push_cast; omega), bot_inf_eq]

/-- **The limit of the spectral sequence**: page `r` is the graded piece `gr^s Hⁿ(E; M)` of the
Serre filtration in filtration degree `s < r` and total degree `n < s + r - 1`, where no
differential `d_{r'}`, `r' ≥ r`, enters or leaves. -/
def pageEquivSerreGr {r s : ℤ} {n : ℕ} (hs : s < r) (hn : n + 1 < s + r) :
    (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s n ≃ₗ[k]
      p.serreGr R k M s n :=
  pageEquivHomologyGr _ (p.F_inf_map_eq_bot hn)
      ((filtrationBoundaries_le_almostBoundaries _ fun m _ ↦
        totalColumnFiltration_F_eq_top_of_nonpos _ (by omega) m).trans le_sup_right) ≪≫ₗ
    p.homologyGrEquivSerreGr R k M s n

variable {R k M} in
/-- The identification of the limit page with the graded piece of the Serre filtration sends `e` to
the class of `ξ` exactly when `ξ` is detected by `e`. -/
theorem pageEquivSerreGr_eq_mk_iff {r s : ℤ} {n : ℕ} (hs : s < r) (hn : n + 1 < s + r)
    (e : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s n)
    (ξ : p.serreFiltration R k M s n) :
    p.pageEquivSerreGr R k M hs hn e = Submodule.Quotient.mk ξ ↔
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy r s n
        ((p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ) e := by
  obtain ⟨ξ, hξ⟩ := ξ
  obtain ⟨x, rfl⟩ := (p.simplexLiftsTotalHomologyEquiv R k M n).surjective ξ
  have hx := p.simplexLiftsTotalHomologyEquiv_mem_serreFiltration_iff.1 hξ
  simp only [LinearEquiv.symm_apply_apply]
  rw [pageEquivSerreGr, LinearEquiv.trans_apply, coe_pageEquivHomologyGr,
    ← p.homologyGrEquivSerreGr_mk R k M s n ⟨x, hx⟩, EmbeddingLike.apply_eq_iff_eq]
  exact (isDetectedBy_iff_pageToHomologyGr_eq (p.F_inf_map_eq_bot hn) ⟨x, hx⟩ e).symm

end Filtration

/-! ### Cup products and the Serre filtration -/

section Cup

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type v) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

/-- The isomorphisms from the cohomology of the total complexes to that of `E` are
multiplicative. -/
lemma simplexLiftsTotalHomologyEquiv_homologyProduct (a b n : ℕ) (h : a + b = n)
    (x : ((p.simplexLiftsBicomplex R k M).total (up ℕ)).homology a)
    (y : ((p.simplexLiftsBicomplex S k N).total (up ℕ)).homology b) :
    p.simplexLiftsTotalHomologyEquiv T k P n
        ((p.simplexLiftsPairing k u μ).homologyProduct a b n h x y) =
      E.singularCup k u μ a b n h (p.simplexLiftsTotalHomologyEquiv R k M a x)
        (p.simplexLiftsTotalHomologyEquiv S k N b y) :=
  p.homologyMap_simplexLiftsTotalπ_homologyProduct k u μ a b n h x y

/-- **The cup product respects the Serre filtration**:
`F^s Hᵃ(E; M) ⌣ F^{s'} Hᵇ(E; N) ⊆ F^{s''} H^{a+b}(E; P)` for `s'' ≤ s + s'`. -/
theorem singularCup_mem_serreFiltration {s s' s'' : ℤ} (hs : s'' ≤ s + s') {a b n : ℕ}
    (h : a + b = n) {ξ : E.singularCohomology R k M a} {η : E.singularCohomology S k N b}
    (hξ : ξ ∈ p.serreFiltration R k M s a) (hη : η ∈ p.serreFiltration S k N s' b) :
    E.singularCup k u μ a b n h ξ η ∈ p.serreFiltration T k P s'' n := by
  obtain ⟨x, hx, rfl⟩ := hξ
  obtain ⟨y, hy, rfl⟩ := hη
  exact ⟨_, moduleCatHomologyMap₂_mem_homologyFiltration _ (p.simplexLiftsPairing k u μ).d_total
    (fun _ _ _ _ _ h _ _ ↦ (p.simplexLiftsPairing k u μ).total_mem h) hs h hx hy,
    p.simplexLiftsTotalHomologyEquiv_homologyProduct k u μ a b n h x y⟩

/-- The cup product `F^s Hᵃ(E; M) × F^{s'} Hᵇ(E; N) → F^{s''} Hⁿ(E; P)` of the Serre filtrations,
for `s'' ≤ s + s'`. -/
def serreFiltrationProduct {s s' s'' : ℤ} (hs : s'' ≤ s + s') (a b n : ℕ) (h : a + b = n) :
    p.serreFiltration R k M s a →ₗ[k] p.serreFiltration S k N s' b →ₗ[k]
      p.serreFiltration T k P s'' n :=
  LinearMap.mk₂ k
    (fun ξ η ↦ ⟨E.singularCup k u μ a b n h ξ η,
      p.singularCup_mem_serreFiltration k u μ hs h ξ.property η.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- The product of the Serre filtrations is the cup product of the underlying classes. -/
@[simp]
lemma coe_serreFiltrationProduct_apply {s s' s'' : ℤ} (hs : s'' ≤ s + s') (a b n : ℕ)
    (h : a + b = n) (ξ : p.serreFiltration R k M s a) (η : p.serreFiltration S k N s' b) :
    (p.serreFiltrationProduct k u μ hs a b n h ξ η : E.singularCohomology T k P n) =
      E.singularCup k u μ a b n h ξ η :=
  (rfl)

/-- **The product of the graded pieces of the Serre filtration**
`gr^s Hᵃ(E; M) × gr^{s'} Hᵇ(E; N) → gr^{s''} Hⁿ(E; P)`, for `s'' = s + s'` and `n = a + b`, induced
by the cup product of `E`. -/
def serreGrProduct (s s' s'' : ℤ) (hs : s + s' = s'') (a b n : ℕ) (h : a + b = n) :
    p.serreGr R k M s a →ₗ[k] p.serreGr S k N s' b →ₗ[k] p.serreGr T k P s'' n :=
  LinearMap.liftQ₂ _ _
    ((p.serreFiltrationProduct k u μ hs.ge a b n h).compr₂ (Submodule.mkQ _))
    (fun _ hξ ↦ LinearMap.ext fun η ↦ (Submodule.Quotient.mk_eq_zero _).2
      (p.singularCup_mem_serreFiltration k u μ (by omega) h hξ η.property))
    (fun _ hη ↦ LinearMap.ext fun ξ ↦ (Submodule.Quotient.mk_eq_zero _).2
      (p.singularCup_mem_serreFiltration k u μ (by omega) h ξ.property hη))

/-- The product of the graded pieces on classes is the class of the cup product. -/
@[simp]
lemma serreGrProduct_mk (s s' s'' : ℤ) (hs : s + s' = s'') (a b n : ℕ) (h : a + b = n)
    (ξ : p.serreFiltration R k M s a) (η : p.serreFiltration S k N s' b) :
    p.serreGrProduct k u μ s s' s'' hs a b n h (Submodule.Quotient.mk ξ)
        (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (p.serreFiltrationProduct k u μ hs.ge a b n h ξ η) :=
  (rfl)

/-- **The product on the limit page is induced by the cup product of `E`**: where the pages have
stopped changing, the identification of page `r` with the graded pieces of the Serre filtration
carries the product of the spectral sequence to the product induced by the cup product. -/
theorem pageEquivSerreGr_pageProduct {r s s' s'' : ℤ} (hs : s + s' = s'') {a b n : ℕ}
    (h : a + b = n) (h₁ : s < r) (h₁' : a + 1 < s + r) (h₂ : s' < r) (h₂' : b + 1 < s' + r)
    (h₀ : s'' < r) (h₀' : n + 1 < s'' + r)
    (x : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s a)
    (y : (p.simplexLiftsBicomplex S k N).totalColumnFiltration.page r s' b) :
    p.pageEquivSerreGr T k P h₀ h₀'
        ((p.simplexLiftsPairing k u μ).pageProduct r s s' s'' hs a b n h x y) =
      p.serreGrProduct k u μ s s' s'' hs a b n h (p.pageEquivSerreGr R k M h₁ h₁' x)
        (p.pageEquivSerreGr S k N h₂ h₂' y) := by
  obtain ⟨ξ, hξ⟩ := Submodule.mkQ_surjective _ (p.pageEquivSerreGr R k M h₁ h₁' x)
  obtain ⟨η, hη⟩ := Submodule.mkQ_surjective _ (p.pageEquivSerreGr S k N h₂ h₂' y)
  rw [← hξ, ← hη, Submodule.mkQ_apply, Submodule.mkQ_apply, serreGrProduct_mk,
    pageEquivSerreGr_eq_mk_iff]
  convert ((p.pageEquivSerreGr_eq_mk_iff h₁ h₁' x ξ).1 hξ.symm).product
    (p.simplexLiftsPairing k u μ).total (p.simplexLiftsPairing k u μ).d_total
    (fun _ _ _ _ _ h _ _ ↦ (p.simplexLiftsPairing k u μ).total_mem h) hs h
    ((p.pageEquivSerreGr_eq_mk_iff h₂ h₂' y η).1 hη.symm)
  rw [LinearEquiv.symm_apply_eq, simplexLiftsTotalHomologyEquiv_homologyProduct,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, coe_serreFiltrationProduct_apply]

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
def IsSerreDetectedBy (ξ : E.singularCohomology R k M n)
    (α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s) : Prop :=
  (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy 2 s n
    ((p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ) (cohomologyEquivPageTwo hp R k M s t n h α)

variable {hp R k M s t n h}

/-- A class of `H^{s+t}(E; M)` is detected by an element of `Hˢ(B; Hᵗ(F; M))` exactly when the class
of the total complex to which it corresponds is detected by the corresponding element of the second
page. -/
lemma isSerreDetectedBy_iff {ξ : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s} :
    IsSerreDetectedBy hp R k M s t n h ξ α ↔
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy 2 s n
        ((p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ)
        (cohomologyEquivPageTwo hp R k M s t n h α) :=
  Iff.rfl

/-- Membership in the Serre filtration, on the cohomology of the total complex. -/
private lemma symm_mem_homologyFiltration_iff {s : ℤ} {ξ : E.singularCohomology R k M n} :
    (p.simplexLiftsTotalHomologyEquiv R k M n).symm ξ ∈
        (p.simplexLiftsBicomplex R k M).totalColumnFiltration.homologyFiltration s n ↔
      ξ ∈ p.serreFiltration R k M s n := by
  rw [← p.simplexLiftsTotalHomologyEquiv_mem_serreFiltration_iff, LinearEquiv.apply_symm_apply]

variable (hp h) in
/-- The classes of `H^{s+t}(E; M)` detected by some element of `Hˢ(B; Hᵗ(F; M))` are those of
filtration `s`. -/
theorem exists_isSerreDetectedBy_iff {ξ : E.singularCohomology R k M n} :
    (∃ α, IsSerreDetectedBy hp R k M s t n h ξ α) ↔ ξ ∈ p.serreFiltration R k M s n :=
  ((cohomologyEquivPageTwo hp R k M s t n h).surjective.exists
    (p := (p.simplexLiftsBicomplex R k M).totalColumnFiltration.IsDetectedBy 2 s n _)).symm.trans
      (exists_isDetectedBy_iff.trans symm_mem_homologyFiltration_iff)

/-- A class detected by an element of `Hˢ(B; Hᵗ(F; M))` has filtration `s`. -/
lemma IsSerreDetectedBy.mem_serreFiltration {ξ : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsSerreDetectedBy hp R k M s t n h ξ α) : ξ ∈ p.serreFiltration R k M s n :=
  (exists_isSerreDetectedBy_iff hp h).1 ⟨α, hξ⟩

/-- The classes of `H^{s+t}(E; M)` detected by `0 ∈ Hˢ(B; Hᵗ(F; M))` are those of filtration
`s + 1`. -/
theorem isSerreDetectedBy_zero_iff {ξ : E.singularCohomology R k M n} :
    IsSerreDetectedBy hp R k M s t n h ξ 0 ↔ ξ ∈ p.serreFiltration R k M (s + 1) n := by
  rw [isSerreDetectedBy_iff, map_zero, isDetectedBy_zero_iff, symm_mem_homologyFiltration_iff]

/-- Detection on the second page is compatible with sums. -/
lemma IsSerreDetectedBy.add {ξ ξ' : E.singularCohomology R k M n}
    {α α' : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsSerreDetectedBy hp R k M s t n h ξ α) (hξ' : IsSerreDetectedBy hp R k M s t n h ξ' α') :
    IsSerreDetectedBy hp R k M s t n h (ξ + ξ') (α + α') := by
  rw [isSerreDetectedBy_iff, map_add, map_add]
  exact CochainComplex.SubmoduleFiltration.IsDetectedBy.add hξ hξ'

/-- Detection on the second page is compatible with differences. -/
lemma IsSerreDetectedBy.sub {ξ ξ' : E.singularCohomology R k M n}
    {α α' : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsSerreDetectedBy hp R k M s t n h ξ α) (hξ' : IsSerreDetectedBy hp R k M s t n h ξ' α') :
    IsSerreDetectedBy hp R k M s t n h (ξ - ξ') (α - α') := by
  rw [isSerreDetectedBy_iff, map_sub, map_sub]
  exact CochainComplex.SubmoduleFiltration.IsDetectedBy.sub hξ hξ'

/-- Detection on the second page is compatible with scalar multiplication. -/
lemma IsSerreDetectedBy.smul {ξ : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsSerreDetectedBy hp R k M s t n h ξ α) (c : k) :
    IsSerreDetectedBy hp R k M s t n h (c • ξ) (c • α) := by
  rw [isSerreDetectedBy_iff, map_smul, map_smul]
  exact CochainComplex.SubmoduleFiltration.IsDetectedBy.smul hξ c

/-- An element of `Hˢ(B; Hᵗ(F; M))` determines the classes it detects up to filtration `s + 1`. -/
theorem IsSerreDetectedBy.iff_sub_mem {ξ ξ' : E.singularCohomology R k M n}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    (hξ : IsSerreDetectedBy hp R k M s t n h ξ α) :
    IsSerreDetectedBy hp R k M s t n h ξ' α ↔ ξ' - ξ ∈ p.serreFiltration R k M (s + 1) n := by
  rw [isSerreDetectedBy_iff, CochainComplex.SubmoduleFiltration.IsDetectedBy.iff_sub_mem hξ,
    ← map_sub, symm_mem_homologyFiltration_iff]

variable (hp h) in
include h in
/-- **The Serre filtration does not jump where the second page vanishes**: if `Hˢ(B; Hᵗ(F; M)) = 0`,
then `F^s H^{s+t}(E; M) = F^{s+1} H^{s+t}(E; M)`. -/
theorem serreFiltration_eq_succ_of_subsingleton
    [Subsingleton (cohomology (serreFiberCohomologyLocalSystem hp R k M t) s)] :
    p.serreFiltration R k M s n = p.serreFiltration R k M (s + 1) n := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (p.serreFiltration_antitone R k M n (by omega))
  obtain ⟨α, hα⟩ := (exists_isSerreDetectedBy_iff hp h).2 hξ
  rwa [Subsingleton.elim α 0, isSerreDetectedBy_zero_iff] at hα

variable (hp) in
/-- If `Hⁱ(B; Hʲ(F; M)) = 0` for all `i ≥ s` with `i + j = n`, then `F^s Hⁿ(E; M) = 0`. -/
theorem serreFiltration_eq_bot_of_subsingleton {s n : ℕ}
    (H : ∀ i j : ℕ, i + j = n → s ≤ i →
      Subsingleton (cohomology (serreFiberCohomologyLocalSystem hp R k M j) i)) :
    p.serreFiltration R k M s n = ⊥ := by
  by_cases hs : n < s
  · exact p.serreFiltration_eq_bot_of_lt R k M (by exact_mod_cast hs)
  · have := H s (n - s) (by omega) le_rfl
    rw [serreFiltration_eq_succ_of_subsingleton hp (show s + (n - s) = n by omega)]
    exact_mod_cast serreFiltration_eq_bot_of_subsingleton (s := s + 1)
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
theorem IsSerreDetectedBy.cup {s t s' t' s'' t'' a b n : ℕ} (h : a + b = n) {ha : s + t = a}
    {hb : s' + t' = b} (hs : s + s' = s'') (ht : t + t' = t'')
    {ξ : E.singularCohomology R k M a} {η : E.singularCohomology S k N b}
    {α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s}
    {β : cohomology (serreFiberCohomologyLocalSystem hp S k N t') s'}
    (hξ : IsSerreDetectedBy hp R k M s t a ha ξ α)
    (hη : IsSerreDetectedBy hp S k N s' t' b hb η β) :
    IsSerreDetectedBy hp T k P s'' t'' n (by omega) (E.singularCup k v μ a b n h ξ η)
      ((-1 : ℤ) ^ (t * s') •
        cup.{w, w} (serreFiberCohomologyLocalSystemCup hp k v μ t t' t'' ht) s s' s'' hs α β) := by
  rw [isSerreDetectedBy_iff, map_zsmul,
    ← simplexLiftsPairing_pageProduct_cohomologyEquivPageTwo hp k v μ h ha hb hs ht α β]
  convert CochainComplex.SubmoduleFiltration.IsDetectedBy.product
    (p.simplexLiftsPairing k v μ).total (p.simplexLiftsPairing k v μ).d_total
    (fun _ _ _ _ _ h _ _ ↦ (p.simplexLiftsPairing k v μ).total_mem h) (u := s'') (by omega) h
    hξ hη
  rw [LinearEquiv.symm_apply_eq, p.simplexLiftsTotalHomologyEquiv_homologyProduct,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Vanishing of cup products by filtration.** If `Hⁱ(B; Hʲ(F; P)) = 0` for all `i ≥ s + s'` with
`i + j = n`, the cup product of a class of filtration `s` and a class of filtration `s'` of total
degree `n` vanishes. -/
theorem singularCup_eq_zero_of_subsingleton {s s' a b n : ℕ} (h : a + b = n)
    (H : ∀ i j : ℕ, i + j = n → s + s' ≤ i →
      Subsingleton (cohomology (serreFiberCohomologyLocalSystem hp T k P j) i))
    {ξ : E.singularCohomology R k M a} {η : E.singularCohomology S k N b}
    (hξ : ξ ∈ p.serreFiltration R k M s a) (hη : η ∈ p.serreFiltration S k N s' b) :
    E.singularCup k v μ a b n h ξ η = 0 := by
  have := p.singularCup_mem_serreFiltration k v μ (s'' := (s + s' : ℕ)) (by push_cast; rfl) h hξ hη
  rwa [serreFiltration_eq_bot_of_subsingleton hp H, Submodule.mem_bot] at this

end Cup

end TauCeti.TopCat
