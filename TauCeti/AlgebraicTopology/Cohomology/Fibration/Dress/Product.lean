/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Opposite
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.Cup

/-!
# The products on the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a continuous map. Dress's spectral sequence `TopCat.Hom.dressSpectralSequence` is
the spectral sequence of a double complex with homological differentials in the opposite of the
category of modules. For a Serre fibration it is the cohomological Serre spectral sequence. This
file puts its multiplicative structure on it.

Write `E_r^{s,t}` for its entries in the classical indexing, as modules (`TopCat.Hom.dressPage`).
They are the pages of the filtration of the total complex of the cochains
`Cᵗ(simplexLifts p s; M)` by the simplicial degree `s` (`TopCat.Hom.pageEquivDressPage`), so the cup
product of these cochains (`TopCat.Hom.simplexLiftsPairing`) induces products

`E_r^{s,t}(M) × E_r^{s',t'}(N) ⟶ E_r^{s+s',t+t'}(P)`

for every `r ≥ 1` (`TopCat.Hom.dressPageProduct`). The differentials
`d_r : E_r^{s,t} ⟶ E_r^{s+r,t-r+1}` are derivations,
`d_r (x y) = d_r(x) y + (-1)^{s+t} x d_r(y)` (`TopCat.Hom.dressPageD_dressPageProduct`).

If `p` is a Serre fibration, then `E₂^{s,t} ≅ Hˢ(B; Hᵗ(F; M))`
(`TauCeti.TopCat.cohomologyEquivDressPageTwo`), and the product of `α` and `β` on the second page is
`(-1)^{t s'}` times their cup product with local coefficients
(`TauCeti.TopCat.dressPageProduct_cohomologyEquivDressPageTwo`).

The identification of the second page used here is the one obtained from the filtration by the
simplicial degree. It is not compared here with
`TauCeti.TopCat.dressSpectralSequenceSecondPageXIsoCohomology`, which is constructed from the double
complex in the opposite category.

## Main definitions and results

* `TopCat.Hom.dressPage`, `TopCat.Hom.dressPageD`: the entries and the differentials of Dress's
  spectral sequence in the classical indexing.
* `TopCat.Hom.pageEquivDressPage`, `TopCat.Hom.dressPageD_pageEquivDressPage`: the comparison with
  the pages of the filtration by the simplicial degree.
* `TopCat.Hom.dressPageProduct`: the products on the pages.
* `TopCat.Hom.dressPageD_dressPageProduct`: the Leibniz rule.
* `TauCeti.TopCat.cohomologyEquivDressPageTwo`: the second page for a Serre fibration.
* `TauCeti.TopCat.dressPageProduct_cohomologyEquivDressPageTwo`: the product on the second page.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505,
  Chapter II.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti MonoidalCategory
  HomologicalComplex₂ ComplexShape
open scoped Simplicial
universe w w' v u

namespace TopCat.Hom

variable {E B : TopCat.{w}} (p : E ⟶ B)

section Page

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type w') [CommRing k] [Linear k C] (M : C) {r : ℤ} (hr : 1 ≤ r)

/-- **The entry `E_r^{s,t}` of Dress's spectral sequence** of `p : E ⟶ B`, for `r ≥ 1`, as a module:
its opposite is the object at `(-t - 2s, s)` of the page numbered `r + 1` of
`TopCat.Hom.dressSpectralSequence`. For a Serre fibration this is the cohomological Serre spectral
sequence. -/
abbrev dressPage (s t : ℤ) : ModuleCat.{v} k :=
  (p.simplexLiftsDoubleComplex R k M).columnPage hr s t

/-- The differential of the page `r` of Dress's spectral sequence, from `E_r^{s,t}` to
`E_r^{s',t'}`. It is only nonzero for `s' = s + r` and `t' = t - r + 1`. -/
abbrev dressPageD (s t s' t' : ℤ) : p.dressPage R k M hr s t ⟶ p.dressPage R k M hr s' t' :=
  (p.simplexLiftsDoubleComplex R k M).columnPageD hr s t s' t'

/-- The entry `E_r^{s,t}` of Dress's spectral sequence is the page `r` of the filtration of the
total complex of the cochains `Cᵗ(simplexLifts p s; M)` by the simplicial degree. -/
def pageEquivDressPage (s t : ℤ) (n : ℕ) (hn : s + t = n) :
    (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s n ≃ₗ[k]
      p.dressPage R k M hr s t :=
  (p.simplexLiftsBicomplex R k M).pageEquivColumnPage
    (p.simplexLiftsDoubleComplexIsoOp R k M) hr s t n hn

/-- Under `TopCat.Hom.pageEquivDressPage`, the differentials of Dress's spectral sequence are those
of the filtration by the simplicial degree. -/
theorem dressPageD_pageEquivDressPage {s t s' t' : ℤ} (hs : s + r = s') (ht : t - r + 1 = t')
    {n : ℕ} (hn : s + t = n)
    (x : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s n) :
    (p.dressPageD R k M hr s t s' t').hom (p.pageEquivDressPage R k M hr s t n hn x) =
      p.pageEquivDressPage R k M hr s' t' (n + 1) (by push_cast; omega)
        ((p.simplexLiftsBicomplex R k M).totalColumnFiltration.pageD r s s' hs n x) :=
  (p.simplexLiftsBicomplex R k M).columnPageD_pageEquivColumnPage
    (p.simplexLiftsDoubleComplexIsoOp R k M) hr hs ht hn x

end Page

section Product

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type v) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {r : ℤ} (hr : 1 ≤ r)

/-- **The product on page `r` of Dress's spectral sequence**,
`E_r^{s,t}(M) × E_r^{s',t'}(N) ⟶ E_r^{s+s',t+t'}(P)`, induced by the cup product
`TopCat.Hom.simplexLiftsPairing` of cochains of the simplicial space of lifts. -/
def dressPageProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'')
    {a b : ℕ} (ha : s + t = a) (hb : s' + t' = b) :
    p.dressPage R k M hr s t →ₗ[k] p.dressPage S k N hr s' t' →ₗ[k] p.dressPage T k P hr s'' t'' :=
  (p.simplexLiftsPairing k u μ).columnPageProduct (p.simplexLiftsDoubleComplexIsoOp R k M)
    (p.simplexLiftsDoubleComplexIsoOp S k N) (p.simplexLiftsDoubleComplexIsoOp T k P) hr hs ht ha hb

/-- Under `TopCat.Hom.pageEquivDressPage`, the product on Dress's spectral sequence is the product
on the pages of the filtration by the simplicial degree. -/
@[simp]
theorem dressPageProduct_pageEquivDressPage {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'')
    (ht : t + t' = t'') {a b n : ℕ} (ha : s + t = a) (hb : s' + t' = b) (h : a + b = n)
    (x : (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page r s a)
    (y : (p.simplexLiftsBicomplex S k N).totalColumnFiltration.page r s' b) :
    p.dressPageProduct k u μ hr hs ht ha hb (p.pageEquivDressPage R k M hr s t a ha x)
        (p.pageEquivDressPage S k N hr s' t' b hb y) =
      p.pageEquivDressPage T k P hr s'' t'' n (by omega)
        ((p.simplexLiftsPairing k u μ).pageProduct r s s' s'' hs a b n h x y) :=
  (p.simplexLiftsPairing k u μ).columnPageProduct_pageEquivColumnPage _ _ _ hr hs ht ha hb h x y

/-- **The differentials of Dress's spectral sequence are derivations**:
`d_r (x y) = d_r(x) y + (-1)^{s+t} x d_r(y)` for `x ∈ E_r^{s,t}`. -/
theorem dressPageD_dressPageProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'')
    (ht : t + t' = t'') {a b : ℕ} (ha : s + t = a) (hb : s' + t' = b)
    {s₁ t₁ s₁' t₁' s₁'' t₁'' : ℤ}
    (hs₁ : s + r = s₁) (ht₁ : t - r + 1 = t₁) (hs₁' : s' + r = s₁') (ht₁' : t' - r + 1 = t₁')
    (hs₁'' : s'' + r = s₁'') (ht₁'' : t'' - r + 1 = t₁'')
    (x : p.dressPage R k M hr s t) (y : p.dressPage S k N hr s' t') :
    (p.dressPageD T k P hr s'' t'' s₁'' t₁'').hom (p.dressPageProduct k u μ hr hs ht ha hb x y) =
      p.dressPageProduct k u μ hr (a := a + 1) (by omega) (by omega) (by push_cast; omega) hb
          ((p.dressPageD R k M hr s t s₁ t₁).hom x) y +
        (-1 : ℤ) ^ a • p.dressPageProduct k u μ hr (b := b + 1) (by omega) (by omega) ha
          (by push_cast; omega) x ((p.dressPageD S k N hr s' t' s₁' t₁').hom y) :=
  (p.simplexLiftsPairing k u μ).columnPageD_columnPageProduct _ _ _ hr hs ht ha hb
    hs₁ ht₁ hs₁' ht₁' hs₁'' ht₁'' x y

end Product

end TopCat.Hom

namespace TauCeti.TopCat

open LocalCoefficientSystem

section PageTwo

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [Ring A]
  (R : ModuleCat.{u} A) (k : Type w') [CommRing k] [Linear k (ModuleCat.{u} A)]
  (M : ModuleCat.{u} A)

/-- **The second page of the cohomological Serre spectral sequence.** For a Serre fibration, the
cohomology of the base with values in the local system of the cohomology of the fibres is the entry
`E₂^{s,t}` of Dress's spectral sequence: `Hˢ(B; Hᵗ(F; M)) ≅ E₂^{s,t}`. It is the identification
`TauCeti.TopCat.cohomologyEquivPageTwo` of the second page of the filtration by the simplicial
degree, followed by `TopCat.Hom.pageEquivDressPage`. -/
def cohomologyEquivDressPageTwo (s t : ℕ) :
    cohomology (serreFiberCohomologyLocalSystem hp R k M t) s ≃ₗ[k]
      p.dressPage R k M one_le_two s t :=
  cohomologyEquivPageTwo hp R k M s t (s + t) rfl ≪≫ₗ
    p.pageEquivDressPage R k M one_le_two s t (s + t) (by push_cast; rfl)

/-- The identification `TauCeti.TopCat.cohomologyEquivDressPageTwo` in terms of that of the second
page of the filtration by the simplicial degree, in any total degree `n = s + t`. -/
lemma cohomologyEquivDressPageTwo_apply (s t n : ℕ) (h : s + t = n)
    (x : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s) :
    cohomologyEquivDressPageTwo hp R k M s t x =
      p.pageEquivDressPage R k M one_le_two s t n (by omega)
        (cohomologyEquivPageTwo hp R k M s t n h x) := by
  subst h
  rfl

end PageTwo

variable {E B : TopCat.{w}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [CommRing A]
  {R S T M N P : ModuleCat.{w} A} (k : Type w) [CommRing k] [Linear k (ModuleCat.{w} A)]
  [MonoidalLinear k (ModuleCat.{w} A)] (v : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

/-- **The product on the second page of the cohomological Serre spectral sequence.** For a Serre
fibration, under `E₂^{s,t} ≅ Hˢ(B; Hᵗ(F; M))`, the product of `α ∈ Hˢ(B; Hᵗ(F; M))` and
`β ∈ H^{s'}(B; H^{t'}(F; N))` is `(-1)^{t s'}` times their cup product with local coefficients,
through the cup product `Hᵗ(F; M) ⊗ H^{t'}(F; N) ⟶ H^{t + t'}(F; P)` of the cohomology of the
fibres. -/
theorem dressPageProduct_cohomologyEquivDressPageTwo {s t s' t' s'' t'' : ℕ} (hs : s + s' = s'')
    (ht : t + t' = t'') (α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s)
    (β : cohomology (serreFiberCohomologyLocalSystem hp S k N t') s') :
    p.dressPageProduct k v μ one_le_two (s := s) (t := t) (s' := s') (t' := t') (s'' := s'')
        (t'' := t'') (a := s + t) (b := s' + t') (by omega) (by omega) (by push_cast; rfl)
        (by push_cast; rfl) (cohomologyEquivDressPageTwo hp R k M s t α)
        (cohomologyEquivDressPageTwo hp S k N s' t' β) =
      (-1 : ℤ) ^ (t * s') • cohomologyEquivDressPageTwo hp T k P s'' t''
        (cup.{w, w} (serreFiberCohomologyLocalSystemCup hp k v μ t t' t'' ht) s s' s'' hs α β) := by
  rw [cohomologyEquivDressPageTwo_apply hp R k M s t _ rfl,
    cohomologyEquivDressPageTwo_apply hp S k N s' t' _ rfl,
    p.dressPageProduct_pageEquivDressPage k v μ one_le_two _ _ _ _ rfl,
    simplexLiftsPairing_pageProduct_cohomologyEquivPageTwo hp k v μ rfl rfl rfl hs ht,
    map_zsmul, ← cohomologyEquivDressPageTwo_apply]

end TauCeti.TopCat
