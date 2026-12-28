/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.SecondPage
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.DoubleComplex
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SimplexLifts
public import TauCeti.AlgebraicTopology.CosimplicialObject.Homotopy

/-!
# Dress's construction of the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a continuous map. Filtering Dress's double complex `C^t(simplexLifts p s; M)`
(`TopCat.Hom.simplexLiftsDoubleComplex`) by the simplicial degree `s` gives a spectral sequence,
which converges to the cohomology of the total complex, that is, to `H^{s+t}(E; M)`. Its second page
is the cohomology in the simplicial direction of the cohomology of the columns,
`H^s(s ↦ H^q(simplexLifts p s; M))`. If `p` is a Serre fibration this is the cohomology of the base
with values in the local system of the cohomology of the fibres
(`TauCeti.TopCat.cohomologyIsoSimplexLifts`), and we obtain the Serre spectral sequence

`E₂^{s,q} = H^s(B; H^q(F; M)) ⇒ H^{s+q}(E; M)`

for an arbitrary base `B`, not assumed to be connected, simply connected or a CW complex, and for an
arbitrary coefficient module `M`.

The spectral sequences of first-quadrant bicomplexes are those of chain complexes, so the double
complex lives in the opposite of the category of modules, and every object of the spectral sequence
is the opposite of the expected module. The pages are numbered as in
`HomologicalComplex₂.columnFiltrationSpectralSequence`: the classical `E₂^{s,q}` is the object at
`(-q - 2s, s)` of the page `3`.

## Main definitions and results

* `TopCat.Hom.dressSpectralSequence`: the spectral sequence of the filtration of the double complex
  by the simplicial degree, for any continuous map `p`.
* `TopCat.Hom.dressSpectralSequenceFirstPageXIso`: its first page is the cohomology `H^q` of the
  spaces of lifts of singular `s`-simplices.
* `TopCat.Hom.dressSpectralSequenceSecondPageXIso`: its second page is the cohomology of the
  cosimplicial module `s ↦ H^q(simplexLifts p s; M)`.
* `TopCat.Hom.dressSpectralSequenceAbutmentIso`: its abutment is `H^n(E; M)`.
* `TauCeti.TopCat.dressSpectralSequenceSecondPageXIsoCohomology`: for a Serre fibration, its second
  page is `H^s(B; H^q(F; M))`.
* `TauCeti.TopCat.cohomologyEquivPageTwo`: for a Serre fibration, the second page of the filtration
  of the bicomplex of modules by submodules, on which the products live, is `H^s(B; H^q(F; M))`.

Each object of the spectral sequence stabilizes after finitely many pages to a graded piece of the
finite filtration of the abutment, by
`HomologicalComplex₂.rowFiltrationSpectralSequencePageXIsoEInfty` for the flip of the double
complex.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti.LocalCoefficientSystem

open scoped Simplicial

universe w w' v u

namespace TopCat.Hom

section General

variable {E B : TopCat.{w}} (p : E ⟶ B) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
  [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Dress's spectral sequence** of a continuous map `p : E ⟶ B`: the spectral sequence of the
filtration by the simplicial degree of the double complex of singular cochains of the simplicial
space of lifts along `p` of singular simplices of `B`. It is a spectral sequence in the opposite of
the category of modules. For a Serre fibration it is the cohomological Serre spectral sequence
(`TauCeti.TopCat.dressSpectralSequenceSecondPageXIsoCohomology`,
`TopCat.Hom.dressSpectralSequenceAbutmentIso`). -/
abbrev dressSpectralSequence :=
  (p.simplexLiftsDoubleComplex R k M).columnFiltrationSpectralSequence

/-- The spectral object of the filtration of the total complex of Dress's double complex by the
simplicial degree, to whose abutment `TopCat.Hom.dressSpectralSequence` converges. -/
abbrev dressSpectralObject :=
  (p.simplexLiftsDoubleComplex R k M).flip.rowFiltrationSpectralObject

/-- **The first page of Dress's spectral sequence.** The object at `(-q - 2s, s)` of the first page,
which is numbered `2`, is the opposite of the cohomology `H^q` of the space of lifts of singular
`s`-simplices of `B`. -/
def dressSpectralSequenceFirstPageXIso (s q : ℕ) :
    ((p.dressSpectralSequence R k M).page 2).X (-(q : ℤ) - 2 * s, s) ≅
      op ((p.simplexLifts _⦋s⦌).singularCohomology R k M q) :=
  (p.simplexLiftsDoubleComplex R k M).columnFiltrationSpectralSequenceFirstPageXIso s q ≪≫
    HomologicalComplex.homologyOp ((p.simplexLifts _⦋s⦌).singularCochainComplex R k M) q

/-- The identification of the first page is that of the column filtration, followed by the
identification of the homology of an opposite complex. -/
lemma dressSpectralSequenceFirstPageXIso_hom (s q : ℕ) :
    (p.dressSpectralSequenceFirstPageXIso R k M s q).hom =
      ((p.simplexLiftsDoubleComplex R k M).columnFiltrationSpectralSequenceFirstPageXIso s q).hom ≫
        (HomologicalComplex.homologyOp
          ((p.simplexLifts _⦋s⦌).singularCochainComplex R k M) q).hom :=
  (rfl)

/-- **The abutment of Dress's spectral sequence** in degree `-n` is the opposite of the cohomology
`H^n(E; M)`, for any continuous map `p : E ⟶ B`. -/
def dressSpectralSequenceAbutmentIso (n : ℕ) :
    (p.dressSpectralObject R k M).abutment (-n) ≅ op (E.singularCohomology R k M n) :=
  (p.simplexLiftsDoubleComplex R k M).columnFiltrationAbutmentIso n ≪≫
    p.simplexLiftsTotalHomologyIso R k M n

/-- The identification of the abutment is that of the column filtration, followed by the
identification of the homology of the total complex with the cohomology of `E`. -/
lemma dressSpectralSequenceAbutmentIso_hom (n : ℕ) :
    (p.dressSpectralSequenceAbutmentIso R k M n).hom =
      ((p.simplexLiftsDoubleComplex R k M).columnFiltrationAbutmentIso n).hom ≫
        (p.simplexLiftsTotalHomologyIso R k M n).hom :=
  (rfl)

/-- The complex of the homology groups `H_q` of the columns of Dress's double complex is the
alternating face map complex of the opposite of the cosimplicial module
`s ↦ H^q(simplexLifts p s; M)`. -/
def simplexLiftsDoubleComplexColumnHomologyIso (q : ℕ) :
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (p.simplexLiftsDoubleComplex R k M) ≅
      (alternatingFaceMapComplex _).obj (p.simplexLiftsCohomology R k M q).op :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso
      (HomologicalComplex.homologyFunctor (ModuleCat.{v} k)ᵒᵖ (ComplexShape.down ℕ) q)).app
      (p.simplexLifts ⋙ TauCeti.singularCochainComplexOpFunctor R k M) ≪≫
    (alternatingFaceMapComplex _).mapIso
      (Functor.isoWhiskerLeft p.simplexLifts
        (TauCeti.singularCochainComplexOpFunctorHomologyIso R k M q))

/-- In degree `s`, the identification of the homology of the columns of Dress's double complex is
that of the homology of an opposite complex. -/
@[simp]
lemma simplexLiftsDoubleComplexColumnHomologyIso_hom_f (q s : ℕ) :
    (p.simplexLiftsDoubleComplexColumnHomologyIso R k M q).hom.f s =
      (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom :=
  -- The composite isomorphism is typed by the unfolded columns of the double complex, so neither
  -- `rw [Iso.trans_hom]` nor `simp` can split its component (the motive is not type correct).
  -- By definition the component is the identity
  -- (`alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f`) followed by the component
  -- of the whiskered homology isomorphism, which
  -- `singularCochainComplexOpFunctorHomologyIso_hom_app` computes; the identity is removed by
  -- `Category.id_comp` as a term.
  (Category.id_comp _).trans
    (TauCeti.singularCochainComplexOpFunctorHomologyIso_hom_app R k M _ q)

/-- **The second page of Dress's spectral sequence.** The object at `(-q - 2s, s)` of the page `3`,
the classical `E₂^{s,q}`, is the opposite of the cohomology in degree `s` of the cosimplicial module
`s ↦ H^q(simplexLifts p s; M)`, for any continuous map `p`. -/
def dressSpectralSequenceSecondPageXIso (s q : ℕ) :
    ((p.dressSpectralSequence R k M).page 3).X (-(q : ℤ) - 2 * s, s) ≅
      op (((alternatingCofaceMapComplex _).obj (p.simplexLiftsCohomology R k M q)).homology s) :=
  (p.simplexLiftsDoubleComplex R k M).columnFiltrationSpectralSequenceSecondPageXIso s q ≪≫
    HomologicalComplex.homologyMapIso (p.simplexLiftsDoubleComplexColumnHomologyIso R k M q) s ≪≫
    alternatingFaceMapComplexOpHomologyIso (p.simplexLiftsCohomology R k M q) s

/-- The identification of the second page is that of the column filtration, followed by the
identification of the homology of the columns. -/
lemma dressSpectralSequenceSecondPageXIso_hom (s q : ℕ) :
    (p.dressSpectralSequenceSecondPageXIso R k M s q).hom =
      ((p.simplexLiftsDoubleComplex R k M).columnFiltrationSpectralSequenceSecondPageXIso s q).hom ≫
        HomologicalComplex.homologyMap
          (p.simplexLiftsDoubleComplexColumnHomologyIso R k M q).hom s ≫
        (alternatingFaceMapComplexOpHomologyIso (p.simplexLiftsCohomology R k M q) s).hom :=
  (rfl)

end General

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [Ring A]
  (R : ModuleCat.{u} A) (k : Type w') [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A)

/-- **The second page of the cohomological Serre spectral sequence.** For a Serre fibration
`p : E ⟶ B` over an arbitrary base, the object at `(-q - 2s, s)` of the page `3` of Dress's spectral
sequence, the classical `E₂^{s,q}`, is the opposite of the cohomology `H^s(B; H^q(F; M))` of the
base with values in the local system `b ↦ H^q(p⁻¹(b); M)` of the cohomology of the fibres. The
spectral sequence converges to `H^{s+q}(E; M)` by `TopCat.Hom.dressSpectralSequenceAbutmentIso`. -/
def dressSpectralSequenceSecondPageXIsoCohomology (s q : ℕ) :
    ((p.dressSpectralSequence R k M).page 3).X (-(q : ℤ) - 2 * s, s) ≅
      op (cohomology (serreFiberCohomologyLocalSystem hp R k M q) s) :=
  p.dressSpectralSequenceSecondPageXIso R k M s q ≪≫ (cohomologyIsoSimplexLifts hp R k M q s).op

/-- The identification of the second page with the cohomology of the base is that of
`TopCat.Hom.dressSpectralSequenceSecondPageXIso`, followed by the opposite of the map which pulls
back the values of a cochain of the base along evaluation of lifts at the initial vertex
(`TauCeti.TopCat.cohomologyIsoSimplexLifts_hom`). -/
lemma dressSpectralSequenceSecondPageXIsoCohomology_hom (s q : ℕ) :
    (dressSpectralSequenceSecondPageXIsoCohomology hp R k M s q).hom =
      (p.dressSpectralSequenceSecondPageXIso R k M s q).hom ≫
        (cohomologyIsoSimplexLifts hp R k M q s).hom.op :=
  (rfl)

end TauCeti.TopCat

/-! ### The second page of the filtration by submodules -/

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [Ring A]
  (R : ModuleCat.{u} A) (k : Type w') [CommRing k] [Linear k (ModuleCat.{u} A)]
  (M : ModuleCat.{u} A)

/-- **The second page for a Serre fibration.** The second page of the filtration of the bicomplex
`Cᵗ(simplexLifts p s; M)` by the simplicial degree is the cohomology of the base with values in the
local system of the cohomology of the fibres: `Hˢ(B; Hᵗ(F; M)) ≅ E₂^{s,s+t}`. -/
def cohomologyEquivPageTwo (s t n : ℕ) (h : s + t = n) :
    cohomology (serreFiberCohomologyLocalSystem hp R k M t) s ≃ₗ[k]
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page 2 s n :=
  (cohomologyIsoSimplexLifts hp R k M t s).toLinearEquiv ≪≫ₗ
    p.simplexLifts.cohomologyEquivPageTwo R k M s t n h

/-- The identification of the second page is that of the simplicial space of lifts, after the
isomorphism `TauCeti.TopCat.cohomologyIsoSimplexLifts` from the cohomology of the base to the
cohomology of the cosimplicial module `s ↦ Hᵗ(simplexLifts p s; M)`. -/
lemma cohomologyEquivPageTwo_apply (s t n : ℕ) (h : s + t = n)
    (x : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s) :
    cohomologyEquivPageTwo hp R k M s t n h x =
      p.simplexLifts.cohomologyEquivPageTwo R k M s t n h
        ((cohomologyIsoSimplexLifts hp R k M t s).hom x) :=
  (rfl)

end TauCeti.TopCat
