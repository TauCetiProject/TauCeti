/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.BotFunctor
public import TauCeti.Algebra.Homology.SpectralObject.Colimit
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.QuasiIso
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.SpectralObject
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Convergence of the colimit spectral sequence of total Čech complexes

Let `Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)` be a diagram of presheaves of complexes, zero at `⊥`,
for instance a filtration of a presheaf of complexes `P`, and `E` a preorder of families of objects
of `C` with exact colimits. The colimit over `E` of the spectral sequences of the total Čech
complexes of `Φ` (`TauCeti.CategoryTheory.cechTotalSpectralSequence`) is defined page by page, so it
carries no abutment by construction. It is however the spectral sequence of a spectral object, the
colimit of those of the families (`TauCeti.CategoryTheory.cechTotalSpectralSequenceIso`), because
spectral objects have exact colimits and their spectral sequences commute with them. The object
`H^n(⊥ ≤ i)` of this colimit spectral object is the Čech hypercohomology `H^n(Φ_i)`
(`TauCeti.CategoryTheory.cechTotalColimitSpectralObjectBotFunctorIso`).

So for a cocone `Φ_i ⟶ P` which is an isomorphism at `⊤`, the abutment is `H^n(P)`, filtered by the
images of the `H^n(Φ_i)` (`TauCeti.CategoryTheory.filteredCechHypercohomology`), and the spectral
sequence converges strongly in the degrees `n` in which `H^n(Φ_i)` and `H^{n+1}(Φ_i)` vanish for
small `i` and `H^n(Φ_j) ⟶ H^n(P)` is an isomorphism for large `j`
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceStrongConvergence`, with
`TauCeti.CategoryTheory.hasConvergenceBounds_cechTotalColimitSpectralObject`). These are conditions
on the colimit, so they need no bound uniform in the families.

For the filtration of `P` by internal degree, the conditions hold in every degree as soon as `P`
vanishes below some degree `b`. The convergence bounds are `-n-2` and `-b` in degree `n`, and the
spectral sequence stabilises at all positions of total degree `n` from the page `max 2 (n - b + 3)`
on.

## Main definitions

* `TauCeti.CategoryTheory.cechTotalColimitSpectralObject Φ E hE`: the colimit over a preorder of
  families of the spectral objects of total Čech complexes.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceIso`: its spectral sequence is the colimit
  spectral sequence.
* `TauCeti.CategoryTheory.cechTotalColimitSpectralObjectBotFunctorIso`: its objects `H^n(⊥ ≤ i)` are
  the Čech hypercohomology of the values of `Φ`.
* `TauCeti.CategoryTheory.filteredCechHypercohomology`: the Čech hypercohomology of the point of a
  cocone on `Φ`, filtered by the images of that of the values of `Φ`.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceStrongConvergence`: strong convergence of the
  colimit spectral sequence from convergence bounds.
* `TauCeti.CategoryTheory.presheafStupidFiltrationStrongConvergence`: strong convergence for the
  filtration by internal degree of a presheaf of complexes bounded below.

## Main results

* `TauCeti.CategoryTheory.isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X`: a
  vanishing criterion for the pages of the internal-degree spectral sequence.
* `TauCeti.CategoryTheory.hasConvergenceBounds_cechTotalColimitSpectralObject`: convergence bounds
  read off Čech hypercohomology.
* `TauCeti.CategoryTheory.stabilisesAt_cechTotalSpectralSequence_presheafStupidFiltration`: the
  uniform stabilisation of the internal-degree spectral sequence.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25: total Čech complexes of complexes of
  presheaves, filtered by internal degree, and their colimits over refinements.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 5.5.1, for the convergence of the spectral sequence of a bounded filtration.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Abelian.SpectralObject

universe w t v u v' u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ))
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i))
  [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

/-- The colimit over a preorder of families of the spectral objects of the total Čech complexes of
`Φ`, computed objectwise. -/
abbrev cechTotalColimitSpectralObject : Abelian.SpectralObject A EInt :=
  colimit (cechTotalSpectralObjectDiagram Φ E hE)

/-- The spectral sequence of the colimit spectral object is the colimit `cechTotalSpectralSequence`
of the spectral sequences of the families. -/
def cechTotalSpectralSequenceIso :
    (cechTotalColimitSpectralObject Φ E hE).E₂SpectralSequence ≅
      cechTotalSpectralSequence Φ E hE :=
  preservesColimitIso (spectralSequenceFunctor A coreE₂Cohomological)
    (cechTotalSpectralObjectDiagram Φ E hE)

/-- On the structure map of a family `E j`, the identification of the spectral sequence of the
colimit spectral object with the colimit of spectral sequences is the structure map of the latter.
-/
@[reassoc (attr := simp)]
lemma spectralSequenceMap_ι_comp_cechTotalSpectralSequenceIso_hom (j : J) :
    spectralSequenceMap coreE₂Cohomological
        (colimit.ι (cechTotalSpectralObjectDiagram Φ E hE) j) ≫
        (cechTotalSpectralSequenceIso Φ E hE).hom =
      colimit.ι (cechTotalSpectralSequenceDiagram Φ E hE) j :=
  ι_preservesColimitIso_hom (spectralSequenceFunctor A coreE₂Cohomological)
    (cechTotalSpectralObjectDiagram Φ E hE) j

variable {Φ} (hΦ : IsZero (Φ.obj ⊥)) (n : ℤ)

/-! ### The objects `H^n(⊥ ≤ i)` -/

/-- The objects `H^n(⊥ ≤ i)` of the spectral objects of the families are the total Čech cohomology
of `Φ.obj i`, compatibly with refinements. -/
private def botDiagramIso (i : EInt) :
    cechTotalSpectralObjectDiagram Φ E hE ⋙ HFunctor A EInt n ⋙
        (evaluation _ _).obj (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i))) ≅
      cechHypercohomologyDiagram A E hE n ⋙ (evaluation _ _).obj (Φ.obj i) :=
  NatIso.ofComponents
    (fun j ↦ CochainComplex.spectralObjectHBotIso (Φ ⋙ cechTotalComplexFunctor (E j).obj)
      ((cechTotalComplexFunctor (E j).obj).map_isZero hΦ) i n)
    fun f ↦ by
      dsimp only [Functor.comp_map, evaluation_obj_map]
      rw [HFunctor_map, cechTotalSpectralObjectDiagram_map Φ E hE f (hE (leOfHom f)).some,
        cechTotalSpectralObjectMap_def,
        cechHypercohomologyDiagram_map A E hE n f (hE (leOfHom f)).some,
        cechTotalComplexHomologyMap_app]
      exact CochainComplex.spectralObjectMap_hom_app_spectralObjectHBotIso_hom _ _
        (Functor.whiskerLeft Φ (cechTotalComplexNatTrans (hE (leOfHom f)).some)) i n

omit [HasExactColimitsOfShape J A] in
variable (Φ) in
/-- Čech hypercohomology of `Φ.obj i` is the colimit of total Čech cohomology of `Φ.obj i`. -/
private def isColimitHypercohomology (i : EInt) :
    IsColimit (((evaluation _ _).obj (Φ.obj i)).mapCocone (cechHypercohomologyCocone A E hE n)) :=
  isColimitOfPreserves _ (isColimitCechHypercohomologyCocone A E hE n)

variable (Φ) in
/-- The object `H^n(⊥ ≤ i)` of the colimit spectral object is the colimit of the objects
`H^n(⊥ ≤ i)` of the families. -/
private def isColimitBot (i : EInt) :
    IsColimit ((HFunctor A EInt n ⋙ (evaluation _ _).obj
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))).mapCocone
        (colimit.cocone (cechTotalSpectralObjectDiagram Φ E hE))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The object `H^n(⊥ ≤ i)` of the colimit spectral object is the Čech hypercohomology of
`Φ.obj i`. -/
private def botObjIso (i : EInt) :
    ((cechTotalColimitSpectralObject Φ E hE).botFunctor n).obj i ≅
      (cechHypercohomology A E hE n).obj (Φ.obj i) :=
  IsColimit.coconePointsIsoOfNatIso
    (t := ((evaluation _ _).obj (Φ.obj i)).mapCocone (cechHypercohomologyCocone A E hE n))
    (isColimitBot Φ E hE n i) (isColimitHypercohomology Φ E hE n i) (botDiagramIso E hE hΦ n i)

@[reassoc]
private lemma ι_botObjIso_hom (i : EInt) (j : J) :
    ((colimit.ι (cechTotalSpectralObjectDiagram Φ E hE) j).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i))) ≫
        (botObjIso E hE hΦ n i).hom =
      (CochainComplex.spectralObjectHBotIso (Φ ⋙ cechTotalComplexFunctor (E j).obj)
        ((cechTotalComplexFunctor (E j).obj).map_isZero hΦ) i n).hom ≫
        (cechHypercohomologyι E hE n j).app (Φ.obj i) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitBot Φ E hE n i)
    (isColimitHypercohomology Φ E hE n i) (botDiagramIso E hE hΦ n i) j

/-- **The objects `H^n(⊥ ≤ i)` of the colimit spectral object.** When the value of `Φ` at `⊥` is
zero, the object `H^n(⊥ ≤ i)` of the colimit of the spectral objects of the total Čech complexes of
`Φ` is the Čech hypercohomology in degree `n` of `Φ.obj i`, naturally in `i`. -/
def cechTotalColimitSpectralObjectBotFunctorIso :
    (cechTotalColimitSpectralObject Φ E hE).botFunctor n ≅ Φ ⋙ cechHypercohomology A E hE n :=
  NatIso.ofComponents (botObjIso E hE hΦ n) fun {i i'} f ↦ by
    refine (isColimitBot Φ E hE n i).hom_ext fun j ↦ ?_
    have h := ((colimit.ι (cechTotalSpectralObjectDiagram Φ E hE) j).hom n).naturality
      (ComposableArrows.twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)) f
        (homOfLE bot_le) (Subsingleton.elim _ _))
    dsimp
    rw [← reassoc_of% h, ι_botObjIso_hom, ι_botObjIso_hom_assoc, cechHypercohomologyι_naturality,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (CochainComplex.spectralObject_H_map_comp_spectralObjectHBotIso_hom
      (Φ ⋙ cechTotalComplexFunctor (E j).obj) ((cechTotalComplexFunctor (E j).obj).map_isZero hΦ)
      f n)

/-- On the structure map of a family `E j`, the identification
`cechTotalColimitSpectralObjectBotFunctorIso` is the identification of `H^n(⊥ ≤ i)` with the total
Čech cohomology of `Φ.obj i` on `E j`, followed by the structure map of Čech hypercohomology. -/
@[reassoc]
lemma ι_cechTotalColimitSpectralObjectBotFunctorIso_hom_app (i : EInt) (j : J) :
    ((colimit.ι (cechTotalSpectralObjectDiagram Φ E hE) j).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i))) ≫
        (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ n).hom.app i =
      (CochainComplex.spectralObjectHBotIso (Φ ⋙ cechTotalComplexFunctor (E j).obj)
        ((cechTotalComplexFunctor (E j).obj).map_isZero hΦ) i n).hom ≫
        (cechHypercohomologyι E hE n j).app (Φ.obj i) :=
  ι_botObjIso_hom E hE hΦ n i j

/-! ### Convergence -/

section Convergence

variable (c : Cocone Φ)

omit [HasExactColimitsOfShape J A] in
/-- The Čech hypercohomology in degree `n` of the point `P` of a cocone on `Φ`, with the decreasing
filtration whose step `p` is the image of the Čech hypercohomology of `Φ_{n-p+1}`. -/
abbrev filteredCechHypercohomology : FilteredObject A ℤᵒᵖ :=
  .ofCocone (((cechHypercohomology A E hE n).mapCocone c).whisker (filteredAbutmentIndex n))

omit [HasExactColimitsOfShape J A] in
/-- The step `p` of the filtration of the Čech hypercohomology in degree `n` of the point of a
cocone on `Φ` is the image of the Čech hypercohomology of `Φ_{n-p+1}`. -/
lemma filteredCechHypercohomology_step (p : ℤᵒᵖ) :
    (filteredCechHypercohomology E hE n c).step p = imageSubobject
      ((cechHypercohomology A E hE n).map (c.ι.app ((n - p.unop + 1 : ℤ) : EInt))) :=
  FilteredObject.ofCocone_step _ p

variable [IsIso (c.ι.app ⊤)]

/-- The filtered abutment of the colimit spectral object is the Čech hypercohomology of the point
of a cocone on `Φ` whose leg at `⊤` is an isomorphism, filtered by the images of the Čech
hypercohomology of the stages of `Φ`. -/
def filteredAbutmentCechTotalColimitSpectralObjectIso :
    (cechTotalColimitSpectralObject Φ E hE).filteredAbutment n ≅
      filteredCechHypercohomology E hE n c :=
  have : IsIso (((cechHypercohomology A E hE n).mapCocone c).ι.app ⊤) :=
    inferInstanceAs (IsIso ((cechHypercohomology A E hE n).map (c.ι.app ⊤)))
  filteredAbutmentIsoOfCocone (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ n)
    ((cechHypercohomology A E hE n).mapCocone c)

/-- On the underlying objects, `filteredAbutmentCechTotalColimitSpectralObjectIso` is the
identification of `H^n(⊥ ≤ ⊤)` with the Čech hypercohomology of `Φ.obj ⊤` followed by the map
induced by the leg of the cocone at `⊤`. -/
@[simp]
lemma filteredAbutmentCechTotalColimitSpectralObjectIso_hom_hom :
    (filteredAbutmentCechTotalColimitSpectralObjectIso E hE hΦ n c).hom.hom =
      (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ n).hom.app ⊤ ≫
        (cechHypercohomology A E hE n).map (c.ι.app ⊤) :=
  have : IsIso (((cechHypercohomology A E hE n).mapCocone c).ι.app ⊤) :=
    inferInstanceAs (IsIso ((cechHypercohomology A E hE n).map (c.ι.app ⊤)))
  filteredAbutmentIsoOfCocone_hom_hom _ _

include hΦ in
/-- **Convergence bounds of the colimit spectral object.** Let `c` be a cocone on `Φ` whose leg at
`⊤` is an isomorphism. If the Čech hypercohomology of `Φ_i` vanishes in the degrees `n` and `n + 1`
for every integer `i ≤ a`, and the leg of `c` at every integer `j ≥ b` induces an isomorphism on
Čech hypercohomology in degree `n`, then the colimit spectral object has convergence bounds `a, b`
in degree `n`. -/
theorem hasConvergenceBounds_cechTotalColimitSpectralObject {a b : ℤ}
    (h₀ : ∀ i : ℤ, i ≤ a → IsZero ((cechHypercohomology A E hE n).obj (Φ.obj i)))
    (h₁ : ∀ i : ℤ, i ≤ a → IsZero ((cechHypercohomology A E hE (n + 1)).obj (Φ.obj i)))
    (h : ∀ j : ℤ, b ≤ j → IsIso ((cechHypercohomology A E hE n).map (c.ι.app j))) :
    (cechTotalColimitSpectralObject Φ E hE).HasConvergenceBounds n a b :=
  have : IsIso (((cechHypercohomology A E hE n).mapCocone c).ι.app ⊤) :=
    inferInstanceAs (IsIso ((cechHypercohomology A E hE n).map (c.ι.app ⊤)))
  .of_cocone (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ n)
    ((cechHypercohomology A E hE n).mapCocone c)
    (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ (n + 1)) h₀ h₁ h

/-- **Strong convergence of the colimit spectral sequence.** Let `Φ` be zero at `⊥` and `c` a cocone
on `Φ` whose leg at `⊤` is an isomorphism. If the colimit spectral object has convergence bounds in
every degree of `I`, for instance by `hasConvergenceBounds_cechTotalColimitSpectralObject`, then the
colimit over a preorder of families of the spectral sequences of the total Čech complexes of `Φ`
converges strongly in the degrees of `I` to the Čech hypercohomology of the point of `c`, filtered
by the images of the Čech hypercohomology of the values of `Φ`. -/
def cechTotalSpectralSequenceStrongConvergence (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a b, (cechTotalColimitSpectralObject Φ E hE).HasConvergenceBounds n a b) :
    (cechTotalSpectralSequence Φ E hE).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) I
      fun n ↦ filteredCechHypercohomology E hE n c :=
  ((strongConvergenceOfHasConvergenceBounds _ I h).ofIso
    (cechTotalSpectralSequenceIso Φ E hE)).ofAbutmentIso fun n _ ↦
      filteredAbutmentCechTotalColimitSpectralObjectIso E hE hΦ n c

/-- The comparison of `cechTotalSpectralSequenceStrongConvergence` between the limit page and the
graded pieces of the abutment is that of the colimit spectral object, for any convergence bounds of
it, through the identifications `cechTotalSpectralSequenceIso` of the spectral sequences and
`filteredAbutmentCechTotalColimitSpectralObjectIso` of the filtered abutments. -/
theorem cechTotalSpectralSequenceStrongConvergence_comparison (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a b, (cechTotalColimitSpectralObject Φ E hE).HasConvergenceBounds n a b)
    (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 ∈ I) {a b : ℤ}
    (hab : (cechTotalColimitSpectralObject Φ E hE).HasConvergenceBounds (pq.1 + pq.2) a b) :
    letI := hab.hasLimitPageAt pq rfl
    letI := (cechTotalSpectralSequenceStrongConvergence E hE hΦ c I h).hasLimitPageAt pq hpq
    (cechTotalSpectralSequenceStrongConvergence E hE hΦ c I h).comparison pq hpq =
      (SpectralSequence.limitPageIsoOfIso (cechTotalSpectralSequenceIso Φ E hE) pq).symm ≪≫
        hab.limitPageIsoGr pq rfl ≪≫ (FilteredObject.gr pq.1).mapIso
          (filteredAbutmentCechTotalColimitSpectralObjectIso E hE hΦ (pq.1 + pq.2) c) := by
  rw [← strongConvergenceOfHasConvergenceBounds_comparison
    (cechTotalColimitSpectralObject Φ E hE) I h pq hpq hab]
  let V := strongConvergenceOfHasConvergenceBounds (cechTotalColimitSpectralObject Φ E hE) I h
  let e := cechTotalSpectralSequenceIso Φ E hE
  let e' (n : ℤ) (_ : n ∈ I) := filteredAbutmentCechTotalColimitSpectralObjectIso E hE hΦ n c
  have h₁ : (V.ofIso e).comparison pq hpq = _ :=
    (V.ofIso_comparison e pq hpq).trans (V.toWeakConvergence.ofIso_comparison e pq hpq)
  have h₂ := ((V.ofIso e).ofAbutmentIso_comparison e' pq hpq).trans
    ((V.ofIso e).toWeakConvergence.ofAbutmentIso_comparison e' pq hpq)
  exact h₂.trans ((congrArg (· ≪≫ _) h₁).trans (Iso.trans_assoc _ _ _))

end Convergence

/-! ### The filtration by internal degree -/

section InternalDegree

variable (P : Cᵒᵖ ⥤ CochainComplex A ℤ)

omit [HasExactColimitsOfShape J A] in
/-- The Čech hypercohomology in degree `n` of the piece `σ^{≥ -i} P` of the filtration by internal
degree vanishes when `n < -i`. -/
lemma isZero_cechHypercohomology_obj_presheafStupidFiltration_obj {i : ℤ} (hi : n < -i) :
    IsZero ((cechHypercohomology A E hE n).obj ((presheafStupidFiltration P).obj i)) :=
  isZero_cechHypercohomology_obj_of_lt E hE _ (-i)
    (fun X _ hq ↦ isZero_presheafStupidFiltration_obj_obj_X P X hq) n hi

/-- **A vanishing criterion for the internal-degree spectral sequence.** The object at `(p, q)` of
every page vanishes when `σ^{≥ -q} P ⟶ σ^{≥ -q-1} P` induces an epimorphism on Čech hypercohomology
in degree `p + q` and a monomorphism in degree `p + q + 1`. -/
theorem isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ)
    [Epi ((cechHypercohomology A E hE (pq.1 + pq.2)).map
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one pq.2).le)))]
    [Mono ((cechHypercohomology A E hE (pq.1 + pq.2 + 1)).map
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one pq.2).le)))] :
    IsZero (((cechTotalSpectralSequence (presheafStupidFiltration P) E hE).page r).X pq) := by
  let Z := cechTotalColimitSpectralObject (presheafStupidFiltration P) E hE
  have hΦ := isZero_presheafStupidFiltration_obj_bot P
  let f : ((pq.2 : ℤ) : EInt) ⟶ ((pq.2 + 1 : ℤ) : EInt) :=
    TauCeti.eIntHomOfLE (lt_add_one pq.2).le
  have : Epi ((Z.botFunctor (pq.1 + pq.2)).map f) := by
    rw [← NatIso.naturality_2 (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ _) f,
      Functor.comp_map]
    infer_instance
  have : Mono ((Z.botFunctor (pq.1 + pq.2 + 1)).map f) := by
    rw [← NatIso.naturality_2 (cechTotalColimitSpectralObjectBotFunctorIso E hE hΦ _) f,
      Functor.comp_map]
    infer_instance
  exact (Z.isZero_spectralSequence_page_X_of_isZero_H' coreE₂Cohomological r hr pq
    (Z.isZero_H_of_epi_of_mono_botFunctor_map f (pq.1 + pq.2) _ rfl)).of_iso
      ((SpectralSequence.pageFunctor A _ 2 r hr ⋙ HomologicalComplex.eval A _ pq).mapIso
        (cechTotalSpectralSequenceIso _ E hE).symm)

/-- **The internal-degree spectral sequence vanishes above the total degree.** The object at
`(p, q)` of every page vanishes when the total degree `p + q` is below the internal degree
`-q-1`. -/
theorem isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X_of_lt (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ) (h : pq.1 + pq.2 < -(pq.2 + 1)) :
    IsZero (((cechTotalSpectralSequence (presheafStupidFiltration P) E hE).page r).X pq) := by
  have h₀ := isZero_cechHypercohomology_obj_presheafStupidFiltration_obj E hE (pq.1 + pq.2) P h
  have h₁ := isZero_cechHypercohomology_obj_presheafStupidFiltration_obj E hE (pq.1 + pq.2 + 1) P
    (i := pq.2) (by lia)
  have := h₀.epi ((cechHypercohomology A E hE (pq.1 + pq.2)).map
    ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one pq.2).le)))
  have := h₁.mono ((cechHypercohomology A E hE (pq.1 + pq.2 + 1)).map
    ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one pq.2).le)))
  exact isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X E hE P r hr pq

omit [HasExactColimitsOfShape J A] in
/-- The step `p` of the internal-degree filtration of the Čech hypercohomology of `P` in degree `n`,
the image of the Čech hypercohomology of `σ^{≥ p-n-1} P`, vanishes for `p ≥ 2n + 2`. -/
lemma filteredCechHypercohomology_presheafStupidFiltrationCocone_step_eq_bot {p : ℤᵒᵖ}
    (hp : 2 * n + 2 ≤ p.unop) :
    (filteredCechHypercohomology E hE n (presheafStupidFiltrationCocone P)).step p = ⊥ := by
  rw [filteredCechHypercohomology_step,
    (isZero_cechHypercohomology_obj_presheafStupidFiltration_obj E hE n P (by lia)).eq_zero_of_src
      ((cechHypercohomology A E hE n).map _), imageSubobject_zero]

variable {P} {b : ℤ} (hP : ∀ X q, q < b → IsZero ((P.obj X).X q))
include hP

omit [HasExactColimitsOfShape J A] in
/-- If `P` vanishes below the degree `b`, the step `p` of the internal-degree filtration of the Čech
hypercohomology of `P` in degree `n`, the image of the Čech hypercohomology of `σ^{≥ p-n-1} P`, is
everything for `p ≤ n + b + 1`. -/
lemma filteredCechHypercohomology_presheafStupidFiltrationCocone_step_eq_top {p : ℤᵒᵖ}
    (hp : p.unop ≤ n + b + 1) :
    (filteredCechHypercohomology E hE n (presheafStupidFiltrationCocone P)).step p = ⊤ := by
  have := isIso_presheafStupidFiltrationι P (n := n - p.unop + 1) fun X i hi ↦ hP X i (by lia)
  rw [filteredCechHypercohomology_step, presheafStupidFiltrationCocone_ι_app,
    imageSubobject_eq_top_iff_epi]
  infer_instance

/-- **The internal-degree spectral sequence vanishes below the lower bound.** If `P` vanishes below
the degree `b`, the object at `(p, q)` of every page vanishes when the internal degree `-q-1` is
below `b`. -/
theorem isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X_of_lt_bound (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ) (h : -(pq.2 + 1) < b) :
    IsZero (((cechTotalSpectralSequence (presheafStupidFiltration P) E hE).page r).X pq) := by
  have := isIso_presheafStupidFiltrationι P (n := pq.2) fun X i hi ↦ hP X i (by lia)
  have := isIso_presheafStupidFiltrationι P (n := pq.2 + 1) fun X i hi ↦ hP X i (by lia)
  have : IsIso ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one pq.2).le)) :=
    IsIso.of_isIso_fac_right (presheafStupidFiltration_map_comp_presheafStupidFiltrationι P _)
  exact isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X E hE P r hr pq

/-- **Convergence bounds of the internal-degree filtration.** If `P` vanishes below the degree `b`,
the colimit spectral object of its filtration by internal degree has the convergence bounds `-n-2`
and `-b` in every degree `n`: the Čech hypercohomology of `σ^{≥ s} P` vanishes in the degrees `n`
and `n + 1` for `s ≥ n + 2`, and `σ^{≥ s} P` is `P` for `s ≤ b`. -/
theorem hasConvergenceBounds_cechTotalColimitSpectralObject_presheafStupidFiltration :
    (cechTotalColimitSpectralObject (presheafStupidFiltration P) E hE).HasConvergenceBounds n
      (-n - 2) (-b) :=
  hasConvergenceBounds_cechTotalColimitSpectralObject E hE
    (isZero_presheafStupidFiltration_obj_bot P) n (presheafStupidFiltrationCocone P)
    (fun _ _ ↦ isZero_cechHypercohomology_obj_presheafStupidFiltration_obj E hE _ P (by lia))
    (fun _ _ ↦ isZero_cechHypercohomology_obj_presheafStupidFiltration_obj E hE _ P (by lia))
    fun j _ ↦ by
      have := isIso_presheafStupidFiltrationι P (n := j) fun X i hi ↦ hP X i (by lia)
      rw [presheafStupidFiltrationCocone_ι_app]
      infer_instance

/-- **Strong convergence of the internal-degree spectral sequence.** If `P` vanishes below some
degree `b`, the colimit over a preorder of families of the spectral sequences of the total Čech
complexes of the filtration of `P` by internal degree converges strongly, in every total degree, to
the Čech hypercohomology of `P`, filtered by the images of the Čech hypercohomology of the brutal
truncations `σ^{≥ s} P`: in degree `n`, the step `p` is the one of `s = p - n - 1`. -/
def presheafStupidFiltrationStrongConvergence :
    (cechTotalSpectralSequence (presheafStupidFiltration P) E hE).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      fun n ↦ filteredCechHypercohomology E hE n (presheafStupidFiltrationCocone P) :=
  cechTotalSpectralSequenceStrongConvergence E hE (isZero_presheafStupidFiltration_obj_bot P) _ _
    fun n _ ↦ ⟨_, _,
      hasConvergenceBounds_cechTotalColimitSpectralObject_presheafStupidFiltration E hE n hP⟩

/-- **Uniform stabilisation of the internal-degree spectral sequence.** If `P` vanishes below the
degree `b`, the internal-degree spectral sequence stabilises at every position of total degree
`p + q` from every page `r ≥ 2` with `r ≥ p + q - b + 3`. In the classical numbering, where the
page `r` is called `r - 1`, this is stabilisation from the page `p + q - b + 2` on. -/
theorem stabilisesAt_cechTotalSpectralSequence_presheafStupidFiltration (pq : ℤ × ℤ) {r : ℤ}
    (hr : 2 ≤ r) (hrb : pq.1 + pq.2 - b + 3 ≤ r) :
    (cechTotalSpectralSequence (presheafStupidFiltration P) E hE).StabilisesAt pq r hr := by
  by_cases h₁ : pq.1 + pq.2 < -(pq.2 + 1)
  · exact SpectralSequence.stabilisesAt_of_isZero _ hr
      (isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X_of_lt E hE P r hr pq h₁)
  by_cases h₂ : -(pq.2 + 1) < b
  · exact SpectralSequence.stabilisesAt_of_isZero _ hr
      (isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X_of_lt_bound E hE hP r hr
        pq h₂)
  exact (SpectralSequence.stabilisesAt_iff_of_iso (cechTotalSpectralSequenceIso _ E hE) pq r hr).1
    ((hasConvergenceBounds_cechTotalColimitSpectralObject_presheafStupidFiltration E hE _
      hP).stabilisesAt pq rfl hr (by lia) (by lia))

end InternalDegree

end TauCeti.CategoryTheory
