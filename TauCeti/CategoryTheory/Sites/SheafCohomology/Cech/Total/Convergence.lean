/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Colimit
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.QuasiIso
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.SpectralObject
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stabilization

/-!
# Strong convergence of the internal-degree spectral sequence of Čech hypercohomology

Let `Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)` be a diagram of presheaves of complexes, for instance
the filtration of a presheaf of complexes `P` by internal degree
(`TauCeti.CategoryTheory.presheafStupidFiltration`). Over a preorder of families, ordered towards
refinements, the spectral objects of the total Čech complexes of `Φ` form a diagram
(`TauCeti.CategoryTheory.cechTotalSpectralObjectDiagram`). When colimits of the shape of the
preorder exist and are exact, as filtered colimits of modules are, its colimit
(`TauCeti.CategoryTheory.cechHypercohomologySpectralObject`) is computed pointwise, and its
spectral sequence is the pagewise colimit `TauCeti.CategoryTheory.cechTotalSpectralSequence` of
the spectral sequences of the families (`TauCeti.CategoryTheory.cechTotalSpectralSequenceIso`),
compatibly with the structure maps (`TauCeti.CategoryTheory.ι_cechTotalSpectralSequenceIso_hom`).
When
`Φ.obj ⊥` is zero, its abutment in degree `n` is the Čech hypercohomology of `Φ.obj ⊤`
(`TauCeti.CategoryTheory.cechHypercohomologySpectralObjectAbutmentIso`), compatibly with the
structure maps from the families.

Now let `P` vanish below a fixed degree `b` at every object. On every family, the total Čech
complex of the piece `σ^{≥ -i} P` of the filtration by internal degree vanishes in the degrees
`< -i`, and the inclusion of `σ^{≥ -j} P` into `P` is an isomorphism for `j ≥ -b`. So in total
degree `n` the spectral object of every family has the convergence bounds `-n-2` and `-b`
(`TauCeti.CategoryTheory.hasConvergenceBounds_cechTotalSpectralObject`), which do not depend on
the family. Convergence bounds pass to colimits
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_isColimit`), so they are bounds of
the colimit spectral object
(`TauCeti.CategoryTheory.hasConvergenceBounds_cechHypercohomologySpectralObject`), and the pagewise
colimit spectral sequence converges strongly, in every total degree, to the filtered abutment of
the colimit spectral object, that is to Čech hypercohomology of `P`
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceStrongConvergence`). In total degree `n` the
filtration is finite: its graded pieces can be nonzero only at the positions `(p, q)` with
`-n-2 ≤ q < -b`, that is at the internal degrees `-q-1` from `b` to `n + 1`. The common lower
bound is what makes these ranges finite.

## Main definitions

* `TauCeti.CategoryTheory.cechHypercohomologySpectralObject Φ E hE`: the colimit over the
  families of the spectral objects of the total Čech complexes of `Φ`.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceIso Φ E hE`: the pagewise colimit spectral
  sequence is the spectral sequence of this colimit spectral object.
* `TauCeti.CategoryTheory.cechHypercohomologySpectralObjectAbutmentIso`: its abutment is Čech
  hypercohomology.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceStrongConvergence`: for the filtration by
  internal degree of a presheaf of complexes vanishing below a fixed degree, the colimit spectral
  sequence converges strongly to the filtered abutment.

## Main results

* `TauCeti.CategoryTheory.hasConvergenceBounds_cechTotalSpectralObject`: the uniform convergence
  bounds of the spectral objects of the families.
* `TauCeti.CategoryTheory.hasConvergenceBounds_cechHypercohomologySpectralObject`: the same
  convergence bounds for the colimit spectral object.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceStrongConvergence_comparison`: the comparison
  of the limit page with the graded pieces of the abutment.
* `TauCeti.CategoryTheory.ι_cechTotalSpectralSequenceIso_hom`,
  `TauCeti.CategoryTheory.ι_cechHypercohomologySpectralObjectAbutmentIso_hom`: compatibility of
  these identifications with the structure maps from the families.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25, for the filtration of the total Čech complex
  of a bounded-below complex by internal degree; Tag 0BK5 (Lemma 24.13) for the convergence of the
  spectral sequence of a finite filtration.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, arXiv:1309.2370v6, Lemma A.4.13, for the spectral sequence of the
  filtration by internal degree in the compact-cover setting.
-/

public section

noncomputable section

open CategoryTheory Limits Abelian.SpectralObject ComposableArrows

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]

/-! ### Convergence bounds on a fixed family -/

section Family

variable (P : Cᵒᵖ ⥤ CochainComplex A ℤ) {b : ℤ} (hP : ∀ X q, q < b → IsZero ((P.obj X).X q))
  {ν : Type w} (W : ν → C)

include hP in
/-- **Uniform convergence bounds.** For a presheaf of complexes `P` vanishing below `b`, the
spectral object of the total Čech complexes of the filtration of `P` by internal degree, on any
family, has the convergence bounds `-n-2` and `-b` in degree `n`: the total Čech complex of
`σ^{≥ -i} P` vanishes in the degrees `< -i`, and `σ^{≥ -j} P` is `P` for `j ≥ -b`. -/
theorem hasConvergenceBounds_cechTotalSpectralObject (n : ℤ) :
    (cechTotalSpectralObject (presheafStupidFiltration P) W).HasConvergenceBounds n
      (-n - 2) (-b) := by
  -- `H^m(⊥ ≤ i)` is the total cohomology of `σ^{≥ -i} P`, which vanishes in the degrees `< -i`
  have hbot (m i : ℤ) (hmi : m < -i) : IsZero (((cechTotalSpectralObject
      (presheafStupidFiltration P) W).H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_cechTotalComplexFunctor_obj_X W _ (-i)
      (fun X q hq ↦ isZero_presheafStupidFiltration_obj_obj_X P X hq) m hmi)).of_iso
      (CochainComplex.spectralObjectHBotIso _
        ((cechTotalComplexFunctor W).map_isZero (isZero_presheafStupidFiltration_obj_bot P)) i m)
  -- `H^m(j ≤ ⊤)` is the cohomology of the mapping cone of an isomorphism for `j ≥ -b`
  have htop (m j : ℤ) (hj : -b ≤ j) : IsZero (((cechTotalSpectralObject
      (presheafStupidFiltration P) W).H m).obj (mk₁ (homOfLE (le_top : (j : EInt) ≤ ⊤)))) := by
    have := isIso_presheafStupidFiltrationι_of_le P hP hj
    have : IsIso ((presheafStupidFiltration P).map (homOfLE (le_top : (j : EInt) ≤ ⊤)) ≫
        presheafStupidFiltrationι P ⊤) := by
      rw [presheafStupidFiltration_map_comp_presheafStupidFiltrationι]
      infer_instance
    have := IsIso.of_isIso_comp_right
      ((presheafStupidFiltration P).map (homOfLE (le_top : (j : EInt) ≤ ⊤)))
      (presheafStupidFiltrationι P ⊤)
    exact (((CochainComplex.quasiIso_iff_acyclic_mappingCone
      ((cechTotalComplexFunctor W).map ((presheafStupidFiltration P).map
        (homOfLE (le_top : (j : EInt) ≤ ⊤))))).1 inferInstance m).isZero_homology).of_iso
      (CochainComplex.spectralObjectHIso _ _ m)
  exact HasConvergenceBounds.of_isZero (fun i hi ↦ hbot n i (by lia))
    (fun i hi ↦ hbot (n + 1) i (by lia)) (fun j hj ↦ htop _ j hj) (fun j hj ↦ htop _ j hj)

end Family

/-! ### The colimit over a preorder of families -/

section Colimit

variable {J : Type t} [Preorder J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

/-- The **spectral object of Čech hypercohomology** of a diagram `Φ` of presheaves of complexes,
over a preorder of families ordered towards refinements: the colimit of the spectral objects of
the total Čech complexes of `Φ` on the families, computed pointwise. -/
abbrev cechHypercohomologySpectralObject {ι' : Type*} [Category ι']
    (Φ : ι' ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)) (E : J → FormalCoproduct.{w} C)
    (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) : Abelian.SpectralObject A ι' :=
  colimit (cechTotalSpectralObjectDiagram Φ E hE)

/-- The pagewise colimit `cechTotalSpectralSequence Φ E hE` of the spectral sequences of the
total Čech complexes of `Φ` on the families is the spectral sequence of the colimit
`cechHypercohomologySpectralObject Φ E hE` of their spectral objects. -/
def cechTotalSpectralSequenceIso (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ))
    (E : J → FormalCoproduct.{w} C) (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) :
    cechTotalSpectralSequence Φ E hE ≅
      (cechHypercohomologySpectralObject Φ E hE).spectralSequence coreE₂Cohomological :=
  HasColimit.isoOfNatIso (cechTotalSpectralSequenceDiagramIso Φ E hE) ≪≫
    (preservesColimitIso (spectralSequenceFunctor coreE₂Cohomological)
      (cechTotalSpectralObjectDiagram Φ E hE)).symm

/-- The identification `cechTotalSpectralSequenceIso` is compatible with the structure maps from
the families: after the inclusion of the spectral sequence of a family into the pagewise colimit,
it is the morphism of spectral sequences induced by the inclusion of its spectral object into the
colimit spectral object. -/
@[reassoc (attr := simp)]
lemma ι_cechTotalSpectralSequenceIso_hom (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ))
    (E : J → FormalCoproduct.{w} C) (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) (j : J) :
    colimit.ι (cechTotalSpectralSequenceDiagram Φ E hE) j ≫
        (cechTotalSpectralSequenceIso Φ E hE).hom =
      spectralSequenceMap coreE₂Cohomological
        (colimit.ι (cechTotalSpectralObjectDiagram Φ E hE) j) := by
  rw [cechTotalSpectralSequenceIso, Iso.trans_hom, Iso.symm_hom,
    HasColimit.ι_isoOfNatIso_hom_assoc, ι_preservesColimitIso_inv, spectralSequenceFunctor_map,
    cechTotalSpectralSequenceDiagramIso_hom_app]
  exact Category.id_comp _

variable {E : J → FormalCoproduct.{w} C} {hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)}
  {Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)} (hΦ : IsZero (Φ.obj ⊥))

/-- When `Φ.obj ⊥` is zero, the abutment in degree `n` of the spectral object of Čech
hypercohomology of `Φ` is the Čech hypercohomology of `Φ.obj ⊤` in degree `n`: both are colimits
over the families of the total Čech cohomology of `Φ.obj ⊤`
(`cechTotalSpectralObjectAbutmentIso`). -/
def cechHypercohomologySpectralObjectAbutmentIso (n : ℤ) :
    (cechHypercohomologySpectralObject Φ E hE).abutment n ≅
      (cechHypercohomology A E hE n).obj (Φ.obj ⊤) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves ((evaluation _ A).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))
      (isColimitOfPreserves (hFunctor n)
        (colimit.isColimit (cechTotalSpectralObjectDiagram Φ E hE))))
    (colimit.isColimit ((cechHypercohomologyDiagram A E hE n).flip.obj (Φ.obj ⊤)))
    (NatIso.ofComponents (fun j ↦ cechTotalSpectralObjectAbutmentIso hΦ (E j).obj n)
      fun {i j} f ↦ by
        have h := cechTotalSpectralObjectMap_hom_app_abutmentIso_hom hΦ (hE (leOfHom f)).some n
        rw [← cechTotalSpectralObjectDiagram_map Φ E hE f, ← cechTotalComplexHomologyMap_app,
          ← cechHypercohomologyDiagram_map A E hE n f] at h
        exact h)

/-- The identification `cechHypercohomologySpectralObjectAbutmentIso` of the abutment with Čech
hypercohomology is compatible with the structure maps from the families: on each family it is the
identification `cechTotalSpectralObjectAbutmentIso` of the abutment with total Čech cohomology. -/
@[reassoc (attr := simp)]
lemma ι_cechHypercohomologySpectralObjectAbutmentIso_hom (n : ℤ) (j : J) :
    ((colimit.ι (cechTotalSpectralObjectDiagram Φ E hE) j).hom n).app
        (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (cechHypercohomologySpectralObjectAbutmentIso hΦ n).hom =
      (cechTotalSpectralObjectAbutmentIso hΦ (E j).obj n).hom ≫
        (cechHypercohomologyι E hE n j).app (Φ.obj ⊤) := by
  simp only [cechHypercohomologySpectralObjectAbutmentIso, cechHypercohomologyι_app,
    IsColimit.coconePointsIsoOfNatIso_hom]
  exact IsColimit.ι_map (isColimitOfPreserves
    ((evaluation (ComposableArrows EInt 1) A).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))
    (isColimitOfPreserves (hFunctor n) (colimit.isColimit (cechTotalSpectralObjectDiagram Φ E hE))))
    _ _ j

section StrongConvergence

variable (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) {b : ℤ}
  (hP : ∀ X q, q < b → IsZero ((P.obj X).X q))

include hP in
/-- **Convergence bounds of the spectral object of Čech hypercohomology.** For a presheaf of
complexes `P` vanishing below `b`, the colimit over the families of the spectral objects of the
filtration of `P` by internal degree has the convergence bounds `-n-2` and `-b` in degree `n`,
like the spectral object of every family (`hasConvergenceBounds_cechTotalSpectralObject`). -/
theorem hasConvergenceBounds_cechHypercohomologySpectralObject (n : ℤ) :
    (cechHypercohomologySpectralObject (presheafStupidFiltration P) E hE).HasConvergenceBounds n
      (-n - 2) (-b) :=
  HasConvergenceBounds.of_isColimit (colimit.isColimit _) fun j ↦
    hasConvergenceBounds_cechTotalSpectralObject P hP (E j).obj n

/-- **Strong convergence of the internal-degree spectral sequence of Čech hypercohomology.** For a
presheaf of complexes `P` vanishing below a fixed degree `b` at every object, the pagewise colimit
over the families of the spectral sequences of the filtrations of the total Čech complexes of `P`
by internal degree converges strongly, in every total degree, to the filtered abutment of the
spectral object of Čech hypercohomology, whose underlying object is the Čech hypercohomology of
`P` (`cechHypercohomologySpectralObjectAbutmentIso`). -/
def cechTotalSpectralSequenceStrongConvergence :
    (cechTotalSpectralSequence (presheafStupidFiltration P) E hE).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (cechHypercohomologySpectralObject (presheafStupidFiltration P) E hE).filteredAbutment :=
  (strongConvergenceOfHasConvergenceBounds _ Set.univ fun n _ ↦
    ⟨_, _, hasConvergenceBounds_cechHypercohomologySpectralObject P E hE hP n⟩).ofIso
    (cechTotalSpectralSequenceIso _ E hE).symm

/-- The comparison `E_∞ ≅ gr` of `cechTotalSpectralSequenceStrongConvergence` at `pq` is the
isomorphism of limit pages induced by `cechTotalSpectralSequenceIso`, followed by the limit-page
identification of any convergence bounds of the spectral object of Čech hypercohomology in the
total degree of `pq`, for instance those of
`hasConvergenceBounds_cechHypercohomologySpectralObject`. In particular it does not depend on the
lower bound `b` of `P`. -/
theorem cechTotalSpectralSequenceStrongConvergence_comparison (pq : ℤ × ℤ) {a' b' : ℤ}
    (hab : (cechHypercohomologySpectralObject (presheafStupidFiltration P) E
      hE).HasConvergenceBounds (pq.1 + pq.2) a' b') :
    let := (cechTotalSpectralSequenceStrongConvergence P E hE hP).hasLimitPageAt pq (Set.mem_univ _)
    let := hab.hasLimitPageAt pq rfl
    (cechTotalSpectralSequenceStrongConvergence P E hE hP).comparison pq (Set.mem_univ _) =
      SpectralSequence.limitPageIsoOfIso
          (cechTotalSpectralSequenceIso (presheafStupidFiltration P) E hE) pq ≪≫
        hab.limitPageIsoGr pq rfl := by
  intro _ _
  have h : (SpectralSequence.limitPageIsoOfIso
      (cechTotalSpectralSequenceIso (presheafStupidFiltration P) E hE).symm pq).symm =
      SpectralSequence.limitPageIsoOfIso
        (cechTotalSpectralSequenceIso (presheafStupidFiltration P) E hE) pq := by
    ext
    simp
  unfold cechTotalSpectralSequenceStrongConvergence
  rw [SpectralSequence.StrongConvergence.ofIso_comparison,
    SpectralSequence.WeakConvergence.ofIso_comparison, h]
  -- the degree and the filtration index of `pq` are `pq.1 + pq.2` and `pq.1` by definition
  exact congrArg (_ ≪≫ ·) (strongConvergenceOfHasConvergenceBounds_comparison _ _ _ pq _ hab)

end StrongConvergence

end Colimit

end TauCeti.CategoryTheory
