/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Comp.Basic
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic

/-!
# Right derived functors of a composite with one nonzero row

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories, where `C` and `D`
have enough injectives, `G` is left exact and `F` sends injective objects to right acyclic objects
for `G`. Let `X` be an object of `C` at which the right derived functors of `F` vanish outside
degree `a`. Then the right derived functors of the composite are those of `G`, shifted by `a`:

`Rᵃ⁺ⁿ(F ⋙ G)(X) ≅ RⁿG(RᵃF(X))`

(`CategoryTheory.Functor.rightDerivedCompObjIsoOfOneRow`), naturally in `X`. In degrees below `a`
those of the composite vanish (`CategoryTheory.Functor.isZero_rightDerived_comp_obj_of_lt`). In the
spectral sequence `RᵖG(RᵠF(X)) ⇒ Rᵖ⁺ᵠ(F ⋙ G)(X)` there is at most one nonzero row. No spectral
sequence is used: `RF⁺(X[0])` has cohomology only in degree `a`, so it is `RᵃF(X)` placed in degree
`a`, and `R(F ⋙ G)⁺` is the composite of `RF⁺` and `RG⁺`.

If `a = 0` and `F` is also left exact,
`CategoryTheory.Functor.rightDerivedCompObjIsoOfRightAcyclic` gives the comparison
with `RⁿG(F(X))` in place of `RⁿG(R⁰F(X))`.

## Main definitions

* `CategoryTheory.Functor.rightDerivedCompObjIsoOfOneRow`: the isomorphism
  `Rᵃ⁺ⁿ(F ⋙ G)(X) ≅ RⁿG(RᵃF(X))`, with component formula
  `CategoryTheory.Functor.rightDerivedCompObjIsoOfOneRow_hom` and naturality
  `CategoryTheory.Functor.rightDerivedCompObjIsoOfOneRow_hom_naturality`.

The one-row comparison is adapted from Richard Eager’s unpublished Lean formalization of
Grassmannians.

## References

* [Stacks Project, Lemma 13.22.2 (Tag 015N)](https://stacks.math.columbia.edu/tag/015N), the
  spectral sequence of a composite.
* H. H. Andersen, *The first cohomology group of a line bundle on G/B*, Invent. Math. 51 (1979),
  p. 289, Corollary 1.3, for cohomology of homogeneous bundles from rational `B`-modules
  along `G/B → G/P → Spec k` over an algebraically closed field with fibre cohomology
  concentrated in one degree.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits

universe v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [EnoughInjectives D]
  {E : Type u''} [Category.{v''} E] [Abelian E] (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [PreservesFiniteLimits G]
  (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {X Y : C}

/-- **One nonzero row.** Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors of abelian categories,
where `C` and `D` have enough injectives, `G` is left exact and `F` sends injective objects to right
acyclic objects for `G`. If the right derived functors of `F` at `X` vanish outside degree `a`, then
`Rᵐ(F ⋙ G)(X) ≅ RⁿG(RᵃF(X))` for `m = a + n`. -/
def rightDerivedCompObjIsoOfOneRow {a : ℕ} (hX : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj X))
    (n m : ℕ) (h : a + n = m) :
    ((F ⋙ G).rightDerived m).obj X ≅ (G.rightDerived n).obj ((F.rightDerived a).obj X) :=
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  letI := HasDerivedCategory.standard E
  (F.rightDerivedCompPlusHomologyIso G
      (fun I hI ↦ (G.isRightAcyclic_iff _).2 ((G.rightAcyclic_iff _).1 (hFG I hI))) m).app X ≪≫
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor E m).mapIso
      (F.rightDerivedFunctorPlusObjSingleIso hX) ≪≫
    (G.rightDerivedFunctorPlusSingleHomologyIso a n m (by exact_mod_cast h)).app _

/-- The one-row map is the comparison for the composite, followed by `Hᵐ ∘ RG⁺` applied to the
identification of `RF⁺(X[0])` with `RᵃF(X)` placed in degree `a`, and by the shift comparison. -/
lemma rightDerivedCompObjIsoOfOneRow_hom {a : ℕ}
    (hX : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj X)) (n m : ℕ) (h : a + n = m) :
    letI := HasDerivedCategory.standard C
    letI := HasDerivedCategory.standard D
    letI := HasDerivedCategory.standard E
    (F.rightDerivedCompObjIsoOfOneRow G hFG hX n m h).hom =
      (F.rightDerivedCompPlusHomologyIso G (fun I hI ↦
        (G.isRightAcyclic_iff _).2 ((G.rightAcyclic_iff _).1 (hFG I hI))) m).hom.app X ≫
      (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor E m).map
        (F.rightDerivedFunctorPlusObjSingleIso hX).hom ≫
      (G.rightDerivedFunctorPlusSingleHomologyIso a n m (by exact_mod_cast h)).hom.app
        ((F.rightDerived a).obj X) := by
  simp only [rightDerivedCompObjIsoOfOneRow, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]

/-- The isomorphism `Rᵐ(F ⋙ G)(X) ≅ RⁿG(RᵃF(X))` is natural in `X`. -/
@[reassoc]
lemma rightDerivedCompObjIsoOfOneRow_hom_naturality (f : X ⟶ Y) {a : ℕ}
    (hX : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj X))
    (hY : ∀ q, q ≠ a → IsZero ((F.rightDerived q).obj Y)) (n m : ℕ) (h : a + n = m) :
    ((F ⋙ G).rightDerived m).map f ≫ (F.rightDerivedCompObjIsoOfOneRow G hFG hY n m h).hom =
      (F.rightDerivedCompObjIsoOfOneRow G hFG hX n m h).hom ≫
        (G.rightDerived n).map ((F.rightDerived a).map f) := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  let := HasDerivedCategory.standard E
  have h₁ := (F.rightDerivedCompPlusHomologyIso G (fun I hI ↦
    (G.isRightAcyclic_iff _).2 ((G.rightAcyclic_iff _).1 (hFG I hI))) m).hom.naturality f
  have h₂ := congrArg (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor E m).map
    (F.rightDerivedFunctorPlusObjSingleIso_hom_naturality f hX hY)
  have h₃ := (G.rightDerivedFunctorPlusSingleHomologyIso a n m (by exact_mod_cast h)).hom.naturality
    ((F.rightDerived a).map f)
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃
  simp only [rightDerivedCompObjIsoOfOneRow_hom, Functor.comp_map, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

end CategoryTheory.Functor
