/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Line bundles of positive degree on genus-one curves and families

On a smooth proper geometrically connected curve of genus one, `2g - 2 = 0`. So Riemann–Roch says
that a line bundle `M` of positive degree has vanishing first cohomology
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.subsingleton_cohomology_one_of_genus_eq_one`) and
exactly `deg M` independent global sections
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.finrank_cohomology_zero_of_genus_eq_one`).

Over a ring `R`, let a proper smooth family of curves with geometrically connected fibres be covered
by two affine opens, and let `L` be a line bundle on it whose global sections and first cohomology
are finite modules. If the closed fibres have genus one and `L` has the same degree `d > 0` on all
of them, then the global sections of `L` are projective of rank `d`, its first cohomology is zero,
and its global sections commute with every base change
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.cohomology_of_genus_eq_one_fibers`). The proof combines
the statements on the closed fibres with cohomology and base change
(`TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange`). No section of the family is
needed.

As in `TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic`, the genus of a curve is
written as the dimension of the first cohomology of its structure sheaf.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1–2.2.
* R. Hartshorne, *Algebraic Geometry*, Theorems III.12.11 and IV.1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

section Field

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
  [GeometricallyConnected (Y ↘ Spec (.of k))]

/-- On a smooth proper geometrically connected curve of genus one, a line bundle of positive degree
has vanishing first cohomology. -/
theorem subsingleton_cohomology_one_of_genus_eq_one (M : InvertibleSheaf Y)
    (hg : finrank k (Cohomology (trivial Y).obj 1) = 1) (hM : 0 < M.eulerDegree k) :
    Subsingleton (Cohomology M.obj 1) :=
  M.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree (k := k)
    (by rw [hg]; omega)

/-- On a smooth proper geometrically connected curve of genus one, the global sections of a line
bundle `M` of positive degree have dimension `deg M`. -/
theorem finrank_cohomology_zero_of_genus_eq_one (M : InvertibleSheaf Y)
    (hg : finrank k (Cohomology (trivial Y).obj 1) = 1) (hM : 0 < M.eulerDegree k) :
    (finrank k (Cohomology M.obj 0) : ℤ) = M.eulerDegree k := by
  rw [M.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth (by rw [hg]; omega), hg]
  omega

end Field

variable {R : Type u} [CommRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)

include hU hV hUV in
/-- **Cohomology and base change for a line bundle of positive degree on a genus-one family.** Let
`X` be a proper smooth curve over `Spec R` with geometrically connected fibres, covered by two
affine opens, and let `L` be a line bundle on `X` whose global sections and first cohomology are
finite `R`-modules. If the closed fibres have genus one and `L` has degree `d > 0` on each of them,
then the global sections of `L` are projective of rank `d`, its first cohomology vanishes, and its
global sections commute with base change to every `R`-algebra. -/
theorem cohomology_of_genus_eq_one_fibers (L : InvertibleSheaf X) {d : ℕ} (hd : 0 < d)
    [Module.Finite R (Cohomology L.obj 0)] [Module.Finite R (Cohomology L.obj 1)]
    (hg : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → finrank p.asIdeal.ResidueField
      (Cohomology (trivial (Limits.pullback (X ↘ Spec (.of R))
        (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) = 1)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d) :
    Module.Projective R (Cohomology L.obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology L.obj 0) = (fun _ ↦ d) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  -- `X` is separated, being proper over an affine base, so the intersection is affine.
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hInter := hU.inf hV
  simp only [residueFiber_def] at hL
  let M (p : PrimeSpectrum R) := (InvertibleSheaf.pullback (pullback.fst (X ↘ Spec (.of R))
    (Spec.algebraMap R p.asIdeal.ResidueField))).obj L
  have hfib (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
      Subsingleton (Cohomology (M p).obj 1) ∧
        finrank p.asIdeal.ResidueField (Cohomology (M p).obj 0) = d := by
    let K := p.asIdeal.ResidueField
    let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
    have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.algebraMap R K) := IsPullback.of_hasPullback _ _
    have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
    have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback H inferInstance
    have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback H inferInstance
    have hpos : 0 < (M p).eulerDegree K := by rw [hL p hp]; exact_mod_cast hd
    exact ⟨subsingleton_cohomology_one_of_genus_eq_one _ (hg p hp) hpos,
      by exact_mod_cast (finrank_cohomology_zero_of_genus_eq_one _ (hg p hp) hpos).trans (hL p hp)⟩
  have hvan p hp := (hfib p hp).1
  have hrank p hp := (hfib p hp).2
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have hfree : Scheme.Modules.isFiniteLocallyFree X L.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hfree hU
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hfree hV
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hfree hInter
  have := (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hInter hUV).mpr hvan
  have := finitePresentation_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV d hvan hrank
  exact ⟨projective_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV hvan,
    rankAtStalk_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV d hvan hrank,
    inferInstance, fun _ _ _ _ _ _ H ↦
      bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H L.obj hU hV hInter hUV⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
