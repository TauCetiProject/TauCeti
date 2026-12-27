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
# High-degree line bundles on families of curves

Over a ring `R`, let `X` be a proper smooth family of curves with geometrically connected fibres,
covered by two affine opens, and let `L` be a line bundle on `X` whose global sections and first
cohomology are finite modules. If the closed fibres have genus `γ` and `L` has the same degree
`d > 2γ - 2` on all of them, then the global sections of `L` are projective of rank `d + 1 - γ`, its
first cohomology is zero, and its global sections commute with every base change
(`InvertibleSheaf.projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree`).

The proof combines Riemann–Roch on the closed fibres
(`TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic`) with cohomology and base change
(`TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange`). The curves of the family may vary
and `R` need not be Noetherian. When the family is the base change of a fixed curve over a field and
`R` is Noetherian, `TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family` gives the
corresponding results without the cover and finiteness hypotheses.

As in `TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic`, the genus of a curve is
written as the dimension of the first cohomology of its structure sheaf.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.11 and Chapter IV, Example 1.3.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {R : Type u} [CommRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)

include hU hV hUV in
/-- **Cohomology and base change for a line bundle of high degree on a family of curves.** Let `X`
be a proper smooth curve over `Spec R` with geometrically connected fibres, covered by two affine
opens, and let `L` be a line bundle on `X` whose global sections and first cohomology are finite
`R`-modules. If the closed fibres have genus `γ` and `L` has degree `d > 2γ - 2` on each of them,
then the global sections of `L` are projective of rank `d + 1 - γ`, its first cohomology vanishes,
and its global sections commute with base change to every `R`-algebra. The rank is written with
`Int.toNat`; the bound on `d` makes `d + 1 - γ` nonnegative. -/
theorem projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree
    (L : InvertibleSheaf X) {γ : ℕ} {d : ℤ} (hd : 2 * (γ : ℤ) - 2 < d)
    [Module.Finite R (Cohomology L.obj 0)] [Module.Finite R (Cohomology L.obj 1)]
    (hg : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → finrank p.asIdeal.ResidueField
      (Cohomology (trivial (Limits.pullback (X ↘ Spec (.of R))
        (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) = γ)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d) :
    Module.Projective R (Cohomology L.obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology L.obj 0) = (fun _ ↦ (d + 1 - γ).toNat) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  -- `X` is separated, being proper over an affine base, so the intersection is affine.
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hInter := hU.inf hV
  have hfib (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.algebraMap R p.asIdeal.ResidueField))).obj L.obj) 1) ∧
      finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField))).obj
          L.obj) 0) = (d + 1 - γ).toNat := by
    rw [← residueFiber_obj]
    let K := p.asIdeal.ResidueField
    let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
    have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.algebraMap R K) := IsPullback.of_hasPullback _ _
    have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
    have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback H inferInstance
    have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback H inferInstance
    have hlt : 2 * (finrank K (Cohomology (trivial Y).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree K := by
      rwa [hg p hp, hL p hp]
    refine ⟨subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree _ hlt, ?_⟩
    have h := finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth _ hlt
    rw [hg p hp, hL p hp] at h
    exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat h)
  have hvan p hp := (hfib p hp).1
  have hrank p hp := (hfib p hp).2
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have hfree : Scheme.Modules.isFiniteLocallyFree X L.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hfree hU
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hfree hV
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hfree hInter
  have := (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hInter hUV).mpr hvan
  have := finitePresentation_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV _ hvan hrank
  exact ⟨projective_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV hvan,
    rankAtStalk_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV _ hvan hrank,
    inferInstance, fun _ _ _ _ _ _ H ↦
      bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H L.obj hU hV hInter hUV⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
