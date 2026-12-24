/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Linear systems of positive multiples of a section of a genus-one family

Let `π : X ⟶ S` be a separated smooth curve with a section `s`, and `𝒪(n s)` the line bundle of
the multiple `n s` (`TauCeti.AlgebraicGeometry.sectionDivisorLineBundle`). It has degree `n` on
every proper fibre over a field. If the fibre is moreover connected of genus one
and `n > 0`, then by Riemann–Roch the first cohomology of the pullback of `𝒪(n s)` vanishes and
its global sections have dimension `n`
(`TauCeti.AlgebraicGeometry.cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one`).

Over a ring `R`, let a proper smooth family with geometrically connected fibres be covered by two
affine opens, and suppose that the global sections and the first cohomology of `𝒪(n s)` are finite
modules. Then genus one on the closed fibres makes the global sections finite projective and the
first cohomology zero, and the base change map of the global sections is bijective for every algebra
over the base
(`TauCeti.AlgebraicGeometry.cohomology_sectionDivisorLineBundle_of_genus_eq_one_fibers`). The
proof combines Riemann–Roch on the closed fibres with cohomology and base change
(`TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange`). The result concerns global
sections over an affine base and holds under the cover and finiteness hypotheses above.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1–2.2.
* R. Hartshorne, *Algebraic Geometry*, Theorems III.12.11 and IV.1.3.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section Fibers

variable {S X : Scheme.{u}} {π : X ⟶ S} [IsSeparated π] [SmoothOfRelativeDimension 1 π]
  {s : S ⟶ X} (hs : s ≫ π = 𝟙 _) (n : ℕ)

/-- **`𝒪(n s)` on a genus-one fibre.** Let `Y` be a connected proper fibre over a field `k` with
`H¹(Y, 𝒪_Y)` finite-dimensional and genus one. Then the pullback of `𝒪(n s)` to `Y` for `n > 0` has
vanishing first cohomology and global sections of dimension `n`. -/
theorem cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one (hn : 0 < n) (k : Type u)
    [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [ConnectedSpace Y] [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Y).obj 1)]
    (hg : Y.genus k = 1) {g : Y ⟶ X} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
    Subsingleton
        (Cohomology ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs n)).obj 1) ∧
      finrank k
          (Cohomology ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs n)).obj 0) =
        n := by
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
  -- The base change of the section is a rational point, so the connected fibre is geometrically
  -- connected.
  have : GeometricallyConnected (Y ↘ Spec (.of k)) := geometricallyConnected_of_section
    (H.lift_snd (t ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
  set M := (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs n)
  have hdeg : M.eulerDegree k = n :=
    eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n k H
  rw [Scheme.genus_def] at hg
  have hlt : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) : ℤ) - 2 <
      M.eulerDegree k := by
    rw [hdeg, hg]
    omega
  refine ⟨M.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree hlt, ?_⟩
  have h := M.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth hlt
  rw [hdeg, hg] at h
  omega

end Fibers

variable {R : Type u} [CommRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)

include hU hV hUV in
/-- **Cohomology and base change for `𝒪(n s)` on a genus-one family.** Let `X` be a proper smooth
curve over `Spec R` with geometrically connected fibres and a section `s`, covered by two affine
opens, and let `n > 0`. If the global sections and the first cohomology of `𝒪(n s)` are finite
`R`-modules and the closed fibres have genus one, then the global sections of `𝒪(n s)` are finite
projective, its first cohomology vanishes, and its global sections commute with base change to every
`R`-algebra. -/
theorem cohomology_sectionDivisorLineBundle_of_genus_eq_one_fibers (n : ℕ) (hn : 0 < n)
    [Module.Finite R (Cohomology (sectionDivisorLineBundle hs n).obj 0)]
    [Module.Finite R (Cohomology (sectionDivisorLineBundle hs n).obj 1)]
    (hg : ∀ (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      let t := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
      let Y := pullback (X ↘ Spec (.of R)) t
      let : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
      finrank p.asIdeal.ResidueField (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1) :
    Module.Finite R (Cohomology (sectionDivisorLineBundle hs n).obj 0) ∧
      Module.Projective R (Cohomology (sectionDivisorLineBundle hs n).obj 0) ∧
      Subsingleton (Cohomology (sectionDivisorLineBundle hs n).obj 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective
          (cohomologyBaseChange H.toCommSq (sectionDivisorLineBundle hs n).obj 0) := by
  set L := sectionDivisorLineBundle hs n
  -- `X` is separated, being proper over an affine base, so the intersection is affine.
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hInter := hU.inf hV
  have hfib (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj L.obj) 1) ∧
      finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
          (algebraMap R p.asIdeal.ResidueField))))).obj L.obj) 0) = n := by
    let t := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let Y := pullback (X ↘ Spec (.of R)) t
    let : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
    have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of p.asIdeal.ResidueField))
        (X ↘ Spec (.of R)) t := IsPullback.of_hasPullback _ _
    have : IsProper (Y ↘ Spec (.of p.asIdeal.ResidueField)) :=
      MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
    have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of p.asIdeal.ResidueField)) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
    have : GeometricallyConnected (Y ↘ Spec (.of p.asIdeal.ResidueField)) :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) H inferInstance
    have := GeometricallyConnected.connectedSpace_of_subsingleton
      (Y ↘ Spec (.of p.asIdeal.ResidueField))
    exact cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one hs n hn
      p.asIdeal.ResidueField (by rw [Scheme.genus_def]; exact hg p hp) H
  have hvan p hp := (hfib p hp).1
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have hL : Scheme.Modules.isFiniteLocallyFree X L.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hL hU
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hL hV
  have := L.obj.flat_sectionsBase_of_isAffineOpen R hL hInter
  have := (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hInter hUV).mpr hvan
  have := finitePresentation_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV n hvan
    fun p hp ↦ (hfib p hp).2
  refine ⟨inferInstance, projective_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV hvan,
    inferInstance, fun _ _ _ _ _ _ H ↦ ?_⟩
  exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H L.obj hU hV hInter hUV

end TauCeti.AlgebraicGeometry
