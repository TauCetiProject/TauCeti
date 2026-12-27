/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.PositiveDegree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Linear systems of positive multiples of a section of a genus-one family

Let `π : X ⟶ S` be a separated smooth curve with a section `s`, and `𝒪(n s)` the line bundle of
the multiple `n s` (`TauCeti.AlgebraicGeometry.sectionDivisorLineBundle`). It has degree `n` on
every proper fibre over a field. If the fibre is moreover connected of genus one
and `n > 0`, then by Riemann–Roch the first cohomology of the pullback of `𝒪(n s)` vanishes and
its global sections have dimension `n`
(`subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one`).

Over a ring `R`, let a proper smooth family with geometrically connected fibres be covered by two
affine opens, and suppose that the global sections and the first cohomology of `𝒪(n s)` are finite
modules. Then genus one on the closed fibres makes the global sections projective of rank `n` and
the first cohomology zero, and the base change map of the global sections is bijective for every
algebra over the base
(`projective_and_subsingleton_cohomology_sectionDivisorLineBundle_of_genus_eq_one`). The
result concerns global sections over an affine base and holds under the cover and finiteness
hypotheses above.

Over a Noetherian affine base no cover or finiteness assumption is needed. Genus one
on closed fibres gives the same cohomology conclusions, lifting from any quotient ring for
`n > 0`, and global generation for `n ≥ 2`.

These are the cases `𝒪(n s)` of the results for line bundles of positive degree in
`TauCeti.AlgebraicGeometry.Curves.Genus.One.PositiveDegree`.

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

/-- **`𝒪(n s)` on a genus-one fibre.** Let `Y` be a connected proper fibre of genus one over a
field `k`. Then the pullback of `𝒪(n s)` to `Y` for `n > 0` has vanishing first cohomology and
global sections of dimension `n`. -/
theorem subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one
    (hn : 0 < n) (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [ConnectedSpace Y]
    (hg : finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1)
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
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
  let M := (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs n)
  have hdeg : M.eulerDegree k = n :=
    eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n k H
  have hM : 0 < M.eulerDegree k := by rw [hdeg]; exact_mod_cast hn
  exact ⟨M.subsingleton_cohomology_one_of_genus_eq_one hg hM,
    by exact_mod_cast (M.finrank_cohomology_zero_eq_eulerDegree_of_genus_eq_one hg hM).trans hdeg⟩

/-- On a connected proper genus-one fibre, the space of sections of the nth tensor power of
`𝒪(s)` has dimension `n` for `n > 0`. -/
theorem finrank_cohomology_pullback_objTensorPow_sectionDivisorLineBundle_of_genus_eq_one
    (hn : 0 < n) (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [ConnectedSpace Y]
    (hg : finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1)
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
    finrank k (Cohomology ((Scheme.Modules.pullback g).obj
      (TauCeti.tensorPow (sectionDivisorLineBundle hs 1).obj n)) 0) = n := by
  obtain ⟨e⟩ := nonempty_iso_sectionDivisorLineBundle_tensorPow hs n
  exact (cohomologyBaseLinearEquivOfIso k
    ((Scheme.Modules.pullback g).mapIso e) 0).finrank_eq.symm.trans
    (subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one
      hs n hn k hg H).2

end Fibers

variable {R : Type u} [CommRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)

omit [GeometricallyConnected (X ↘ Spec (.of R))] in
private theorem eulerDegree_residueFiber_sectionDivisorLineBundle (n : ℕ) (p : PrimeSpectrum R) :
    ((sectionDivisorLineBundle hs n).residueFiber p).eulerDegree p.asIdeal.ResidueField = n := by
  let K := p.asIdeal.ResidueField
  let Y := pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.algebraMap R K) := IsPullback.of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  rw [InvertibleSheaf.residueFiber_def]
  exact eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n K H

include hU hV hUV in
/-- **Cohomology and base change for `𝒪(n s)` on a genus-one family.** Let `X` be a proper smooth
curve over `Spec R` with geometrically connected fibres and a section `s`, covered by two affine
opens, and let `n > 0`. If the global sections and the first cohomology of `𝒪(n s)` are finite
`R`-modules and the closed fibres have genus one, then the global sections of `𝒪(n s)` are
projective of rank `n`, its first cohomology vanishes, and its global sections commute with base
change to every `R`-algebra. -/
theorem projective_and_subsingleton_cohomology_sectionDivisorLineBundle_of_genus_eq_one (n : ℕ)
    (hn : 0 < n) [Module.Finite R (Cohomology (sectionDivisorLineBundle hs n).obj 0)]
    [Module.Finite R (Cohomology (sectionDivisorLineBundle hs n).obj 1)]
    (hg : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → finrank p.asIdeal.ResidueField
      (Cohomology (InvertibleSheaf.trivial (pullback (X ↘ Spec (.of R))
        (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) = 1) :
    Module.Projective R (Cohomology (sectionDivisorLineBundle hs n).obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology (sectionDivisorLineBundle hs n).obj 0) =
        (fun _ ↦ n) ∧
      Subsingleton (Cohomology (sectionDivisorLineBundle hs n).obj 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective
          (cohomologyBaseChange H.toCommSq (sectionDivisorLineBundle hs n).obj 0) := by
  exact (sectionDivisorLineBundle hs n).projective_and_subsingleton_cohomology_of_genus_eq_one
    hU hV hUV hn hg fun p _ ↦ eulerDegree_residueFiber_sectionDivisorLineBundle hs n p

variable [IsNoetherianRing R]
  (hg : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
    fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1 p = 1)

include hg

/-- For a genus-one family over a Noetherian affine base,
the global sections of `𝒪(n s)` for `n > 0` are finite projective of rank `n`, first cohomology
vanishes, and global sections commute with every affine base change. -/
theorem finite_and_projective_and_subsingleton_cohomology_sectionDivisorLineBundle_of_genus_eq_one
    (n : ℕ) (hn : 0 < n) :
    let L := sectionDivisorLineBundle hs n
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology L.obj 0) = (fun _ ↦ n) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
        Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  exact InvertibleSheaf.finite_and_projective_and_subsingleton_cohomology_of_genus_eq_one
    (sectionDivisorLineBundle hs n) hg hn fun p _ ↦
      eulerDegree_residueFiber_sectionDivisorLineBundle hs n p

/-- For a genus-one family over a Noetherian affine base, global sections of
`𝒪(n s)` for `n > 0` lift from any quotient of the base ring. -/
theorem surjective_pullbackSections_sectionDivisorLineBundle_of_genus_eq_one (n : ℕ) (hn : 0 < n)
    {A : Type u} [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A))
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Surjective (g.pullbackSections (sectionDivisorLineBundle hs n).obj ⊤) := by
  refine (sectionDivisorLineBundle hs n).surjective_pullbackSections_of_genus_eq_one hg ?_ hA H
  intro p _
  rw [eulerDegree_residueFiber_sectionDivisorLineBundle hs n p]
  exact_mod_cast hn

/-- For a genus-one family over a Noetherian affine base, the line bundle
`𝒪(n s)` for `n ≥ 2` is generated by its global sections. -/
theorem isGloballyGenerated_sectionDivisorLineBundle_of_genus_eq_one (n : ℕ) (hn : 2 ≤ n) :
    InvertibleSheaf.IsGloballyGenerated (sectionDivisorLineBundle hs n) := by
  refine (sectionDivisorLineBundle hs n).isGloballyGenerated_of_genus_eq_one hg fun p _ ↦ ?_
  rw [eulerDegree_residueFiber_sectionDivisorLineBundle hs n p]
  exact_mod_cast hn

end TauCeti.AlgebraicGeometry
