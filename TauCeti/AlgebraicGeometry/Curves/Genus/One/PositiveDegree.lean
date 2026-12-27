/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Relative
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.Cohomology.Proper.FiberVanishing
import TauCeti.AlgebraicGeometry.Curves.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Line bundles of positive degree on genus-one curves and families

On a smooth proper geometrically connected curve of genus one, `2g - 2 = 0`. So Riemann–Roch says
that a line bundle `M` of positive degree has vanishing first cohomology
(`InvertibleSheaf.subsingleton_cohomology_one_of_genus_eq_one`) and
exactly `deg M` independent global sections
(`InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_of_genus_eq_one`).

Over a ring `R`, let a proper smooth family of curves with geometrically connected fibres be covered
by two affine opens, and let `L` be a line bundle on it whose global sections and first cohomology
are finite modules. If the closed fibres have genus one and `L` has the same degree `d > 0` on all
of them, then the global sections of `L` are projective of rank `d`, its first cohomology is zero,
and its global sections commute with every affine base change
(`InvertibleSheaf.projective_and_subsingleton_cohomology_of_genus_eq_one`). No section of the
family is needed.

Over a Noetherian ring the cover and finiteness assumptions can be dropped, with the same
conclusions for every affine base change. Positive degree on the closed fibres suffices
for lifting sections from any quotient of the base ring, and degree at least two suffices
for global generation. Neither of these bounds requires the degree to be constant.

These are the cases of genus one of the results for line bundles of degree above `2g - 2` in
`TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic` and
`TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Relative`.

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
theorem finrank_cohomology_zero_eq_eulerDegree_of_genus_eq_one (M : InvertibleSheaf Y)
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
theorem projective_and_subsingleton_cohomology_of_genus_eq_one (L : InvertibleSheaf X)
    {d : ℕ} (hd : 0 < d)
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
  simpa using L.projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree
    hU hV hUV (γ := 1) (d := d) (by omega) hg hL

private theorem cohomology_and_generation_residueFiber_of_genus_eq_one
    (L : InvertibleSheaf X) (p : PrimeSpectrum R)
    (hg : fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p = 1)
    (hd : 0 < (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology (L.residueFiber p).obj 1) ∧
      (finrank p.asIdeal.ResidueField (Cohomology (L.residueFiber p).obj 0) : ℤ) =
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField ∧
      (2 ≤ (L.residueFiber p).eulerDegree p.asIdeal.ResidueField →
        (L.residueFiber p).IsGloballyGenerated) := by
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.algebraMap R K) := .of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have hgenus : finrank K (Cohomology (trivial Y).obj 1) = 1 := by
    rw [H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1 (IsLocalRing.closedPoint K),
      Spec.map_algebraMap_residueField_closedPoint p, hg]
  refine ⟨subsingleton_cohomology_one_of_genus_eq_one _ hgenus hd,
    finrank_cohomology_zero_eq_eulerDegree_of_genus_eq_one _ hgenus hd, fun h ↦ ?_⟩
  apply isGloballyGenerated_of_smooth_of_two_mul_genus_le_eulerDegree (k := K) (X := Y)
  rwa [hgenus, Nat.cast_one, mul_one]

section Noetherian

variable [IsNoetherianRing R] (L : InvertibleSheaf X)
  (hg : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
    fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p = 1)

include hg

private theorem cohomology_of_positiveDegree_of_genus_eq_one
    (hd : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      0 < (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      (∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
        (Module.rankAtStalk (Cohomology L.obj 0) p : ℤ) =
          (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.algebraMap R A)), Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  have hfiber (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :=
    L.cohomology_and_generation_residueFiber_of_genus_eq_one p (hg p hp) (hd p hp)
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  obtain ⟨hv, hf, hp, hbc⟩ :=
    finite_and_projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
      L.obj (fun x ↦ L.obj.flat_stalk_over_base R x) (fun I hI ↦ by
        simpa only [residueFiber_obj] using (hfiber ⟨I, hI.isPrime⟩ hI).1)
  refine ⟨hf, hp, ?_, hv, fun A _ _ Y _ _ H ↦ hbc A Y H⟩
  intro p hmax
  let K := p.asIdeal.ResidueField
  let e := LinearEquiv.ofBijective _ (hbc K (Limits.pullback (X ↘ Spec (.of R))
    (Spec.algebraMap R K)) (IsPullback.of_hasPullback _ _))
  rw [Module.rankAtStalk_eq, e.finrank_eq, ← residueFiber_obj L p]
  exact (hfiber p hmax).2.1

/-- On a smooth proper family with geometrically connected closed fibres of genus one
over a Noetherian affine base, a line bundle of constant positive degree `d` on the closed
fibres has finite projective global sections of rank `d` and vanishing first cohomology.
Global sections commute with every affine base change. -/
theorem finite_and_projective_and_subsingleton_cohomology_of_genus_eq_one
    {d : ℕ} (hd : 0 < d) (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d) :
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology L.obj 0) = (fun _ ↦ d) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.algebraMap R A)), Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  obtain ⟨hf, hp, hr, hv, hbc⟩ :=
    L.cohomology_of_positiveDegree_of_genus_eq_one hg fun p h ↦ by rw [hL p h]; omega
  refine ⟨hf, hp, ?_, hv, hbc⟩
  funext p
  obtain ⟨I, hI, hpI⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let q : PrimeSpectrum R := ⟨I, hI.isPrime⟩
  have hpq : p ≤ q := hpI
  rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat (Cohomology L.obj 0) hpq]
  exact_mod_cast (hr q hI).trans (hL q hI)

/-- Sections of a line bundle of positive degree on every closed genus-one fibre lift
from any quotient of the Noetherian base ring. -/
theorem surjective_pullbackSections_of_genus_eq_one
    (hd : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      0 < (L.residueFiber p).eulerDegree p.asIdeal.ResidueField)
    {A : Type u} [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A))
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Surjective (g.pullbackSections L.obj ⊤) := by
  apply surjective_pullbackSections_of_surjective_cohomologyBaseChange_zero H.toCommSq _ hA
  obtain ⟨_, _, _, _, hbc⟩ := L.cohomology_of_positiveDegree_of_genus_eq_one hg hd
  exact (hbc A Y g H).2

/-- Over a Noetherian affine base, a line bundle of degree at least two on every closed
genus-one fibre is generated by its global sections. -/
theorem isGloballyGenerated_of_genus_eq_one
    (hd : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 ≤ (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    L.IsGloballyGenerated := by
  have hpos (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :=
    lt_of_lt_of_le (by decide : (0 : ℤ) < 2) (hd p hp)
  obtain ⟨_, _, _, _, hbc⟩ := L.cohomology_of_positiveDegree_of_genus_eq_one hg hpos
  refine L.isGloballyGenerated_of_residueFibers (X ↘ Spec (.of R)).isClosedMap
    (fun p hp ↦ ?_) fun p _ ↦ (hbc _ _ _ (.of_hasPullback _ _)).2
  exact (L.cohomology_and_generation_residueFiber_of_genus_eq_one p (hg p hp)
    (hpos p hp)).2.2 (hd p hp)

end Noetherian

end TauCeti.AlgebraicGeometry.InvertibleSheaf
