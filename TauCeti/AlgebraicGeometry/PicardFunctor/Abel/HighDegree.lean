/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LocalLift
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family

/-!
# Affine-local Abel lifts for high-degree line bundles

Let `X` be a smooth proper geometrically integral curve of genus `g` over a field. Over
a Noetherian affine test scheme, every line bundle of constant fibre degree `d > 2g - 2`
is the class of a relative effective Cartier divisor of degree `d` locally on the base.
First choose a global section nonzero on the chosen fibre using zeroth cohomology base change,
then restrict to an affine neighborhood on which its zero scheme is a relative divisor.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8 and §9.3.
* J. S. Milne, *Jacobian Varieties*, §§4–5.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open MonoidalCategory TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

/-- A line bundle of constant degree `d > 2g - 2` on a fixed smooth proper geometrically
connected curve over a Noetherian affine test scheme has an Abel lift near every point of
the test scheme. Here `g` is the genus of the curve over the ground field. -/
theorem exists_isAffineOpen_abelMap_app_eq_of_two_mul_genus_sub_two_lt
    (L : InvertibleSheaf (pullback (Spec.algebraMap k R) f)) (d : ℕ)
    (hg : letI : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
        Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial X).obj 1
      2 * (X.genus k : ℤ) - 2 < d)
    (hd : ∀ y : Spec (.of R),
      let π := pullback.fst (Spec.algebraMap k R) f
      letI := π.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (π.fiberι y)).obj L).eulerDegree
        ((Spec (.of R)).residueField y) = d) (p : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, IsAffineOpen U ∧ p ∈ U ∧
      let T : Over (Spec (.of k)) := Over.mk (Spec.algebraMap k R)
      let T' : Over (Spec (.of k)) := Over.mk (U.ι ≫ Spec.algebraMap k R)
      let j : T' ⟶ T := Over.homMk U.ι
      ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T'),
        (abelMap f).app (op T') (ULift.up D.val) =
          (relativePicardPresheaf f).map j.op (QuotientGroup.mk (LineBundleClass.mk L)) := by
  let Y := pullback (Spec.algebraMap k R) f
  let π : Y ⟶ Spec (.of R) := pullback.fst (Spec.algebraMap k R) f
  let _ : Y.Over (Spec (.of R)) := ⟨π⟩
  let _ := Scheme.Modules.finiteDimensional_cohomology_of_smooth (k := k)
    (InvertibleSheaf.trivial X).obj 1
  have H : IsPullback (pullback.snd (Spec.algebraMap k R) f) π f (Spec.algebraMap k R) :=
    (IsPullback.of_hasPullback _ _).flip
  have : IsProper π := inferInstanceAs (IsProper (pullback.fst (Spec.algebraMap k R) f))
  have hd' (q : PrimeSpectrum R) : (L.residueFiber q).eulerDegree q.asIdeal.ResidueField = d :=
    (L.eulerDegree_fiber_eq_eulerDegree_residueFiber q).symm.trans (hd q)
  have hg' : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 < d :=
    (Scheme.genus_def k X) ▸ hg
  have hp (q : PrimeSpectrum R) :
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
        (L.residueFiber q).eulerDegree q.asIdeal.ResidueField := (hd' q).symm ▸ hg'
  -- The carrier of `Spec R` is definitionally `PrimeSpectrum R`; the residue-fibre API
  -- uses the prime to specify the ideal whose residue field is the coefficient field.
  let q : PrimeSpectrum R := p
  obtain ⟨_, hrank⟩ :=
    L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber H q (hp q)
  rw [hd' q] at hrank
  have hpos : 0 < fiberCohomologyFinrank L.obj π 0 p := by
    have h := fiberCohomologyFinrank_eq_finrank_cohomology_pullback L.obj q 0
    have hn : 0 < finrank q.asIdeal.ResidueField (Cohomology (L.residueFiber q).obj 0) := by omega
    rw [InvertibleSheaf.residueFiber_obj] at hn
    exact (congrArg (0 < ·) h).mpr hn
  obtain ⟨s, hs⟩ := L.exists_section_fiberι_ne_zero H q hpos (fun q _ ↦ hp q)
  exact exists_isAffineOpen_abelMap_app_eq_of_pullbackSections_fiberι_ne_zero f
    (T := Over.mk (Spec.algebraMap k R)) L d s p hs hd

end

end TauCeti.AlgebraicGeometry
