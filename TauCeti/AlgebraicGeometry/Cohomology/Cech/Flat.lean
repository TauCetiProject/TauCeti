/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Flat

/-!
# Flat Čech complexes from flat stalks

Let `X` be a scheme over an affine base `Spec R`, `U` a finite family of opens of `X` with affine
nonempty finite intersections, and `M` a quasi-coherent module on `X` whose stalks at the points of
each `U i` are flat over `R`. Then the Čech complex of `M` for `U` consists of flat `R`-modules, and
so does the ordered Čech complex if the family is linearly ordered. The hypothesis is on stalks, not
on sections: the affine local criterion for flatness supplies flatness of the sections appearing in
the complexes. The family need not cover `X`.

Together with the Čech comparison and arbitrary base-change isomorphism, this supplies the
degreewise flat complexes used in cohomology and base change. The Čech complex is unbounded, while
the ordered one is zero in degrees at least the number of members of `U`
(`TauCeti.AlgebraicGeometry.isStrictlyLE_orderedCechComplex`). No finiteness of their cohomology is
asserted.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flat_cechComplexFunctor_obj_X_of_flat_stalk`: the terms of the
  Čech complex of `M` for `U` are flat over `R`.
* `TauCeti.AlgebraicGeometry.flat_orderedCechComplex_X_of_flat_stalk`: the terms of the ordered Čech
  complex of `M` for `U` are flat over `R`, for a linearly ordered family.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Proposition 12.2.
* D. Mumford, *Abelian Varieties*, Section 5.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- A quasi-coherent sheaf with stalks flat over the base on each open of a finite
family with affine nonempty finite intersections gives a degreewise flat Čech complex.
The family need not cover the scheme. -/
theorem flat_cechComplexFunctor_obj_X_of_flat_stalk {ι : Type u} [Finite ι]
    (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ (i : ι) (x : U i), Module.Flat R (M.presheaf.stalk x)) (n : ℕ) :
    Module.Flat R (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).X n) := by
  apply TauCeti.CategoryTheory.flat_cechComplexFunctor_obj_X
  intro s hs
  obtain ⟨i, hi⟩ := hs
  exact flat_sections_of_flat_stalk R M (hU s ⟨i, hi⟩) fun x ↦
    hM i ⟨x, (Finset.inf_le (f := U) hi) x.property⟩

end AlgebraicGeometry.Scheme.Modules

open ComplexShape TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {ι : Type u}
  (U : ι → X.Opens) (M : X.Modules)

/-- For a finite, linearly ordered family of opens with affine nonempty finite intersections, and a
quasi-coherent module whose stalks at the points of these opens are flat over `R`, the ordered Čech
complex consists of flat `R`-modules. The family need not cover `X`. -/
theorem flat_orderedCechComplex_X_of_flat_stalk [LinearOrder ι] [Finite ι] [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ (i : ι) (x : U i), Module.Flat R (M.presheaf.stalk x)) (n : ℤ) :
    Module.Flat R ((orderedCechComplex R U M).X n) := by
  rcases lt_or_ge n 0 with hn | hn
  · have :=
      ModuleCat.subsingleton_of_isZero ((orderedCechComplex R U M).isZero_of_isStrictlyGE 0 n hn)
    infer_instance
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  let P := (sectionsBasePresheafFunctor R).obj M
  have := flat_cechComplexFunctor_obj_X_of_flat_stalk R U M hU hM n
  -- The restriction to strictly increasing tuples is split surjective, so the ordered term is a
  -- retract of the flat term of the Čech complex.
  have hO : Module.Flat R (((strictMonoCechComplexFunctor U).obj P).X n) :=
    Module.Flat.of_retract (section_ (((toStrictMonoCechComplex U).app P).f n)).hom
      (((toStrictMonoCechComplex U).app P).f n).hom
      (by rw [← ModuleCat.hom_comp, IsSplitEpi.id, ModuleCat.hom_id])
  exact Module.Flat.of_linearEquiv
    (HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f n)).toLinearEquiv

end TauCeti.AlgebraicGeometry
