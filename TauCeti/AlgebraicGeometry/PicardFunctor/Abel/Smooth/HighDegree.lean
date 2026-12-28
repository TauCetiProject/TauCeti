/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.Nonspecial
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Geometry

/-!
# The Abel map is smooth in large degree

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves of genus `g`. A line
bundle of degree `d > 2g - 2` on a geometric fibre has vanishing first cohomology by Riemann–Roch
and Serre duality, so every effective divisor of degree `d ≥ 2g - 1` is nonspecial. The Abel map
`Divᵈ ⟶ Picᵈ` is then smooth everywhere if `S` is locally Noetherian, `f` preserves global functions
after every base change, and the object representing `Divᵈ` is locally of finite type over `S`.

Over a field these three conditions hold automatically. The scheme of effective divisors of degree
`d` on a curve is its `d`-th symmetric power, so this is the smoothness of the Abel map of the
symmetric power. The statements are for
arbitrary objects representing `Divᵈ` and `Picᵈ`.

## Main results

* `TauCeti.AlgebraicGeometry.isAbelNonspecial_of_two_mul_genus_sub_two_lt`: divisors of degree
  larger than `2g - 2` are nonspecial.
* `TauCeti.AlgebraicGeometry.smooth_abelMorphismOfDegree_left`: smoothness over a locally Noetherian
  base, under the conditions above.
* `TauCeti.AlgebraicGeometry.smooth_abelMorphismOfDegree_left_of_field`: smoothness for a curve
  over a field.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {d : ℕ} {D P W : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
  (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (j : W ⟶ D)

/-- If `d > 2g - 2` for the genus `g` of every geometric fibre, then every line bundle in the class
of a divisor of degree `d` has vanishing first cohomology on all residue fibres. -/
theorem isAbelNonspecial_of_two_mul_genus_sub_two_lt
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      2 * (finrank K (Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) : ℤ) - 2 < d) :
    IsAbelNonspecial f rD j := by
  rw [isAbelNonspecial_iff]
  intro T a L h t
  let K := AlgebraicClosure (T.left.residueField t)
  let ξ : Spec (.of K) ⟶ T.left := T.left.fromSpecAlgebraicClosure t
  let i : Over.mk (ξ ≫ T.hom) ⟶ T := Over.homMk ξ
  let g : pullback (ξ ≫ T.hom) f ⟶ pullback T.hom f := ((Over.pullback f).map i).left
  have H : IsPullback g (pullback.fst (ξ ≫ T.hom) f) (pullback.fst T.hom f) ξ :=
    Over.isPullback_pullback_map_left f i
  let _ : (pullback (ξ ≫ T.hom) f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have : IsProper (pullback (ξ ≫ T.hom) f ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst (ξ ≫ T.hom) f))
  have : SmoothOfRelativeDimension 1 (pullback (ξ ≫ T.hom) f ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst (ξ ≫ T.hom) f))
  have : GeometricallyConnected (pullback (ξ ≫ T.hom) f ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst (ξ ≫ T.hom) f))
  let M := (InvertibleSheaf.pullback g).obj L
  have hdeg : M.eulerDegree K = d := by
    have hE := relativePicardFiberDegree_abelMap_app_of_mem f (T := op T) ξ
      (rD.homEquiv (a ≫ j)).property
    rw [h] at hE
    rw [← hE, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
    exact (relativePicardFiberDegree_mk f (T := op T) ξ (LineBundleClass.mk L)).symm
  have hM : Subsingleton (Cohomology M.obj 1) :=
    M.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree (k := K)
      (by rw [hdeg]; exact hd K (ξ ≫ T.hom))
  obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hy : ξ y = t := T.left.fromSpecAlgebraicClosure_apply t y
  have hfib := (Scheme.Modules.subsingleton_cohomology_fiber_iff_of_field M.obj y 1).mpr hM
  rw [InvertibleSheaf.pullback_obj_obj] at hfib
  exact hy ▸ (H.subsingleton_cohomology_fiber_baseChange_iff L.obj 1 y).mp hfib

section Represented

variable [IsLocallyNoetherian S] [LocallyOfFiniteType D.hom]

/-- **The Abel map is smooth in large degree.** Let `f : X ⟶ S` be a smooth proper family of
geometrically connected curves over a locally Noetherian base, preserving global functions after
every base change, and let `D` be locally of finite type over `S` and represent `Divᵈ`. If
`d > 2g - 2`, equivalently `d ≥ 2g - 1`, for the genus `g` of every geometric fibre, then the Abel
map `Divᵈ ⟶ Picᵈ` is smooth. No section of `f` is assumed. -/
theorem smooth_abelMorphismOfDegree_left
    (hΓ : ∀ T : Over S, Function.Bijective (pullback.fst T.hom f).appTop)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      2 * (finrank K (Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) : ℤ) - 2 < d) :
    Smooth (abelMorphismOfDegree f rD rP).left := by
  have h := (isAbelNonspecial_of_two_mul_genus_sub_two_lt f rD (𝟙 D)
    hd).smooth_comp_abelMorphismOfDegree_left rP hΓ
  rwa [Category.id_comp] at h

end Represented

section Field

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] {D P : Over (Spec (.of k))}

/-- **The Abel map of a curve is smooth in large degree.** For a smooth proper geometrically
connected curve `C` of genus `g` over a field `k` and `d > 2g - 2`, equivalently `d ≥ 2g - 1`, the
Abel map `Divᵈ ⟶ Picᵈ` from the scheme of effective divisors of degree `d` is smooth. No rational
point of `C` is assumed. -/
theorem smooth_abelMorphismOfDegree_left_of_field
    (rD : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy
      D)
    (rP : (relativePicardDegreeFppfSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy P)
    (hd : 2 * (C.genus k : ℤ) - 2 < d) :
    Smooth (abelMorphismOfDegree (C ↘ Spec (.of k)) rD rP).left := by
  have := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have := isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
    (f := C ↘ Spec (.of k)) d (fun _ _ ↦ inferInstance) rD
  exact smooth_abelMorphismOfDegree_left _ rD rP
    (fun T ↦
      Scheme.Hom.appTop_pullback_fst_bijective_of_geometricallyReduced_of_geometricallyConnected
        (C ↘ Spec (.of k)) T.hom)
    fun K _ _ g ↦ by rwa [finrank_cohomology_trivial_pullback k K g 1, ← Scheme.genus_def]

end Field

end TauCeti.AlgebraicGeometry
