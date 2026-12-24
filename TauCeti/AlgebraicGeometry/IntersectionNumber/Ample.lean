/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Finite
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ContractedCurve
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.Topology.KrullDimension.Basic

/-!
# Ampleness of globally generated line bundles that are positive on curves

Let `X` be a proper scheme over a field `k`. This file proves that a globally generated line
bundle `L` on `X` is ample exactly when its degree `(L · C) = deg_k (L|_C)` is positive on every
integral closed curve `C ⊆ X`, singular curves included
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.isAmple_mk_iff`).

One direction holds for every ample class: an ample class restricts to an ample class on `C`,
which has positive degree
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.intersectionNumber_pos`).
For the other, finitely many global sections of `L` generate it and define a morphism
`p : X ⟶ ℙⁿ_k` with `p^* 𝒪(1) ≅ L`. A proper morphism that is not finite contracts an integral
curve into a fibre over a closed point
(`AlgebraicGeometry.Scheme.Hom.exists_curve_in_fiber_of_not_isFinite`), and every line bundle
pulled back along it has degree zero on that curve. Positivity on curves thus makes `p` finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_intersectionNumber_pullback_pos`), and the pullback of
the ample sheaf `𝒪(1)` along the finite, hence affine, morphism `p` is ample.

The criterion only needs some positive power of a class to be globally generated
(`TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_intersectionNumber_pos_of_pow_eq_mk`). This
is the final step of the proof of the Nakai–Moishezon criterion on a projective surface: once a
positive power of a class `D` with `D² > 0` and `D · C > 0` for all curves `C` is known to be
globally generated, `D` is ample.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isFinite_of_intersectionNumber_pullback_pos`: a proper morphism
  along which some class pulls back to a class positive on curves is finite;
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.intersectionNumber_pos`: an ample class has
  positive degree on every integral proper curve mapping affinely to `X`;
* `LineBundleClass.IsAmple.intersectionNumber_pos_of_not_subsingleton_image`:
  an ample class has positive degree along every nonconstant morphism from a proper curve;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.isAmple_mk_iff`: a globally
  generated line bundle on a proper `k`-scheme is ample exactly when it is positive on curves;
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_intersectionNumber_pos_of_pow_eq_mk`: the
  same for a class with a globally generated positive power.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Exercise 5.7, and Chapter V, proof of
  Theorem 1.10.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Corollary 1.2.15.
* O. Debarre, *Introduction to Mori Theory*, proof of Theorem 4.1.
* The finiteness criterion and the ampleness criterion are adapted from
  [QPainleve's ampleness of globally generated line bundles positive on curves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Ample.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- **Finiteness from positivity on curves.** Let `f : X ⟶ Y` be a proper morphism from a proper
`k`-scheme to a quasi-compact scheme. If the pullback along `f` of some line-bundle class `a` has
positive degree on every integral closed curve of `X`, then `f` is finite: a curve contracted by
`f` would have degree zero. -/
theorem isFinite_of_intersectionNumber_pullback_pos [CompactSpace Y] (f : X ⟶ Y) [IsProper f]
    (a : LineBundleClass Y)
    (ha : ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
      (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
        topologicalKrullDim C = 1 →
          0 < LineBundleClass.intersectionNumber k i (LineBundleClass.pullback f a)) :
    IsFinite f := by
  by_contra hfin
  obtain ⟨y, hy, C, i, hi, hC, hdim⟩ := f.exists_curve_in_fiber_of_not_isFinite hfin
  have : IsClosedImmersion (f.fiberι y) := f.isClosedImmersion_fiberι hy
  -- The curve `C` lies in the fibre over `y`, and is a proper `k`-scheme through `X`.
  let j := i ≫ f.fiberι y
  let : C.Over (Spec (.of k)) := ⟨j ≫ X ↘ Spec (.of k)⟩
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (j ≫ X ↘ Spec (.of k)))
  have hp := ha C j rfl hdim
  rw [LineBundleClass.intersectionNumber_pullback] at hp
  -- Through `j ≫ f`, the curve maps to the point `Spec κ(y)`, so the degree vanishes.
  exact hp.ne' (LineBundleClass.intersectionNumber_eq_zero_of_eq_comp k _
    (i ≫ f.fiberToSpecResidueField y) (Y.fromSpecResidueField y)
    (by simp only [j, Category.assoc, f.fiber_fac y])
    (t := IsLocalRing.closedPoint (Y.residueField y))
    (fun z ↦ (Subsingleton.elim z _) ▸ specializes_rfl) _)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace LineBundleClass

/-- **Ample classes are positive on curves.** An ample class on `X` has positive degree on every
integral scheme `C` of dimension one, proper over `k`, mapping to `X` by an affine morphism, for
instance an integral closed curve of `X`. -/
theorem IsAmple.intersectionNumber_pos {a : LineBundleClass X} (ha : a.IsAmple)
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (i : C ⟶ X) [IsAffineHom i] (hC : topologicalKrullDim C = 1) :
    0 < intersectionNumber k i a := by
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  have : Nontrivial C := TauCeti.nontrivial_of_topologicalKrullDim_pos (by rw [hC]; decide)
  rw [intersectionNumber_def]
  exact (ha.pullback i).eulerDegree_pos k

/-- **Ample classes are positive along nonconstant curves.** Let `i : C ⟶ Y` be a morphism over `k`
from a proper curve to a `k`-scheme locally of finite type, whose scheme-theoretic image has more
than one point. Then every ample class on `Y` has positive degree along `i`; `Y` is separated
because it carries an ample class. The morphism `i` need not be affine: it is the image curve,
mapped by a closed immersion, that is tested. -/
theorem IsAmple.intersectionNumber_pos_of_not_subsingleton_image {C Y : Scheme.{u}}
    [C.Over (Spec (.of k))] [C.IsCurveOver k] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    {a : LineBundleClass Y} (ha : a.IsAmple) (i : C ⟶ Y) [i.IsOver (Spec (.of k))]
    (hi : ¬ Subsingleton i.image) : 0 < intersectionNumber k i a := by
  have := ha.isSeparated
  have : i.image.IsCurveOver k := i.isCurveOver_image_of_not_subsingleton hi
  rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hi]
  -- The image curve has the same dimension as `C`, so `C` maps onto it with positive degree.
  have hdeg := (Scheme.RationalMap.topologicalDegree_pos_iff k i.toImage.toRationalMap).2
    ((Scheme.IsCurveOver.topologicalKrullDim_eq_one k).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).symm)
  rw [Scheme.Hom.topologicalDegree_toRationalMap] at hdeg
  exact mul_pos (by exact_mod_cast hdeg)
    (ha.intersectionNumber_pos i.imageι (Scheme.IsCurveOver.topologicalKrullDim_eq_one k))

end LineBundleClass

namespace InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- **A globally generated line bundle positive on curves is ample.** Let `L` be a globally
generated line bundle on a proper `k`-scheme `X` whose degree is positive on every integral closed
curve of `X`. Then `L` is ample: its sections define a morphism to projective space pulling `𝒪(1)`
back to `L`, which is finite since it contracts no curve. -/
theorem IsGloballyGenerated.isAmple_mk {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated)
    (hpos : ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      [IsProper (C ↘ Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
        C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) → topologicalKrullDim C = 1 →
          0 < LineBundleClass.intersectionNumber k i (LineBundleClass.mk L)) :
    (LineBundleClass.mk L).IsAmple := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  -- Finitely many global sections generate `L`.
  choose t ht using isGloballyGenerated_iff.mp hL
  obtain ⟨T, hcover⟩ := L.obj.exists_finset_iSup_nonvanishingLocus_eq_top t ht
  let s (x : T) : Γ(L.obj, ⊤) := t x
  -- They define a morphism `p` to projective space over `k`, which is proper.
  let A := MvPolynomial.homogeneousSubmodule T k
  let c : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom
  let p := L.projectiveMap s c hcover
  have : IsProper p := L.isProper_projectiveMap_appTop s hcover (X ↘ Spec (.of k))
  have : CompactSpace (Proj A) := QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff A)
  -- The ample sheaf `𝒪(1)` pulls back to `L`.
  let M : InvertibleSheaf (Proj A) :=
    ⟨Proj.twistingSheaf A ((1 : ℕ) : ℤ), Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top k T) 1⟩
  have hM : (LineBundleClass.mk M).IsAmple := Proj.isAmple_twistingSheaf MvPolynomial.X
    MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top k T) one_pos
  have hpM : LineBundleClass.pullback p (LineBundleClass.mk M) = LineBundleClass.mk L := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj p M) ≪≫
      L.projectiveMapPullbackTwistingSheafIso s c hcover⟩
  -- Positivity on curves makes `p` finite, so the pullback of `𝒪(1)` is ample.
  have : IsFinite p := p.isFinite_of_intersectionNumber_pullback_pos (LineBundleClass.mk M)
    fun C _ _ _ i _ hi hC ↦ hpM ▸ hpos C i hi hC
  exact hpM ▸ hM.pullback p

/-- **Ampleness of a globally generated line bundle is positivity on curves.** A globally
generated line bundle on a proper `k`-scheme `X` is ample exactly when its degree is positive on
every integral closed curve of `X`. -/
theorem IsGloballyGenerated.isAmple_mk_iff {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated) :
    (LineBundleClass.mk L).IsAmple ↔
      ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
        (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
          topologicalKrullDim C = 1 →
            0 < LineBundleClass.intersectionNumber k i (LineBundleClass.mk L) :=
  ⟨fun h _ _ _ _ i _ _ hC ↦ h.intersectionNumber_pos i hC, hL.isAmple_mk⟩

end InvertibleSheaf

namespace LineBundleClass

variable [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- **Ampleness from a globally generated power.** Let `a` be a line-bundle class on a proper
`k`-scheme `X` such that some positive power `aⁿ` is the class of a globally generated line bundle.
Then `a` is ample exactly when its degree is positive on every integral closed curve of `X`. This
is the final step of the Nakai–Moishezon criterion. -/
theorem isAmple_iff_intersectionNumber_pos_of_pow_eq_mk {a : LineBundleClass X} {n : ℕ}
    (hn : 0 < n) {L : InvertibleSheaf X} (haL : a ^ n = mk L) (hL : L.IsGloballyGenerated) :
    a.IsAmple ↔
      ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
        (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
          topologicalKrullDim C = 1 → 0 < intersectionNumber k i a := by
  rw [← isAmple_pow_iff hn, haL, hL.isAmple_mk_iff (k := k), ← haL]
  -- On each curve, the degree of `aⁿ` is `n` times the degree of `a`.
  refine ⟨fun h C _ _ _ i _ hi hC ↦ ?_, fun h C _ _ _ i _ hi hC ↦ ?_⟩
  all_goals
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr hC.le
    have h' := h C i hi hC
  · rw [intersectionNumber_pow_of_isIntegral] at h'
    exact pos_of_mul_pos_right h' (Int.natCast_nonneg n)
  · rw [intersectionNumber_pow_of_isIntegral]
    exact mul_pos (Int.natCast_pos.mpr hn) h'

end LineBundleClass

end TauCeti.AlgebraicGeometry
