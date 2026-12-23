/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicZero
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.SectionLift
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LocalLift

/-!
# Lifting divisors in a fixed nonspecial line bundle

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves, `B` a Noetherian ring
over `S`, and `B ⟶ B₀` a surjection which is bijective on points of the spectra, such as a
square-zero extension. Let `L` be a line bundle on `X_B` whose first cohomology vanishes on every
residue fibre. Then every relative effective Cartier divisor `D₀` on `X_{B₀}` with
`𝒪(D₀) ≅ L|_{X_{B₀}}` lifts to a relative effective Cartier divisor `D` on `X_B` with `𝒪(D) ≅ L`:
the section of `L|_{X_{B₀}}` cutting out `D₀` lifts to `L`, because `H⁰` commutes with base change.
This is the infinitesimal lifting property of the Abel map on its nonspecial locus.

## Main results

* `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_fromSpecResidueField_mk`: the fibre degree
  of a relative Picard class at a residue-field point, read on the scheme-theoretic fibre.
* `TauCeti.AlgebraicGeometry.eulerDegree_fiber_eq_of_mk_eq_abelMap_app`: a line bundle in the Abel
  class of a divisor of degree `d` has degree `d` on every residue fibre.
* `TauCeti.AlgebraicGeometry.exists_map_eq_and_abelMap_app_eq_of_zeroIdealSheaf_eq`: a divisor cut
  out by a section which extends to `X_T` extends to `X_T`.
* `TauCeti.AlgebraicGeometry.exists_map_eq_and_abelMap_app_eq_of_surjective`: the lifting theorem.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Definition 9.4.6 (the Abel map).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The fibre degree of the class of a line bundle `L` on `X_T` at the residue-field point of
`t : T` is the Euler-characteristic degree of `L` on the scheme-theoretic fibre over `t`. -/
theorem relativePicardFiberDegree_fromSpecResidueField_mk {T : Over S}
    (L : InvertibleSheaf (pullback T.hom f)) (t : T.left) :
    letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
    relativePicardFiberDegree f (T := op T) (T.left.fromSpecResidueField t)
        (QuotientGroup.mk (LineBundleClass.mk L)) =
      ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
        (T.left.residueField t) := by
  let π := pullback.fst T.hom f
  let ξ := T.left.fromSpecResidueField t
  let _ := π.fiberOverSpecResidueField t
  let _ : (pullback (ξ ≫ T.hom) f).Over (Spec (.of (T.left.residueField t))) := ⟨pullback.fst _ _⟩
  let g : pullback (ξ ≫ T.hom) f ⟶ pullback T.hom f :=
    pullback.map _ _ _ _ ξ (𝟙 X) (𝟙 S) (by simp) (by simp)
  -- `(Over.pullback f).map (Over.homMk ξ)` is this `pullback.map` by definition.
  have hpb : IsPullback g (pullback.fst (ξ ≫ T.hom) f) π ξ :=
    Over.isPullback_pullback_map_left f (Over.homMk ξ : Over.mk (ξ ≫ T.hom) ⟶ T)
  let e : π.fiber t ≅ pullback (ξ ≫ T.hom) f :=
    (IsPullback.of_hasPullback π ξ).isoIsPullback _ _ hpb
  have he : e.hom ≫ g = π.fiberι t := IsPullback.isoIsPullback_hom_fst _ _ _ hpb
  have he' : e.hom ≫ pullback.fst (ξ ≫ T.hom) f = π.fiberToSpecResidueField t :=
    IsPullback.isoIsPullback_hom_snd _ _ _ hpb
  refine (relativePicardFiberDegree_mk f (T := op T) ξ _).trans
    ((LineBundleClass.eulerDegree_pullback_of_isIso
      (k := T.left.residueField t) e.hom he' _).symm.trans ?_)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, ← he]
  exact congrArg _ (LineBundleClass.pullback_comp e.hom g _)

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] {d : ℕ}

/-- If the relative Picard class of a line bundle `L` on `X_T` is the Abel class of a relative
effective Cartier divisor of degree `d`, then `L` has degree `d` on every residue fibre. -/
theorem eulerDegree_fiber_eq_of_mk_eq_abelMap_app {T : Over S}
    {L : InvertibleSheaf (pullback T.hom f)}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T))
    (h : (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) =
      (abelMap f).app (op T) (ULift.up D.val)) (t : T.left) :
    letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
      (T.left.residueField t) = d := by
  rw [← relativePicardFiberDegree_fromSpecResidueField_mk, h]
  exact relativePicardFiberDegree_abelMap_app_of_mem f (T := op T) _ D.property

/-- Let `i : T' ⟶ T` be surjective on points, `L` a line bundle on `X_T` and `D₀` a relative
effective Cartier divisor of degree `d` on `X_{T'}` cut out by the restriction of a section of `L`.
Then that section cuts out a divisor of degree `d` on `X_T` in the class of `L` restricting to
`D₀`. -/
theorem exists_map_eq_and_abelMap_app_eq_of_zeroIdealSheaf_eq {T T' : Over S} (i : T' ⟶ T)
    (hi : Function.Surjective i.left) (L : InvertibleSheaf (pullback T.hom f)) (s : Γ(L.obj, ⊤))
    (D₀ : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T'))
    (hs : ((InvertibleSheaf.pullback ((Over.pullback f).map i).left).obj L).zeroIdealSheaf
      (((Over.pullback f).map i).left.pullbackSections L.obj ⊤ s) = D₀.val.val)
    (hD₀ : (abelMap f).app (op T') (ULift.up D₀.val) =
      (relativePicardPresheaf f).map i.op (QuotientGroup.mk (LineBundleClass.mk L))) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T),
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map i.op D = D₀ ∧
      (abelMap f).app (op T) (ULift.up D.val) =
        (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) := by
  let g := ((Over.pullback f).map i).left
  let π := pullback.fst T.hom f
  have H : IsPullback g (pullback.fst T'.hom f) π i.left := Over.isPullback_pullback_map_left f i
  have := SmoothOfRelativeDimension.smooth 1 f
  let L₀ := (InvertibleSheaf.pullback g).obj L
  have hrel := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D₀.val.property
  have hmk : (QuotientGroup.mk (LineBundleClass.mk L₀) :
      (relativePicardPresheaf f).obj (op T')) = (abelMap f).app (op T') (ULift.up D₀.val) := by
    rw [hD₀, relativePicardPresheaf_map_mk, LineBundleClass.pullback_mk]
    rfl
  -- Residue fibres of the two families correspond, so the hypotheses on `s` follow from `D₀`.
  have hne (p : T.left) : (π.fiberι p).pullbackSections L.obj ⊤ s ≠ 0 := by
    obtain ⟨q, rfl⟩ := hi p
    exact (L.pullbackSections_fiberι_ne_zero_iff_of_isPullback π H s q).mp
      (L₀.pullbackSections_fiberι_ne_zero_of_isRelativeEffectiveCartier _ (hs ▸ hrel) q)
  have hd (p : T.left) : letI := π.fiberOverSpecResidueField p
      ((InvertibleSheaf.pullback (π.fiberι p)).obj L).eulerDegree (T.left.residueField p) = d := by
    obtain ⟨q, rfl⟩ := hi p
    exact (H.eulerDegree_fiber_pullback L q).symm.trans
      (eulerDegree_fiber_eq_of_mk_eq_abelMap_app f D₀ hmk q)
  refine ⟨relativeEffectiveCartierDegreeOfSection f (T := op T) L s d hne hd, ?_,
    abelMap_app_relativeEffectiveCartierDegreeOfSection f L d s hne hd⟩
  refine (relativeEffectiveCartierDegreeOfSection_map f L s d hne hd i.op).trans ?_
  exact Subtype.ext (Subtype.ext ((relativeEffectiveCartierDegreeOfSection_val ..).trans hs))

/-- **Lifting divisors in a fixed nonspecial line bundle.** Let `B` be a Noetherian ring over `S`
and `φ : B ⟶ B₀` a surjection which is surjective on spectra. Let `L` be a line bundle on `X_B`
whose first cohomology vanishes on every residue fibre. Then every relative effective Cartier
divisor of degree `d` on `X_{B₀}` in the class of the restriction of `L` lifts to one on `X_B` in
the class of `L`. -/
theorem exists_map_eq_and_abelMap_app_eq_of_surjective {B B₀ : CommRingCat.{u}} [IsNoetherianRing B]
    (φ : B ⟶ B₀) (hφ : Function.Surjective φ.hom) (hφ' : Function.Surjective (Spec.map φ))
    (h : Spec B ⟶ S) (L : InvertibleSheaf (pullback h f))
    (hL : ∀ p : Spec B, Subsingleton (Cohomology
      ((Scheme.Modules.pullback ((pullback.fst h f).fiberι p)).obj L.obj) 1))
    (D₀ : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj
      (op (Over.mk (Spec.map φ ≫ h))))
    (hD₀ : (LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
        D₀.val.property).isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      LineBundleClass.pullback ((Over.pullback f).map
        (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h)).left
          (LineBundleClass.mk L)) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk h)),
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
        (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h).op D = D₀ ∧
      (abelMap f).app (op (Over.mk h)) (ULift.up D.val) =
        (QuotientGroup.mk (LineBundleClass.mk L) :
          (relativePicardPresheaf f).obj (op (Over.mk h))) := by
  let i : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h := Over.homMk (Spec.map φ)
  let g : pullback (Spec.map φ ≫ h) f ⟶ pullback h f := ((Over.pullback f).map i).left
  let π := pullback.fst h f
  let π₀ := pullback.fst (Spec.map φ ≫ h) f
  have H : IsPullback g π₀ π (Spec.map φ) := Over.isPullback_pullback_map_left f i
  have := SmoothOfRelativeDimension.smooth 1 f
  have hrel := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D₀.val.property
  -- `D₀` is cut out by a section of the restriction of `L`, which lifts to a section of `L`.
  obtain ⟨s₀, hs₀⟩ := ((InvertibleSheaf.pullback g).obj L).exists_zeroIdealSheaf_eq
    hrel.isEffectiveCartier (by rw [← LineBundleClass.pullback_mk, ← hD₀, inv_inv])
  let _ : Algebra B B₀ := φ.hom.toAlgebra
  let _ : (pullback h f).Over (Spec (.of B)) := ⟨π⟩
  let _ : (pullback (Spec.map φ ≫ h) f).Over (Spec (.of B₀)) := ⟨π₀⟩
  have : IsProper (pullback h f ↘ Spec (.of B)) := inferInstanceAs (IsProper (pullback.fst h f))
  have : Flat (pullback h f ↘ Spec (.of B)) := inferInstanceAs (Flat (pullback.fst h f))
  obtain ⟨s, hs⟩ :=
    L.exists_pullbackSections_eq_of_forall_subsingleton_cohomology_one_fiber hL H hφ s₀
  refine exists_map_eq_and_abelMap_app_eq_of_zeroIdealSheaf_eq f i hφ' L s D₀ ?_ ?_
  · exact (congrArg _ hs).trans hs₀
  · rw [abelMap_app_apply, hD₀]
    exact (relativePicardPresheaf_map_mk f i.op _).symm

end TauCeti.AlgebraicGeometry
