/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicZero
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LocalLift
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange

/-!
# Lifting divisors in a fixed nonspecial line bundle

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves, `B` a Noetherian ring
over `S`, and `B ⟶ B₀` a surjection which is bijective on points of the spectra, such as a
square-zero extension. Let `L` be a line bundle on `X_B` whose first cohomology vanishes on every
residue fibre. Then every relative effective Cartier divisor `D₀` of degree `d` on `X_{B₀}` with
`𝒪(D₀) ≅ L|_{X_{B₀}}` lifts to a relative effective Cartier divisor `D` on `X_B` with `𝒪(D) ≅ L`.
Both conditions are equalities of classes in `Pic(X_{B₀})` and `Pic(X_B)`, not only modulo line
bundles from the base. For the proof, the section of `L|_{X_{B₀}}` cutting out `D₀` lifts to `L`,
because `H⁰` commutes with base change.
This is the infinitesimal lifting property of the Abel map on its nonspecial locus.

## Main results

* `TauCeti.AlgebraicGeometry.eulerDegree_fiber_eq_of_mk_eq_abelMap_app`: a line bundle in the Abel
  class of a divisor of degree `d` has degree `d` on every residue fibre.
* `TauCeti.AlgebraicGeometry.exists_map_eq_and_divisorBundleClass_eq_of_zeroIdealSheaf_eq`: a
  divisor cut out by the restriction of a section of `L` on `X_T` extends to a divisor on `X_T` in
  the class of `L`.
* `TauCeti.AlgebraicGeometry.exists_map_eq_and_divisorBundleClass_eq_of_surjective`: the lifting
  theorem.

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
  have hdeg := relativePicardFiberDegree_mk_eq_eulerDegree_pullback f
    (T.left.fromSpecResidueField t) (LineBundleClass.mk L)
  rw [h, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk] at hdeg
  exact hdeg.symm.trans (relativePicardFiberDegree_abelMap_app_of_mem f (T := op T) _ D.property)

/-- Let `i : T' ⟶ T` be surjective on points, `L` a line bundle on `X_T` and `D₀` a relative
effective Cartier divisor of degree `d` on `X_{T'}` cut out by the restriction of a section of `L`.
Then there is a relative effective Cartier divisor `D` of degree `d` on `X_T` which restricts to
`D₀` and for which `𝒪(D)` has the class of `L` in `Pic(X_T)`. -/
theorem exists_map_eq_and_divisorBundleClass_eq_of_zeroIdealSheaf_eq {T T' : Over S} (i : T' ⟶ T)
    (hi : Function.Surjective i.left) (L : InvertibleSheaf (pullback T.hom f)) (s : Γ(L.obj, ⊤))
    (D₀ : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T'))
    (hs : ((InvertibleSheaf.pullback ((Over.pullback f).map i).left).obj L).zeroIdealSheaf
      (((Over.pullback f).map i).left.pullbackSections L.obj ⊤ s) = D₀.val.val) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T),
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map i.op D = D₀ ∧
      divisorBundleClass f D.val = LineBundleClass.mk L := by
  let g := ((Over.pullback f).map i).left
  let π := pullback.fst T.hom f
  have H : IsPullback g (pullback.fst T'.hom f) π i.left := Over.isPullback_pullback_map_left f i
  have := SmoothOfRelativeDimension.smooth 1 f
  let L₀ := (InvertibleSheaf.pullback g).obj L
  have hrel := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D₀.val.property
  have hmk : (QuotientGroup.mk (LineBundleClass.mk L₀) :
      (relativePicardPresheaf f).obj (op T')) = (abelMap f).app (op T') (ULift.up D₀.val) := by
    rw [abelMap_app_apply, divisorBundleClass_eq_mk_of_zeroIdealSheaf_eq f L₀ D₀.val hs]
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
    divisorBundleClass_relativeEffectiveCartierDegreeOfSection f L d s hne hd⟩
  refine (relativeEffectiveCartierDegreeOfSection_map f L s d hne hd i.op).trans ?_
  exact Subtype.ext (Subtype.ext ((relativeEffectiveCartierDegreeOfSection_val ..).trans hs))

/-- **Lifting divisors in a fixed nonspecial line bundle.** Let `B` be a Noetherian ring over `S`
and `φ : B ⟶ B₀` a surjection which is surjective on spectra. Let `L` be a line bundle on `X_B`
whose first cohomology vanishes on every residue fibre. Then every relative effective Cartier
divisor `D₀` of degree `d` on `X_{B₀}` for which `𝒪(D₀)` has the class of the restriction of `L` in
`Pic(X_{B₀})` lifts to a divisor `D` of degree `d` on `X_B` for which `𝒪(D)` has the class of `L` in
`Pic(X_B)`. -/
theorem exists_map_eq_and_divisorBundleClass_eq_of_surjective {B B₀ : CommRingCat.{u}}
    [IsNoetherianRing B] (φ : B ⟶ B₀) (hφ : Function.Surjective φ.hom)
    (hφ' : Function.Surjective (Spec.map φ)) (h : Spec B ⟶ S) (L : InvertibleSheaf (pullback h f))
    (hL : ∀ p : Spec B, Subsingleton (Cohomology
      ((Scheme.Modules.pullback ((pullback.fst h f).fiberι p)).obj L.obj) 1))
    (D₀ : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj
      (op (Over.mk (Spec.map φ ≫ h))))
    (hD₀ : divisorBundleClass f D₀.val = LineBundleClass.pullback ((Over.pullback f).map
        (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h)).left
          (LineBundleClass.mk L)) :
    ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk h)),
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.map
        (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h).op D = D₀ ∧
      divisorBundleClass f D.val = LineBundleClass.mk L := by
  let i : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h := Over.homMk (Spec.map φ)
  let g : pullback (Spec.map φ ≫ h) f ⟶ pullback h f := ((Over.pullback f).map i).left
  let π := pullback.fst h f
  let π₀ := pullback.fst (Spec.map φ ≫ h) f
  have H : IsPullback g π₀ π (Spec.map φ) := Over.isPullback_pullback_map_left f i
  have := SmoothOfRelativeDimension.smooth 1 f
  have hrel := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D₀.val.property
  -- `D₀` is cut out by a section of the restriction of `L`, which lifts to a section of `L`.
  obtain ⟨s₀, hs₀⟩ := ((InvertibleSheaf.pullback g).obj L).exists_zeroIdealSheaf_eq
    hrel.isEffectiveCartier (by
      rw [← LineBundleClass.pullback_mk, ← hD₀, divisorBundleClass_def, inv_inv])
  let _ : Algebra B B₀ := φ.hom.toAlgebra
  let _ : (pullback h f).Over (Spec (.of B)) := ⟨π⟩
  let _ : (pullback (Spec.map φ ≫ h) f).Over (Spec (.of B₀)) := ⟨π₀⟩
  have : IsProper (pullback h f ↘ Spec (.of B)) := inferInstanceAs (IsProper (pullback.fst h f))
  have : Flat (pullback h f ↘ Spec (.of B)) := inferInstanceAs (Flat (pullback.fst h f))
  obtain ⟨s, hs⟩ :=
    L.exists_pullbackSections_eq_of_forall_subsingleton_cohomology_one_fiber hL H hφ s₀
  exact exists_map_eq_and_divisorBundleClass_eq_of_zeroIdealSheaf_eq f i hφ' L s D₀
    ((congrArg _ hs).trans hs₀)

end TauCeti.AlgebraicGeometry
