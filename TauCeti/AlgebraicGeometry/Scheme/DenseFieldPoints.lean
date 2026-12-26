/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.Topology.DiscreteSubset

/-!
# Sections and stalks determined by dense points with values in a field

On a reduced scheme `X`, a section over an open `V` is determined by its values
(`AlgebraicGeometry.Scheme.Hom.sectionValue`) at a family of points with values in a field `K`
whose images are dense. On a reduced scheme `S` with `K`-points `ξ i` whose images are dense and
form a finite set, an element of the stalk at `x` is zero as soon as every map from the stalk to
`K` through which some `ξ i` factors kills it.

For `z : A ⟶ S` and `s : S`, the base change of a reduced `A` along `S.fromSpecStalk s` is reduced
(`AlgebraicGeometry.Scheme.isReduced_pullback_fromSpecStalk`), and `K`-points of `A` with dense
images, lying over finitely many points of `S`, lift to `K`-points of this base change with dense
images. So the vanishing criterion for sections applies on the base change as well. The case of
interest is `K = ℂ`.

## Main results

* `AlgebraicGeometry.Scheme.eq_zero_of_sectionValue_eq_zero`: a section of a reduced scheme whose
  values at a dense family of `K`-points vanish is zero.
* `AlgebraicGeometry.Scheme.eq_zero_of_forall_SpecMap_comp_fromSpecStalk_eq`: an element of a stalk
  of a reduced scheme killed by the maps to `K` through which dense `K`-points with finitely many
  images factor is zero.
* `AlgebraicGeometry.Scheme.dense_range_lift_fromSpecStalk`: dense `K`-points over finitely many
  points of the base lift to dense `K`-points of the base change to the spectrum of a stalk.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/General/Geometry/GeometricPoints.lean` (`New.stalk_eq_zero_of_forall_factor`,
`New.eventually_specializes_of_finite`), `src/Lib/General/Geometry/DenseComplexPoints.lean`
(`New.IsSeparatingFamily.pointFn_ext`), and `src/Lib/Shimura/ThetaModuli/FlatClosure.lean`
(`New.Variety.ThetaNull.isSeparatingFamily_stalk`, from which
`dense_range_lift_fromSpecStalk` and `isReduced_pullback_fromSpecStalk` are adapted). There the
points are complex points; here they take values in any field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {W : Type*}

/-- **A section is determined by its values at dense points.** On a reduced scheme `X`, let `φ w`
be `K`-points whose images are dense. A section `g` over an open `V` whose value at every `φ w` is
`0` is zero. -/
theorem eq_zero_of_sectionValue_eq_zero {X : Scheme.{u}} [IsReduced X]
    {φ : W → (Spec (.of K) ⟶ X)} (hφ : Dense (Set.range fun w ↦ φ w (closedPoint K)))
    {V : X.Opens} (g : Γ(X, V)) (hg : ∀ w, (φ w).sectionValue g = 0) :
    g = 0 := by
  refine X.eq_zero_of_evaluation_eq_zero_on_dense g hφ ?_
  rintro _ ⟨w, rfl⟩ hw
  have := hg w
  rw [Hom.sectionValue_eq_descResidueField_evaluation (φ w) hw] at this
  exact (X.descResidueField (stalkClosedPointTo (φ w))).hom.injective
    (this.trans (map_zero _).symm)

/-- **An element of a stalk is determined by its images in `K`.** Let `S` be reduced, with
`K`-points `ξ i` whose images are dense and form a finite set. An element `a` of the stalk at `x`
is zero if `ψ a = 0` for every map `ψ` from the stalk to `K` through which some `ξ i` factors. -/
theorem eq_zero_of_forall_SpecMap_comp_fromSpecStalk_eq {S : Scheme.{u}} [IsReduced S] {J : Type*}
    {ξ : J → (Spec (.of K) ⟶ S)} (hξ : Dense (Set.range fun i ↦ ξ i (closedPoint K)))
    (h_finite : (Set.range fun i ↦ ξ i (closedPoint K)).Finite) {x : S}
    (a : S.presheaf.stalk x)
    (h : ∀ (i : J) (ψ : S.presheaf.stalk x ⟶ .of K),
      Spec.map ψ ≫ S.fromSpecStalk x = ξ i → ψ a = 0) :
    a = 0 := by
  obtain ⟨U, hxU, f, rfl⟩ := S.presheaf.exists_germ_eq a
  -- Shrink `U` to a neighbourhood of `x` in which the points `ξ i` specialise to `x`.
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (h_finite.eventually_mem_imp_specializes x)
  let V : S.Opens := U ⊓ ⟨O, hOo⟩
  have hxV : x ∈ V := ⟨hxU, hxO⟩
  let g : Γ(S, V) := S.presheaf.map (homOfLE inf_le_left).op f
  -- At a point `ξ i` of `V`, which specialises to `x`, the value of `g` is `ψ (germ f) = 0`.
  have hg : g = 0 := by
    refine eq_zero_of_sectionValue_eq_zero hξ g fun i ↦ ?_
    by_cases hi : ξ i (closedPoint K) ∈ V
    · have hspec : ξ i (closedPoint K) ⤳ x := hO _ hi.2 ⟨i, rfl⟩
      have := h i _ (SpecMap_stalkSpecializes_stalkClosedPointTo_fromSpecStalk (ξ i) hspec)
      rw [Hom.sectionValue_of_apply_closedPoint_mem _ hi, CommRingCat.comp_apply]
      rwa [CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
        ← TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE inf_le_left) _ hi] at this
    · exact Hom.sectionValue_of_apply_closedPoint_notMem _ hi g
  rw [← TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE inf_le_left) _ hxV]
  exact (congrArg (S.presheaf.germ V x hxV) hg).trans (map_zero _)

/-- Let `x w` be `K`-points of `A` with dense images, over finitely many points of `S`, and let `s`
be a point of `S`. The lifts of the `x w` to the base change of `A` to the spectrum of the stalk at
`s`, one for each map `ψ` from the stalk to `K` through which `x w ≫ z` factors, have dense
images. -/
theorem dense_range_lift_fromSpecStalk {A S : Scheme.{u}} (z : A ⟶ S)
    {x : W → (Spec (.of K) ⟶ A)} (hx : Dense (Set.range fun w ↦ x w (closedPoint K)))
    (h_finite : (Set.range fun w ↦ (x w ≫ z) (closedPoint K)).Finite) (s : S) :
    Dense (Set.range fun p : Σ' (w : W) (ψ : S.presheaf.stalk s ⟶ .of K),
        Spec.map ψ ≫ S.fromSpecStalk s = x w ≫ z ↦
      pullback.lift (x p.1) (Spec.map p.2.1) p.2.2.symm (closedPoint K)) := by
  let π := pullback.fst z (S.fromSpecStalk s)
  refine π.isEmbedding.dense_iff.2 fun y ↦ ?_
  -- Of the finitely many images in `S`, those near `z (π y)` specialise to `s`.
  let C : Set S := Set.range fun w ↦ (x w ≫ z) (closedPoint K)
  have h_spec : z (π y) ⤳ s := by
    have := (Pullback.range_fst z (S.fromSpecStalk s)).subset (Set.mem_range_self y)
    simpa [range_fromSpecStalk] using this
  have h_near : ∀ᶠ a in nhds (π y), z a ∈ C → z a ⤳ s :=
    (z.continuous.tendsto (π y)).eventually
      ((h_finite.eventually_mem_imp_specializes s).filter_mono (specializes_iff_nhds.1 h_spec))
  refine (((mem_closure_iff_frequently.1 (hx (π y))).and_eventually h_near).mono ?_).mem_closure
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  have hw_spec : (x w ≫ z) (closedPoint K) ⤳ s := hw ⟨w, rfl⟩
  have hψ := SpecMap_stalkSpecializes_stalkClosedPointTo_fromSpecStalk (x w ≫ z) hw_spec
  refine ⟨pullback.lift (x w) (Spec.map _) hψ.symm (closedPoint K), ⟨⟨w, _, hψ⟩, rfl⟩, ?_⟩
  -- the image of the lift under the projection is `x w` (`Scheme.Hom.comp_apply`, read backwards)
  change (pullback.lift (x w) _ hψ.symm ≫ π) (closedPoint K) = x w (closedPoint K)
  rw [pullback.lift_fst]

end AlgebraicGeometry.Scheme
