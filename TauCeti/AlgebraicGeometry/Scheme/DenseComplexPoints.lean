/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Sections and stalks determined by dense complex points

On a reduced scheme `X`, a section over an open `V` is determined by its values at a family of
complex points whose images are dense: if its germ maps to `0` in `ℂ` at every such point in `V`,
it is zero. On a reduced scheme `S` with finitely many complex points `ξ i` whose images are dense,
an element of the stalk at `x` is zero as soon as every map from the stalk to `ℂ` through which
some `ξ i` factors kills it.

## Main results

* `AlgebraicGeometry.Scheme.eq_zero_of_stalkClosedPointTo_germ_eq_zero`: a section of a reduced
  scheme that vanishes at a dense family of complex points is zero.
* `AlgebraicGeometry.Scheme.stalk_eq_zero_of_forall_spec_comp_eq`: an element of a stalk of a
  reduced scheme killed by the maps to `ℂ` through which finitely many dense complex points factor
  is zero.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/General/Geometry/GeometricPoints.lean` (`New.stalk_eq_zero_of_forall_factor`,
`New.eventually_specializes_of_finite`), and `src/Lib/General/Geometry/DenseComplexPoints.lean`
(`New.IsSeparatingFamily.pointFn_ext`).
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {W : Type*}

/-- **A section is determined by its values at dense complex points.** On a reduced scheme `X`,
let `φ w` be complex points whose images are dense. A section `g` over an open `V` whose germ maps
to `0` in `ℂ` at every `φ w` lying in `V` is zero. -/
theorem eq_zero_of_stalkClosedPointTo_germ_eq_zero [IsReduced X]
    {φ : W → (Spec (.of ℂ) ⟶ X)} (hφ : Dense (Set.range fun w ↦ φ w (closedPoint ℂ)))
    {V : X.Opens} (g : Γ(X, V))
    (hg : ∀ (w : W) (hw : φ w (closedPoint ℂ) ∈ V),
      stalkClosedPointTo (φ w) (X.presheaf.germ V _ hw g) = 0) :
    g = 0 := by
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  -- Some `φ w` lies in the open set where `g` is a unit; there the image of `g` in `ℂ` is a unit.
  obtain ⟨_, hy, w, rfl⟩ := hφ.inter_open_nonempty _ (X.basicOpen g).isOpen
    ((X.basicOpen g).ne_bot_iff_nonempty.1 hne)
  obtain ⟨hw, hu⟩ := (X.mem_basicOpen'' g _).1 hy
  have := hu.map (stalkClosedPointTo (φ w)).hom
  rw [hg w hw] at this
  exact not_isUnit_zero this

/-- A point `f` of `S` with values in a local ring whose closed point specialises to `x` factors
through the spectrum of the stalk at `x`. -/
theorem spec_stalkSpecializes_comp_fromSpecStalk {S : Scheme.{0}} {R : CommRingCat.{0}}
    [IsLocalRing R] (f : Spec R ⟶ S) {x : S} (h : f (closedPoint R) ⤳ x) :
    Spec.map (S.presheaf.stalkSpecializes h ≫ stalkClosedPointTo f) ≫ S.fromSpecStalk x = f := by
  rw [Spec.map_comp, Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk,
    Spec_stalkClosedPointTo_fromSpecStalk]

/-- **An element of a stalk is determined by its images in `ℂ`.** Let `S` be reduced, with
finitely many complex points `ξ i` whose images are dense. An element `a` of the stalk at `x` is
zero if `ψ a = 0` for every map `ψ` from the stalk to `ℂ` through which some `ξ i` factors. -/
theorem stalk_eq_zero_of_forall_spec_comp_eq {S : Scheme.{0}} [IsReduced S] {J : Type*} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : Dense (Set.range fun i ↦ ξ i (closedPoint ℂ))) {x : S}
    (a : S.presheaf.stalk x)
    (h : ∀ (i : J) (ψ : S.presheaf.stalk x ⟶ .of ℂ),
      Spec.map ψ ≫ S.fromSpecStalk x = ξ i → ψ a = 0) :
    a = 0 := by
  obtain ⟨U, hxU, f, rfl⟩ := S.presheaf.exists_germ_eq a
  -- Remove from `U` the closures of the finitely many points `ξ i` that do not specialise to `x`.
  let C : Set S := {y | y ∈ Set.range (fun i ↦ ξ i (closedPoint ℂ)) ∧ ¬ y ⤳ x}
  have hC : C.Finite := (Set.finite_range _).subset fun _ hy ↦ hy.1
  let V : S.Opens := U ⊓ ⟨⋂ y ∈ C, (closure {y})ᶜ,
    hC.isOpen_biInter fun _ _ ↦ isClosed_closure.isOpen_compl⟩
  have hxV : x ∈ V :=
    ⟨hxU, Set.mem_iInter₂.2 fun y hy hxy ↦ hy.2 (specializes_iff_mem_closure.2 hxy)⟩
  let g : Γ(S, V) := S.presheaf.map (homOfLE inf_le_left).op f
  -- At a point `ξ i` of `V`, which specialises to `x`, the germ of `g` maps to `ψ (germ f) = 0`.
  have hg : g = 0 := by
    refine eq_zero_of_stalkClosedPointTo_germ_eq_zero hξ g fun i hi ↦ ?_
    have hspec : ξ i (closedPoint ℂ) ⤳ x := by
      by_contra hns
      exact Set.mem_iInter₂.1 hi.2 _ ⟨⟨i, rfl⟩, hns⟩ (subset_closure rfl)
    have := h i _ (spec_stalkSpecializes_comp_fromSpecStalk (ξ i) hspec)
    rwa [CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
      ← TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE inf_le_left) _ hi] at this
  rw [← TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE inf_le_left) _ hxV]
  change S.presheaf.germ V x hxV g = 0
  rw [hg, map_zero]

/-- The base change of a reduced scheme to the spectrum of a stalk of the base is reduced: its
stalks are those of the scheme. -/
theorem isReduced_pullback_fromSpecStalk {A S : Scheme.{0}} [IsReduced A] (z : A ⟶ S) (s : S) :
    IsReduced (pullback z (S.fromSpecStalk s)) := by
  have (p : (pullback z (S.fromSpecStalk s) : Scheme.{0})) :
      _root_.IsReduced ((pullback z (S.fromSpecStalk s)).presheaf.stalk p) := by
    let f := pullback.fst z (S.fromSpecStalk s)
    let e := RingEquiv.ofBijective (f.stalkMap p).hom
      ⟨(f.faithfullyFlat_stalkMap p (Flat.stalkMap f p)).injective, f.stalkMap_surjective p⟩
    exact isReduced_of_injective e.symm.toRingHom e.symm.injective
  exact isReduced_of_isReduced_stalk _

/-- Let `x w` be complex points of `A` with dense images, over finitely many points of `S`, and
let `s` be a point of `S`. The lifts of the `x w` to the base change of `A` to the spectrum of the
stalk at `s`, one for each map `ψ` from the stalk to `ℂ` through which `x w ≫ z` factors, have
dense images. -/
theorem dense_range_lift_fromSpecStalk {A S : Scheme.{0}} (z : A ⟶ S)
    {x : W → (Spec (.of ℂ) ⟶ A)} (hx : Dense (Set.range fun w ↦ x w (closedPoint ℂ)))
    (h_finite : (Set.range fun w ↦ (x w ≫ z) (closedPoint ℂ)).Finite) (s : S) :
    Dense (Set.range fun p : Σ' (w : W) (ψ : S.presheaf.stalk s ⟶ .of ℂ),
        Spec.map ψ ≫ S.fromSpecStalk s = x w ≫ z ↦
      pullback.lift (x p.1) (Spec.map p.2.1) p.2.2.symm (closedPoint ℂ)) := by
  let π := pullback.fst z (S.fromSpecStalk s)
  refine π.isEmbedding.dense_iff.2 fun y ↦ ?_
  -- Of the finitely many images in `S`, those near `z (π y)` specialise to `s`.
  let C : Set S := Set.range fun w ↦ (x w ≫ z) (closedPoint ℂ)
  have h_spec : z (π y) ⤳ s := by
    have := (Pullback.range_fst z (S.fromSpecStalk s)).subset (Set.mem_range_self y)
    simpa [range_fromSpecStalk] using this
  have h_near : ∀ᶠ a in nhds (π y), z a ∈ C → z a ⤳ s := by
    have h_disj : Disjoint (nhdsWithin s C) Filter.cofinite :=
      Filter.disjoint_cofinite_right.mpr ⟨C, self_mem_nhdsWithin, h_finite⟩
    exact (z.continuous.tendsto (π y)).eventually
      ((eventually_nhdsWithin_iff.mp
        h_disj.eventually_nhdsWithin_specializes).filter_mono (specializes_iff_nhds.1 h_spec))
  refine (((mem_closure_iff_frequently.1 (hx (π y))).and_eventually h_near).mono ?_).mem_closure
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  have hw_spec : (x w ≫ z) (closedPoint ℂ) ⤳ s := hw ⟨w, rfl⟩
  have hψ := spec_stalkSpecializes_comp_fromSpecStalk (x w ≫ z) hw_spec
  refine ⟨pullback.lift (x w) (Spec.map _) hψ.symm (closedPoint ℂ), ⟨⟨w, _, hψ⟩, rfl⟩, ?_⟩
  -- the image of the lift under the projection is `x w` (`Scheme.Hom.comp_apply`, read backwards)
  change (pullback.lift (x w) _ hψ.symm ≫ π) (closedPoint ℂ) = x w (closedPoint ℂ)
  rw [pullback.lift_fst]

end AlgebraicGeometry.Scheme
