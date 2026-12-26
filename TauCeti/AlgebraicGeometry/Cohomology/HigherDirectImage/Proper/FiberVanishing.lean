/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Rank
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Zero
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec

/-!
# Base change from fibre vanishing for proper families

For a proper morphism to a locally Noetherian base and finitely presented coefficients flat
over the base, vanishing of first cohomology over points closed in each affine chart of a cover
makes the zeroth direct image finite locally free. Its comparison under arbitrary base change
is an isomorphism, and its rank at each point is the dimension of zeroth fibre cohomology.

The closed-point test is defined in `Cohomology.Fiber.BaseChange`.
The affine inputs in `Cohomology.FiberVanishing` are
`projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber` and
`Scheme.Modules.bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber`.

The comparison is an isomorphism in every degree: by
`Scheme.Hom.isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ`
vanishing of `Hⁿ⁺¹` over the points closed in each chart makes the comparison for the `n`-th higher
direct image an isomorphism for every base change `g` whose image is covered by the charts. The
charts need not cover the base, and the coefficients need only be flat at the points over them. The
statements on the zeroth direct image use it for `n = 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, III.12.8–12.11.
* D. Mumford, *Abelian Varieties*, §5.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)

variable [IsProper f] [IsLocallyNoetherian S] [M.IsFinitePresentation]

variable {ι : Type*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i))
  (hcov : ⨆ i, U i = ⊤)
  (hM : ∀ x : X,
    letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
  (hMU : ∀ i (x : X), f x ∈ U i →
    letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
  (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints M (hU i) 1)

include hcov hM h₁ in
/-- For a proper morphism to a locally Noetherian base, finitely presented coefficients with
base-flat stalks and vanishing first cohomology on fibres over points closed in each chart of an
affine cover have finite locally free zeroth higher direct image. -/
theorem
    isFiniteLocallyFree_higherDirectImage_zero_of_subsingletonCohomologyAtChartClosedPoints :
    isFiniteLocallyFree S ((f.higherDirectImage 0).obj M) := by
  refine f.isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology M 0 U hU hcov
    fun i ↦ ?_
  let := f.preimageOverAffineOpen (hU i)
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M (hU i) fun x _ ↦ hM x
  exact ⟨hfin 0, projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    _ hN hfin (fun I _ ↦
      (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M (hU i) 1 I).mp (h₁ i I))⟩

include hcov hM h₁ in
/-- With the same properness, finiteness, flatness and vanishing hypotheses, the ordinary
pushforward is finite locally free. -/
theorem isFiniteLocallyFree_pushforward_of_subsingletonCohomologyAtChartClosedPoints :
    isFiniteLocallyFree S ((pushforward f).obj M) :=
  (isFiniteLocallyFree S).prop_of_iso (f.higherDirectImageZeroIso.app M)
    (f.isFiniteLocallyFree_higherDirectImage_zero_of_subsingletonCohomologyAtChartClosedPoints
      M U hU hcov hM h₁)

include hMU in
/-- **Base change below fibrewise vanishing.** Let `f : X ⟶ S` be a proper morphism to a locally
Noetherian base, not necessarily reduced, `U i` affine opens of `S`, which need not cover `S`, and
`M` finitely presented coefficients whose stalks at the points over the `U i` are base-flat, such
that `Hⁿ⁺¹` vanishes on the fibres over the points closed in each `U i`. Then the `n`-th higher
direct image commutes with base change along every `g : S' ⟶ S` whose image is covered by the `U i`:
for every cartesian square `g' ≫ f = f' ≫ g`, the comparison `g^* Rⁿ f_* M ⟶ Rⁿ f'_* g'^* M` is an
isomorphism. -/
theorem isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ
    (n : ℕ) (h : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints M (hU i) (n + 1))
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (hg : ⨆ i, g ⁻¹ᵁ U i = ⊤) (H : IsPullback g' f' f g) :
    IsIso ((higherDirectImageBaseChange H.w n).app M) := by
  refine H.isIso_higherDirectImageBaseChange_app_of_forall_affineOpens n M U hU hg
    fun i V hV hVU ↦ ?_
  let := (g.appLE (U i) V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen (hU i)
  let := f'.preimageOverAffineOpen hV
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M (hU i) (hMU i)
  exact bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber
    _ hN hfin (fun I _ ↦
      (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M (hU i) (n + 1) I).mp (h i I))
    (H.isPullback_resLE_preimage (hU i) hV hVU)

include hMU h₁ in
/-- Under the same properness and finiteness, base-flatness of the stalks at the points over the
affine charts `U i` and first-cohomology vanishing over the points closed in each `U i`, ordinary
pushforward commutes with base change along every `g : S' ⟶ S` whose image is covered by the
`U i`. -/
theorem isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (hg : ⨆ i, g ⁻¹ᵁ U i = ⊤) (H : IsPullback g' f' f g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M) := by
  have :=
    f.isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ
      M U hU hMU 0 h₁ hg H
  refine (isIso_comp_left_iff ((Scheme.Modules.pullback g).map
    (f.higherDirectImageZeroIso.hom.app M)) _).mp ?_
  rw [← H.toCommSq.higherDirectImageBaseChange_zero_app_comp_higherDirectImageZeroIso_hom]
  infer_instance

/-- Under the degree-zero local-freeness criterion, the rank at any point of the base is
the dimension of zeroth cohomology of the scheme-theoretic fibre. -/
theorem
  rank_higherDirectImage_zero_eq_fiberCohomologyFinrank_of_subsingletonCohomologyAtChartClosedPoints
    (s : S) :
    FiniteLocallyFreeSheaf.rank ⟨(f.higherDirectImage 0).obj M,
      f.isFiniteLocallyFree_higherDirectImage_zero_of_subsingletonCohomologyAtChartClosedPoints
        M U hU hcov hM h₁⟩ s = fiberCohomologyFinrank M f 0 s :=
  f.rank_higherDirectImage_eq_fiberCohomologyFinrank M 0 s _
    (f.isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ
      M U hU (fun _ x _ ↦ hM x) 0 h₁ ((S.fromSpecResidueField s).iSup_preimage_eq_top hcov)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)))

/-- Under the degree-zero local-freeness criterion, the rank of the ordinary pushforward
at a point equals the dimension of zeroth cohomology on the residue-field fibre. -/
theorem rank_pushforward_eq_fiberCohomologyFinrank_of_subsingletonCohomologyAtChartClosedPoints
    (s : S) :
    FiniteLocallyFreeSheaf.rank ⟨(pushforward f).obj M,
      f.isFiniteLocallyFree_pushforward_of_subsingletonCohomologyAtChartClosedPoints
        M U hU hcov hM h₁⟩ s = fiberCohomologyFinrank M f 0 s :=
  let E : FiniteLocallyFreeSheaf S := ⟨(f.higherDirectImage 0).obj M,
    f.isFiniteLocallyFree_higherDirectImage_zero_of_subsingletonCohomologyAtChartClosedPoints
      M U hU hcov hM h₁⟩
  let F : FiniteLocallyFreeSheaf S := ⟨(pushforward f).obj M,
    f.isFiniteLocallyFree_pushforward_of_subsingletonCohomologyAtChartClosedPoints
      M U hU hcov hM h₁⟩
  let e : E.obj ≅ F.obj := f.higherDirectImageZeroIso.app M
  rank_higherDirectImage_zero_eq_fiberCohomologyFinrank_of_subsingletonCohomologyAtChartClosedPoints
    f M U hU hcov hM h₁ s |>.symm.trans
      (congrArg (fun r : LocallyConstant S ℕ ↦ r s)
        (FiniteLocallyFreeSheaf.rank_eq_of_iso e)) |>.symm

end

end AlgebraicGeometry.Scheme.Hom
