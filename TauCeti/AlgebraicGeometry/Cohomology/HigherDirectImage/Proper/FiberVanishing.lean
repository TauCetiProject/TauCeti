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
# Degree-zero base change from fibre vanishing for proper families

For a proper morphism to a locally Noetherian base and finitely presented coefficients flat
over the base, vanishing of first cohomology over points closed in each affine chart of a cover
makes the zeroth direct image finite locally free. Its comparison under arbitrary base change
is an isomorphism. `Scheme.Hom.sectionBundle` packages the ordinary direct image as a finite
locally free sheaf, and its rank at each point is the dimension of zeroth fibre cohomology.

The closed-point test is defined in `Cohomology.Fiber.BaseChange`.
The affine inputs in `Cohomology.FiberVanishing` are
`projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber` and
`bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber`.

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
      M (hU i) hM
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

include hcov hM h₁ in
/-- Under the properness, finiteness, flatness and vanishing hypotheses of the degree-zero
local-freeness criterion, the zeroth higher direct image commutes with arbitrary base change. -/
theorem
    isIso_higherDirectImageBaseChange_zero_app_of_subsingletonCohomologyAtChartClosedPoints
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) : IsIso ((higherDirectImageBaseChange H.w 0).app M) := by
  refine H.isIso_higherDirectImageBaseChange_app_of_forall_affineOpens 0 M U hU
    (g.iSup_preimage_eq_top hcov) fun i V hV hVU ↦ ?_
  let U₀ := U i
  let hU₀ := hU i
  let := (g.appLE U₀ V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU₀
  let := f'.preimageOverAffineOpen hV
  let W := f ⁻¹ᵁ U₀
  let N := (Scheme.Modules.pullback W.ι).obj M
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU₀ hM
  exact bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    N hN hfin (fun I _ ↦
      (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M hU₀ 1 I).mp (h₁ i I))
    (H.isPullback_resLE_preimage hU₀ hV hVU)

include hcov hM h₁ in
/-- Under the same properness, finiteness, flatness and first-cohomology vanishing over points
closed in each affine chart `U i`, ordinary pushforward commutes with arbitrary base change. -/
theorem isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M) := by
  have :=
    isIso_higherDirectImageBaseChange_zero_app_of_subsingletonCohomologyAtChartClosedPoints
      f M U hU hcov hM h₁ H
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
    (f.isIso_higherDirectImageBaseChange_zero_app_of_subsingletonCohomologyAtChartClosedPoints
      M U hU hcov hM h₁ (IsPullback.of_hasPullback f (S.fromSpecResidueField s)))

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

/-- Over a locally Noetherian base, the finite locally free direct image of a proper family with
finitely presented, base-flat coefficients and vanishing first cohomology on the fibres over
points closed in each chart of an affine cover. -/
def sectionBundle : FiniteLocallyFreeSheaf S :=
  ⟨(pushforward f).obj M,
    f.isFiniteLocallyFree_pushforward_of_subsingletonCohomologyAtChartClosedPoints
      M U hU hcov hM h₁⟩

/-- The underlying module sheaf of the section bundle is the ordinary direct image. -/
@[simp]
theorem sectionBundle_obj : (f.sectionBundle M U hU hcov hM h₁).obj = (pushforward f).obj M := (rfl)

/-- The rank of the section bundle at `s` is the dimension, over its residue field, of the global
sections of the restriction of `M` to the fibre over `s`. -/
theorem rank_sectionBundle (s : S) :
    (f.sectionBundle M U hU hcov hM h₁).rank s = fiberCohomologyFinrank M f 0 s :=
  f.rank_pushforward_eq_fiberCohomologyFinrank_of_subsingletonCohomologyAtChartClosedPoints
    M U hU hcov hM h₁ s

end

end AlgebraicGeometry.Scheme.Hom
