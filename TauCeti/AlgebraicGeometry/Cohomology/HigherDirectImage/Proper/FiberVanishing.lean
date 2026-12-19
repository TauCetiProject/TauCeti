/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Vanishing
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Rank
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Zero
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# Degree-zero base change from fibre vanishing for proper families

For a proper morphism to a locally Noetherian base and finitely presented coefficients flat
over the base, vanishing of first cohomology over points closed in each affine chart of a cover
makes the zeroth direct image finite locally free. Its comparison under arbitrary base change
is an isomorphism, and its rank at each point is the dimension of zeroth fibre cohomology.

The affine inputs in `Cohomology.Fiber.Vanishing` are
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

private theorem affine_preimage_subsingleton_cohomology_one_fiber {U : S.Opens}
    (hU : IsAffineOpen U)
    (h₁ : f.SubsingletonCohomologyAtChartClosedPoints M hU 1) :
    let R := Γ(S, U)
    let W := f ⁻¹ᵁ U
    let := f.preimageOverAffineOpen hU
    let N := (Scheme.Modules.pullback W.ι).obj M
    ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (W.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj N) 1) := by
  intro R W _ _N
  exact fun I _ ↦
    (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
      M hU 1 I).mp (h₁ I)

variable [IsProper f] [IsLocallyNoetherian S] [M.IsFinitePresentation]

private theorem finite_projective_higherDirectImage_zero_sections {U : S.Opens}
    (hU : IsAffineOpen U)
    (hM : ∀ x : X,
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (h₁ : f.SubsingletonCohomologyAtChartClosedPoints M hU 1) :
    Module.Finite Γ(S, U) Γ((f.higherDirectImage 0).obj M, U) ∧
      Module.Projective Γ(S, U) Γ((f.higherDirectImage 0).obj M, U) := by
  let R := Γ(S, U)
  let W := f ⁻¹ᵁ U
  let N := (Scheme.Modules.pullback W.ι).obj M
  let := f.preimageOverAffineOpen hU
  have h := f.affineChartHypotheses_of_isProper M hU hM
  have := h.isNoetherianRing
  have := h.compactSpace
  have := h.isSeparated
  have hvan := f.affine_preimage_subsingleton_cohomology_one_fiber M hU h₁
  have := h.finiteCohomology 0
  have := projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    N h.flatStalks h.finiteCohomology hvan
  let e := (f.higherDirectImageSectionsLinearEquiv M 0 hU).trans
    (cohomologyOnTopBaseLinearEquiv N R 0)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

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
    isFiniteLocallyFree S ((f.higherDirectImage 0).obj M) :=
  ((f.higherDirectImage 0).obj M).isFiniteLocallyFree_of_finite_projective_sections U hU hcov
    fun i ↦ f.finite_projective_higherDirectImage_zero_sections M (hU i) hM (h₁ i)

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
  let J := Σ i : ι, {V : S'.affineOpens // (V : S'.Opens) ≤ g ⁻¹ᵁ U i}
  refine H.isIso_higherDirectImageBaseChange_app_of_baseAffineCover 0 M (J := J) U hU
    (fun j ↦ j.2.val.val) (fun j ↦ j.2.val.property)
    (g.iSup_affineOpens_le_preimage_eq_top_of_iSup_eq_top U hcov)
    Sigma.fst (fun j ↦ j.2.property) ?_
  rintro ⟨i, ⟨⟨V, hV⟩, hVU⟩⟩
  let U₀ := U i
  let hU₀ := hU i
  let := (g.appLE U₀ V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU₀
  let := f'.preimageOverAffineOpen hV
  let W := f ⁻¹ᵁ U₀
  let N := (Scheme.Modules.pullback W.ι).obj M
  have h := f.affineChartHypotheses_of_isProper M hU₀ hM
  have := h.isNoetherianRing
  have := h.compactSpace
  have := h.isSeparated
  have hvan := f.affine_preimage_subsingleton_cohomology_one_fiber M hU₀ (h₁ i)
  exact bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    N h.flatStalks h.finiteCohomology hvan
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

end

end AlgebraicGeometry.Scheme.Hom
