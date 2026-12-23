/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice

/-!
# Orbit directions transverse to a symplectic cross-section

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, let `S` be a subspace of `𝔤`, and let
`Y = {x ∈ U | μ(x) ∈ S°}` be a regular cross-section of an open set `U`, with the submanifold
structure `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. At a point `z ∈ Y` where
the Kirillov form of `μ(z)` is nondegenerate on `S`, the orbit directions `S · z` form a
symplectic subspace whose `σ`-orthogonal is `T_z Y`, so `T_z M = S · z ⊕ T_z Y`. Hence the
differential `(ξ, v) ↦ ξ_M(z) + v` at `(1, z)` of the map `(g, y) ↦ g • y` from `G × Y` to `M` is
onto (`surjective_mfderiv_smul_crossSection`; the declarations named in this file are in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).

If a closed subgroup `K` of `G`, with a Lie group structure acting smoothly on `G`, acts smoothly
on `Y` through its inclusion into `G`, if these Kirillov forms are nondegenerate at every point
of `Y`, and if `dim K + dim S = dim G`, then the dimensions of `G ×_K Y` and `M` agree and the
action map `[g, y] ↦ g • y` from `G ×_K Y` to `M` is a local diffeomorphism
(`isLocalDiffeomorph_liftRightTranslation_crossSection`).
This covers both the principal cross-section `G ×_T Y → M` over the open Weyl chamber and the
cross-sections `G ×_{G_p} Y_p → M` at the walls.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `surjective_mfderiv_smul_crossSection`: the differential at `(1, z)` of `(g, y) ↦ g • y` is
  onto.
* `isLocalDiffeomorph_liftRightTranslation_crossSection`: `G ×_K Y → M` is a local
  diffeomorphism when `dim K + dim S = dim G`.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie BalancedProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {S : Submodule ℝ (GroupLieAlgebra I G)}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
  {n : ℕ}

include hσ in
/-- **Orbit directions and a cross-section span the tangent space.** Let `z` be a point of a
regular cross-section `Y = {x ∈ U | μ(x) ∈ S°}`, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, at which the Kirillov form of `μ(z)`
is nondegenerate on `S`. Then the differential at `(1, z)` of the map `(g, y) ↦ g • y` from
`G × Y` to `M` is onto: it is `(ξ, v) ↦ ξ_M(z) + v`, and `T_z M = S · z ⊕ T_z Y`. -/
theorem surjective_mfderiv_smul_crossSection {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E' - finrank ℝ S = n) (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator})
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    Surjective (mfderiv (I.prod 𝓘(ℝ, Fin n → ℝ)) I'
      (fun p : G × {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ p.1 • (p.2 : M)) (1, z)) := by
  let _ := h.crossSectionChartedSpace hreg hn
  -- The codomain `T_{1 • z} M` and `T_z M` are both the model space `E'`, so this type
  -- ascription holds by definitional unfolding.
  intro (w : TangentSpace I' (z : M))
  have hw : w ∈
      S.map ((InfinitesimalAction.fundamental I G I' M).eval z) ⊔
        (hσ.symplecticFormAt z).orthogonal
          (S.map ((InfinitesimalAction.fundamental I G I' M).eval z)) :=
    Submodule.eq_top_iff'.mp (hσ.isCompl_map_eval (h.momentCocycle_eq_zero z) hS).sup_eq_top w
  obtain ⟨_, ⟨ξ, -, rfl⟩, _, hv, hw⟩ := Submodule.mem_sup.mp hw
  rw [← h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσ z] at hv
  obtain ⟨v, rfl⟩ := hv
  refine ⟨(ξ, v), (mfderiv_smul_slice_apply
    ((h.contMDiff_coe_crossSection hreg hn).mdifferentiableAt (by simp)) ξ v).trans ?_⟩
  rw [← hw, InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
    ContinuousLinearMap.coe_coe]

variable [I.Boundaryless] [T2Space M] {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]

include hσ in
/-- **The action map `G ×_K Y → M` is a local diffeomorphism.** Let `Y = {x ∈ U | μ(x) ∈ S°}` be a
regular cross-section of an open set `U`, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, such that the Kirillov form of
`μ(y)` is nondegenerate on `S` at every point `y ∈ Y`. Let a closed subgroup `K`, with a Lie group
structure acting smoothly on `G` and `dim K + dim S = dim G`, act smoothly on `Y`, and let
`ι : Y → M` be the inclusion, equivariant along the inclusion `K → G`. Then the action map
`[g, y] ↦ g • ι y` of the balanced product `G ×_K Y` is a local diffeomorphism into `M`. -/
theorem isLocalDiffeomorph_liftRightTranslation_crossSection {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E' - finrank ℝ S = n) [MulAction K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}]
    (hK : letI := h.crossSectionChartedSpace hreg hn
      ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) ∞ K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator})
    (ι : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} →ₑ[((↑) : K → G)] M) (hι : ⇑ι = Subtype.val)
    (hS : ∀ z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}, ∀ Z ∈ S,
      (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0)
    (hdim : finrank ℝ F + finrank ℝ S = finrank ℝ E) :
    letI := h.crossSectionChartedSpace hreg hn
    haveI := h.isManifold_crossSection hreg hn
    haveI := hK
    letI := rightTranslationChartedSpace K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) F
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation ι) := by
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have := hK
  let _ := rightTranslationChartedSpace K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}
    I 𝓘(ℝ, Fin n → ℝ) F
  have hιs : ContMDiff 𝓘(ℝ, Fin n → ℝ) I' ∞ ι := by
    rw [hι]
    exact h.contMDiff_coe_crossSection hreg hn
  intro q
  induction q using induction_on_toRightTranslation with
  | h g z => ?_
  -- The dimensions: `dim Y = dim M - dim S` with `dim S ≤ dim M`, and `dim K + dim S = dim G`.
  have hdim' : finrank ℝ E + finrank ℝ (Fin n → ℝ) = finrank ℝ E' + finrank ℝ F := by
    have hY := hσ.finrank_orthogonal_map_eval_add_finrank (h.momentCocycle_eq_zero z) (hS z)
    rw [Module.finrank_fin_fun]
    omega
  -- The differential at `(1, z)` is onto, since `T_z M = S · z ⊕ T_z Y`.
  have hsurj := h.surjective_mfderiv_smul_crossSection hσ hreg hn z (hS z)
  rw [← hι] at hsurj
  exact isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one hιs hsurj hdim' g

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
