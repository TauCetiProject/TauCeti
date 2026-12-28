/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Period
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed

/-!
# Periods of the framed deformation space along loops

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`, and fix
a point `x₀` of the total space. Assume the base and group models are boundaryless and the group
model is finite-dimensional, hence complete. The framed deformation space
`T_fr = ker (d_A : Ω¹ → Ω²) / d_A {ξ ∈ Ω⁰ | ξ(x₀) = 0}`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace`) is, for a flat connection, the first-order
deformation space of the framed moduli of flat connections at `A`. On the group side, the
first-order deformations of the holonomy representation `ρ` are the group cocycles of `𝔤` with
the adjoint action of `ρ`. This file constructs the map from the de Rham side to the group side
on each loop: the **period** of a class along a `C²` loop `γ`

`[b] ↦ ∫_{L} b`,

the line integral of `b` along the horizontal lift `L` of `γ` through `x₀`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod`), a linear map
`T_fr → 𝔤`. It vanishes if `γ` starts away from the projection of `x₀`. It is well defined
because the based exact forms have zero periods along loops. By the fundamental theorem of calculus
along the horizontal lift, the period of `d_A ξ` is
`Ad(hol⁻¹) ξ(x₀) - ξ(x₀)`, which vanishes when `ξ(x₀) = 0`
(`horizontalPeriod_gaugeCovariantDeriv_eq_adjointContinuousLinearMap_sub_id_apply`
in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`).

* **The cocycle law.** For a `C²` path with the same value at times `s`, `t` and `u`, the
  periods satisfy `c_[s,u] - c_[s,t] = Ad(hol_[s,t]⁻¹) c_[t,u]`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod_trans`),
  while the holonomies multiply as `hol_[s,u] = hol_[t,u] hol_[s,t]`.
* **Coboundaries.** Assume in addition that the base is finite-dimensional and Hausdorff.
  For a connection with central curvature the coboundary `𝔤 → T_fr`,
  `v ↦ [d_A ξ]` with `ξ(x₀) = v` (`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary`),
  is carried to the group coboundary `Ad(hol⁻¹) v - v`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod_coboundary`). So for a flat
  connection the periods match the exact sequence `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0` with the
  sequence `0 → 𝔤 / 𝔤^ρ → Z¹ → H¹ → 0` of group cohomology on the first map. A connection with
  central curvature has in general no holonomy representation `ρ`; its role is then played by the
  adjoint holonomy representation `σ`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`), and `𝔤^ρ` by the
  invariants of `σ`.

For a flat connection over a connected σ-compact Hausdorff base, when the base and the structure
group are finite-dimensional and without boundary, the space `T_fr` is isomorphic to the space of
group cocycles
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`). That
isomorphism is constructed from primitives on the universal cover. On the class of a `C²` loop with
holonomy `h` it takes the value `-Ad(h) v`, where `v` is the period of this file
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁_ofCurve`).

## Main definitions

* `TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod`: the period of a class of the
  framed deformation space along a `C²` loop.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the tangent space of the representation variety as group cocycles, and its
  identification with the de Rham cohomology of the flat adjoint bundle).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle.adFramedDeformationSpace

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
  (x₀ : ManifoldTotalSpace G P) {γ : ℝ → B} {s t u : ℝ}

/-- The periods of closed tensorial one-forms along a `C²` path, as a linear map. -/
private def horizontalPeriodKer (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (s t : ℝ) :
    LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA) →ₗ[ℝ] EG :=
  hA.horizontalPeriodₗ hγ s t x₀ ∘ₗ (adTensorialForms G P IB IG 1).subtype ∘ₗ
    (LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)).subtype

private theorem horizontalPeriodKer_apply (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (t : ℝ) (b : LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)) :
    horizontalPeriodKer hβ hA x₀ hγ s t b =
      horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ := by
  rw [horizontalPeriodKer, LinearMap.comp_apply, LinearMap.comp_apply,
    IsConnectionForm.horizontalPeriodₗ_apply, Submodule.subtype_apply, Submodule.subtype_apply]

/-- The based exact forms `d_A ξ`, `ξ(x₀) = 0`, have zero periods along `C²` loops. -/
private theorem le_ker_horizontalPeriodKer (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hts : γ t = γ s) :
    ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)).subtype ≤
      LinearMap.ker (horizontalPeriodKer hβ hA x₀ hγ s t) := by
  rintro b ⟨ξ, hξ, hξb⟩
  have hb : (b : adTensorialForms G P IB IG 1) = adCovariantDeriv hβ hA ξ := hξb.symm
  have hξ0 : evalAdTensorialForms IB IG x₀ ξ = 0 := hξ
  rw [evalAdTensorialForms_apply] at hξ0
  rw [LinearMap.mem_ker, horizontalPeriodKer_apply, hb, coe_adCovariantDeriv,
    hA.horizontalPeriod_gaugeCovariantDeriv_eq_adjointContinuousLinearMap_sub_id_apply hγ hts
      β (mem_adTensorialForms.1 ξ.property), hξ0]
  exact map_zero _

/-- The **period** of a class of the framed deformation space along a `C²` loop `γ` from
time `s` to a time `t` with `γ t = γ s`: the line integral of a representing
closed tensorial one-form `b` along the horizontal lift of `γ` through `x₀`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod_mk`). It does not depend on
the representative, since the based exact forms have zero periods along loops. -/
def horizontalPeriod (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hts : γ t = γ s) : adFramedDeformationSpace hβ hA x₀ →ₗ[ℝ] EG :=
  Submodule.liftQ _ (horizontalPeriodKer hβ hA x₀ hγ s t)
    (le_ker_horizontalPeriodKer hβ hA x₀ hγ hts)

/-- The period of the class of a closed tensorial one-form `b` is the period of `b` along the
horizontal lift of the `C²` loop through `x₀`. -/
@[simp]
theorem horizontalPeriod_mk (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hts : γ t = γ s) (b : LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)) :
    horizontalPeriod hβ hA x₀ hγ hts (mk hβ hA x₀ b) =
      PrincipalBundle.horizontalPeriod A
        (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ := by
  rw [mk_apply, horizontalPeriod, Submodule.liftQ_apply, horizontalPeriodKer_apply]

/-- For a `C²` loop starting away from the projection of `x₀`, the framed period vanishes on
every class. -/
@[simp]
theorem horizontalPeriod_eq_zero_of_proj_ne (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hts : γ t = γ s) (hx₀ : proj G P x₀ ≠ γ s) :
    horizontalPeriod hβ hA x₀ hγ hts = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA x₀ c
  rw [horizontalPeriod_mk, PrincipalBundle.horizontalPeriod_eq_zero_of_proj_ne hx₀,
    LinearMap.zero_apply]

/-- **The cocycle law of periods.** For a `C²` path with the same value at times `s`,
`t` and `u`, the periods of a class `c` of the framed deformation space satisfy
`c_[s,u] - c_[s,t] = Ad(hol_[s,t]⁻¹) c_[t,u]`, the holonomies being based at `x₀`. -/
theorem horizontalPeriod_trans (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hts : γ t = γ s) (hus : γ u = γ s)
    (c : adFramedDeformationSpace hβ hA x₀) :
    horizontalPeriod hβ hA x₀ hγ hus c - horizontalPeriod hβ hA x₀ hγ hts c =
      Lie.adjointContinuousLinearMap (I := IG) (holonomy A γ s t x₀)⁻¹
        (horizontalPeriod hβ hA x₀ hγ (hus.trans hts.symm) c : EG) := by
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA x₀ c
  rw [horizontalPeriod_mk, horizontalPeriod_mk, horizontalPeriod_mk]
  have hb := mem_adTensorialForms.1 (b : adTensorialForms G P IB IG 1).property
  exact hA.horizontalPeriod_trans (isAdTensorialForm_one_iff.1 hb).2 hγ hts u

/-- **The periods of coboundaries are group coboundaries.** Assume in addition that the base is
finite-dimensional and Hausdorff. For a connection with central
curvature, in particular for a flat one, the period along a `C²` loop of the coboundary `[d_A ξ]` of
`v = ξ(x₀) ∈ 𝔤` is `Ad(hol⁻¹) v - v`, the holonomy being based at `x₀`. -/
theorem horizontalPeriod_coboundary [FiniteDimensional ℝ EB] [T2Space B]
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hts : γ t = γ s) (v : EG) :
    horizontalPeriod hβ hA x₀ hγ hts (coboundary hβ hA x₀ hF v) =
      (Lie.adjointContinuousLinearMap (I := IG) (holonomy A γ s t x₀)⁻¹ -
        ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G)) v := by
  obtain ⟨ξ, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [evalAdTensorialForms_apply, coboundary_eval, horizontalPeriod_mk]
  simp only [coe_adCovariantDeriv]
  exact hA.horizontalPeriod_gaugeCovariantDeriv_eq_adjointContinuousLinearMap_sub_id_apply hγ
    hts β (mem_adTensorialForms.1 ξ.property)

end TauCeti.PrincipalBundle.adFramedDeformationSpace
