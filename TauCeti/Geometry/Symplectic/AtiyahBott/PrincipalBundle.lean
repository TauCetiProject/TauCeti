/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate

/-!
# The Atiyah–Bott form and the curvature moment map of a principal bundle

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, with Lie algebra `𝔤`,
and let `κ` be a bilinear form on `𝔤` invariant under the adjoint action, such as an
`Ad`-invariant inner product of a compact group. The connection forms on `P` form an affine space
over the tensorial one-forms of type `Ad`
(`TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`), the
one-forms on `Σ` with values in the adjoint bundle `ad P`. So the tangent space of the space of
connections at every point is the vector space of tensorial one-forms
(`TauCeti.PrincipalBundle.adTensorialForms G P IB IG 1`), and the Lie algebra of the gauge group is
the space of tensorial zero-forms, the equivariant maps `ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`.
This file defines, for a principal bundle that need not be trivial:

* **The Atiyah–Bott form** `Ω(a, b) = ∫_Σ κ(a ∧ b)` (`TauCeti.PrincipalBundle.atiyahBottForm`),
  where `κ(a ∧ b)` is the real two-form on `Σ` whose pullback to `P` is the paired wedge of `a`
  and `b` (`TauCeti.PrincipalBundle.adPairing`). It is the same bilinear form on the tangent
  space at every connection. For a symmetric `κ` it is alternating
  (`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`), and for a symmetric nondegenerate `κ` it is
  weakly nondegenerate (`TauCeti.PrincipalBundle.atiyahBottForm_nondegenerate`), by the
  nondegeneracy of the integrated pairing of tensorial forms
  (`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`). For a compact structure
  group with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]` it is block diagonal for this splitting: the central
  part of a one-form is orthogonal to the one-forms with values in `[𝔨, 𝔨]`
  (`TauCeti.PrincipalBundle.atiyahBottForm_adCenterProjection_left_eq_zero`). For a connection form
  `A₀`, the one-form `θ_A(b) = ½ Ω(A - A₀, b)` on the affine space of connection forms
  (`TauCeti.PrincipalBundle.atiyahBottPrimitive`) changes along the line `A + t a` with
  derivative `½ Ω(a, b)`. So for a symmetric `κ` its directional derivatives along constant
  directions satisfy `∂_a θ(b) - ∂_b θ(a) = Ω(a, b)` at every connection form
  (`TauCeti.PrincipalBundle.deriv_atiyahBottPrimitive_add_smul_sub_deriv`). This identity is the
  formula `Ω = dθ` evaluated on constant vector fields, the informal content of `Ω` being exact
  and hence closed; no exterior derivative on the affine space of connections is formalised here,
  so only this identity is stated.
* **The curvature moment map** `⟨μ(A), ξ⟩ = ∫_Σ κ(F_A, ξ)`
  (`TauCeti.PrincipalBundle.atiyahBottMoment`), for a connection form `A` with curvature `F_A`, a
  tensorial two-form (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`).
  It vanishes at flat connections
  (`TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero`), and for a
  nondegenerate `κ` only there (`TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_iff`): if
  `F_A ≠ 0`, some section `ξ` of `ad P` has `∫_Σ κ(F_A, ξ) ≠ 0`, by the same nondegeneracy.

Both are invariant under the gauge group. A gauge function `u` acts on connection forms and on
tensorial forms by pullback along its automorphism `Φ_u : x ↦ x · u(x)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`,
`TauCeti.PrincipalBundle.gaugePullback`), a right action. The Atiyah–Bott form is preserved,
`Ω(Φ_u^* a, Φ_u^* b) = Ω(a, b)` (`TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`), so the
gauge group acts on the affine space of connections preserving `Ω`, with linear part the action on
tensorial one-forms. The moment map is equivariant,
`⟨μ(Φ_u^* A), Φ_u^* ξ⟩ = ⟨μ(A), ξ⟩` (`TauCeti.PrincipalBundle.atiyahBottMoment_gaugePullback`): the
curvature of `Φ_u^* A` is `Φ_u^* F_A`, and the pairing `κ(F_A, ξ)` on the base is gauge invariant
(`TauCeti.PrincipalBundle.adPairing_gaugePullback`). Read with the left action
`u · A = Φ_{u⁻¹}^* A`, this is the coadjoint equivariance `μ(u · A) = Ad*_u μ(A)` of the gauge
group acting on its Lie algebra by `u · ξ = Φ_{u⁻¹}^* ξ`.

**The moment map equation.** The infinitesimal generator of `ξ` at `A` is `ξ_A = -d_A ξ`, a
tensorial one-form (`TauCeti.PrincipalBundle.adCovariantDeriv`): along the gauge transformations
`exp(t ξ)` acting on the left, `A` moves with velocity `-d_A ξ` at `t = 0`
(`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul`). Along a line of
connections, `F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`
(`TauCeti.PrincipalBundle.adCurvature_add_smul`), and the covariant Leibniz rule on the total space
(`TauCeti.wedgeWith_gaugeCovariantExtDeriv`) descends to `κ(d_A b, ξ) = d κ(b, ξ) + κ(ξ_A ∧ b)`
on `Σ` (`TauCeti.PrincipalBundle.adPairing_adCovariantExtDeriv`), whose exact term integrates to
zero by Stokes' theorem on the closed surface. Hence
`⟨μ(A + t b), ξ⟩ = ⟨μ(A), ξ⟩ + t Ω(ξ_A, b) + (t² / 2) ∫_Σ κ([b ∧ b], ξ)`
(`TauCeti.PrincipalBundle.atiyahBottMoment_add_smul`), and the derivative at `t = 0` is the moment
map equation `ι_(ξ_A) Ω = dμ_ξ` in directional form
(`TauCeti.PrincipalBundle.hasDerivAt_atiyahBottMoment_add_smul`). Besides the invariance of `κ`
under the adjoint action, this uses its symmetry and the infinitesimal invariance
`κ([u, v], w) = κ(u, [v, w])` that it implies
(`TauCeti.Lie.apply_lie_apply_of_adjoint_invariant`).

The same constructions for the trivial bundle, written directly with `𝔤`-valued forms on `Σ`, are
`TauCeti.atiyahBottFormWith` and `TauCeti.atiyahBottMomentWith` of
`TauCeti.Geometry.Symplectic.AtiyahBott.TrivialBundle`.

## Main definitions

* `TauCeti.PrincipalBundle.atiyahBottForm hκ o`: the Atiyah–Bott form on the tensorial one-forms.
* `TauCeti.PrincipalBundle.atiyahBottPrimitive hκ o hA₀ hA`: the primitive
  `b ↦ ½ Ω(A - A₀, b)` of the Atiyah–Bott form at a connection form `A`, based at `A₀`.
* `TauCeti.PrincipalBundle.atiyahBottMoment hκ o hβ hA`: the curvature pairing
  `ξ ↦ ∫_Σ κ(F_A, ξ)` of a connection form `A`.

## Main results

* `TauCeti.PrincipalBundle.atiyahBottForm_isAlt`: the Atiyah–Bott form of a symmetric `κ` is
  alternating.
* `TauCeti.PrincipalBundle.atiyahBottForm_nondegenerate`: for a symmetric nondegenerate `κ` it
  is weakly nondegenerate.
* `TauCeti.PrincipalBundle.deriv_atiyahBottPrimitive_add_smul_sub_deriv`: for a symmetric `κ`,
  `Ω(a, b) = ∂_a θ(b) - ∂_b θ(a)` for the primitive `θ`, along constant directions.
* `TauCeti.PrincipalBundle.atiyahBottForm_adCenterProjection_left_eq_zero`: for a compact
  structure group it is block diagonal for the splitting `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`.
* `TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`: gauge transformations preserve it.
* `TauCeti.PrincipalBundle.atiyahBottMoment_gaugePullback`: the curvature moment map is gauge
  equivariant.
* `TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_iff`: for a nondegenerate `κ` its zero level
  is the flat connections.
* `TauCeti.PrincipalBundle.atiyahBottMoment_add_smul`,
  `TauCeti.PrincipalBundle.hasDerivAt_atiyahBottMoment_add_smul`: the moment map along a line of
  connections, and the moment map equation `ι_(ξ_A) Ω = dμ_ξ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the curvature as an equivariant moment map for the
  gauge group acting on the connections of a principal bundle).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §§25.3–25.4.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))

/-! ### The Atiyah–Bott form -/

/-- The **Atiyah–Bott form** `Ω(a, b) = ∫_Σ κ(a ∧ b)` on the tangent space of the space of
connections of a principal bundle over a closed oriented surface `Σ`: the tensorial one-forms of
type `Ad`, paired by an `Ad`-invariant bilinear form `κ` on the Lie algebra. It does not depend on
the base connection. For a symmetric `κ` it is alternating
(`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`), and for a symmetric nondegenerate `κ` weakly
nondegenerate (`TauCeti.PrincipalBundle.atiyahBottForm_nondegenerate`). -/
def atiyahBottForm : LinearMap.BilinForm ℝ (adTensorialForms G P IB IG 1) :=
  (adPairing κ hκ).compr₂ (SmoothForm.integralTopFormₗ o)

theorem atiyahBottForm_apply (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o a b = integralTopForm o (adPairing κ hκ a b).val := by
  rw [atiyahBottForm, LinearMap.compr₂_apply, SmoothForm.integralTopFormₗ_apply]

/-- The Atiyah–Bott form of a symmetric `κ` is antisymmetric. -/
theorem atiyahBottForm_swap (hκs : ∀ u v, κ u v = κ v u) (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o b a = -atiyahBottForm hκ o a b := by
  rw [atiyahBottForm, LinearMap.compr₂_apply, LinearMap.compr₂_apply, adPairing_swap hκs a b,
    map_neg]

/-- The Atiyah–Bott form of a symmetric `κ` is alternating. -/
theorem atiyahBottForm_isAlt (hκs : ∀ u v, κ u v = κ v u) :
    (atiyahBottForm (P := P) hκ o).IsAlt :=
  fun a ↦ by
    have h := atiyahBottForm_swap (P := P) hκ o hκs a a
    linarith

/-- **Gauge transformations preserve the Atiyah–Bott form**:
`Ω(Φ_u^* a, Φ_u^* b) = Ω(a, b)`. -/
@[simp]
theorem atiyahBottForm_gaugePullback (u : gaugeGroup G P IB IG)
    (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o (gaugePullback u a) (gaugePullback u b) = atiyahBottForm hκ o a b := by
  rw [atiyahBottForm, LinearMap.compr₂_apply, LinearMap.compr₂_apply, adPairing_gaugePullback]

/-- **The central part is `Ω`-orthogonal to the forms with values in the derived algebra**: if
`p_𝔷 b = 0`, then `Ω(p_𝔷 a, b) = 0`. So, for a compact structure group, the Atiyah–Bott form is
block diagonal for the splitting `𝔨 = 𝔷 ⊕ 𝔨_ss`. -/
theorem atiyahBottForm_adCenterProjection_left_eq_zero [FiniteDimensional ℝ EG] [CompactSpace G]
    (a : adTensorialForms G P IB IG 1) {b : adTensorialForms G P IB IG 1}
    (hb : adCenterProjection G P IB IG 1 b = 0) :
    atiyahBottForm hκ o (adCenterProjection G P IB IG 1 a) b = 0 := by
  rw [atiyahBottForm_apply, ← SmoothForm.integralTopFormₗ_apply,
    adPairing_adCenterProjection_left_eq_zero a hb, map_zero]

/-- **The Atiyah–Bott form is weakly nondegenerate** when `κ` is symmetric and nondegenerate: if
`Ω(a, b) = 0` for every tensorial one-form `b`, then `a = 0`, and likewise in the second
argument. -/
theorem atiyahBottForm_nondegenerate [T2Space B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) : (atiyahBottForm (P := P) hκ o).Nondegenerate := by
  have hleft : LinearMap.SeparatingLeft (atiyahBottForm (P := P) hκ o) := fun a ha ↦ by
    by_contra hne
    obtain ⟨b, hb⟩ := exists_integralTopForm_adPairing_ne_zero o (show 1 + 1 = 2 from rfl) hκ' hne
    have h := ha b
    rw [atiyahBottForm_apply] at h
    exact hb (by rwa [LinearEquiv.cast_refl_apply])
  refine ⟨hleft, fun b hb ↦ hleft b fun a ↦ ?_⟩
  rw [atiyahBottForm_swap hκ o hκs, hb, neg_zero]

/-! ### A primitive of the Atiyah–Bott form -/

section Primitive

variable {A₀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The **primitive of the Atiyah–Bott form** based at a connection form `A₀`: the one-form
`θ_A(b) = ½ Ω(A - A₀, b)` on the affine space of connection forms. For a symmetric `κ` its
directional derivatives satisfy `∂_a θ(b) - ∂_b θ(a) = Ω(a, b)`
(`TauCeti.PrincipalBundle.deriv_atiyahBottPrimitive_add_smul_sub_deriv`). -/
def atiyahBottPrimitive (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG 1 →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • atiyahBottForm hκ o ⟨A - A₀, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA₀)⟩

theorem atiyahBottPrimitive_apply (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    atiyahBottPrimitive hκ o hA₀ hA b = (2 : ℝ)⁻¹ *
      atiyahBottForm hκ o ⟨A - A₀, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA₀)⟩ b :=
  (rfl)

/-- **The primitive along a line of connections**: `θ_(A + t a)(b) = θ_A(b) + (t / 2) Ω(a, b)`. -/
theorem atiyahBottPrimitive_add_smul (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A)
    (a b : adTensorialForms G P IB IG 1) (t : ℝ) :
    atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)) b =
      atiyahBottPrimitive hκ o hA₀ hA b + t / 2 * atiyahBottForm hκ o a b := by
  have h : (⟨A + t • (a : SmoothForm _ _ EG 1) - A₀, mem_adTensorialForms.2
      ((hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)).isAdTensorialForm_sub
        hA₀)⟩ : adTensorialForms G P IB IG 1) =
      ⟨A - A₀, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA₀)⟩ + t • a :=
    Subtype.ext (by rw [Submodule.coe_add, Submodule.coe_smul]; exact add_sub_right_comm _ _ _)
  rw [atiyahBottPrimitive_apply, atiyahBottPrimitive_apply, h, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Along the line `A + t a`, the primitive `θ_(A + t a)(b)` has derivative `½ Ω(a, b)`. -/
theorem hasDerivAt_atiyahBottPrimitive_add_smul (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) (a b : adTensorialForms G P IB IG 1) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)) b)
      ((2 : ℝ)⁻¹ * atiyahBottForm hκ o a b) t₀ := by
  simp_rw [atiyahBottPrimitive_add_smul hκ o hA₀ hA a b]
  convert ((hasDerivAt_id t₀).mul_const ((2 : ℝ)⁻¹ * atiyahBottForm hκ o a b)).const_add
    (atiyahBottPrimitive hκ o hA₀ hA b) using 1
  · funext t
    simp only [id]
    ring
  · ring

/-- **The Atiyah–Bott form as a derivative of its primitive**: for a symmetric `κ` and the
primitive `θ` based at any connection form, `∂_a θ(b) - ∂_b θ(a) = Ω(a, b)` at every connection
form `A`, where `∂_a` is the derivative at `t = 0` along the line `A + t a`. This is the formula
`Ω = dθ` evaluated on the constant vector fields `a` and `b`; no exterior derivative on the affine
space of connections is formalised here. -/
theorem deriv_atiyahBottPrimitive_add_smul_sub_deriv (hκs : ∀ u v, κ u v = κ v u)
    (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A) (a b : adTensorialForms G P IB IG 1) :
    deriv (fun t : ℝ ↦ atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)) b) 0 -
      deriv (fun t : ℝ ↦ atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) a) 0 =
      atiyahBottForm hκ o a b := by
  rw [(hasDerivAt_atiyahBottPrimitive_add_smul hκ o hA₀ hA a b 0).deriv,
    (hasDerivAt_atiyahBottPrimitive_add_smul hκ o hA₀ hA b a 0).deriv,
    atiyahBottForm_swap hκ o hκs b a]
  ring

end Primitive

/-! ### The curvature moment map -/

variable [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The **curvature moment map** of the gauge action on the connections of a principal bundle over a
closed oriented surface: the pairing `⟨μ(A), ξ⟩ = ∫_Σ κ(F_A, ξ)` of the curvature `F_A` of a
connection form `A` with an element `ξ` of the Lie algebra of the gauge group, a tensorial
zero-form. Here `β` is the bracket of the Lie algebra. -/
def atiyahBottMoment (hA : IsConnectionForm A) : adTensorialForms G P IB IG 0 →ₗ[ℝ] ℝ :=
  (SmoothForm.integralTopFormₗ o).comp (adPairing κ hκ (adCurvature hβ hA))

theorem atiyahBottMoment_apply (hA : IsConnectionForm A) (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ =
      integralTopForm o (adPairing κ hκ (adCurvature hβ hA) ξ).val := by
  rw [atiyahBottMoment, LinearMap.comp_apply, SmoothForm.integralTopFormₗ_apply]

/-- **The curvature moment map is gauge equivariant**: `⟨μ(Φ_u^* A), Φ_u^* ξ⟩ = ⟨μ(A), ξ⟩`. The
curvature of `Φ_u^* A` is `Φ_u^* F_A`, and the pairing on the base is gauge invariant. -/
theorem atiyahBottMoment_gaugePullback (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u ξ) =
      atiyahBottMoment hκ o hβ hA ξ := by
  rw [atiyahBottMoment, atiyahBottMoment, LinearMap.comp_apply, LinearMap.comp_apply,
    adCurvature_mpullback_gaugeMap, adPairing_gaugePullback]

/-- **The curvature moment map vanishes at flat connections.** -/
theorem atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) : atiyahBottMoment hκ o hβ hA = 0 := by
  have h0 : adCurvature hβ hA = 0 := Subtype.ext (by rw [coe_adCurvature, hF, Submodule.coe_zero])
  rw [atiyahBottMoment, h0, map_zero, LinearMap.comp_zero]

/-! ### The moment map equation -/

section MomentMapEquation

variable [T2Space B]

/-- **The moment map along a line of connections.** For a symmetric `κ` invariant under the
adjoint action,
`⟨μ(A + t b), ξ⟩ = ⟨μ(A), ξ⟩ + t Ω(ξ_A, b) + (t² / 2) ∫_Σ κ([b ∧ b], ξ)`, where
`ξ_A = -d_A ξ` is the infinitesimal generator of the gauge action. -/
theorem atiyahBottMoment_add_smul (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (t : ℝ) (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t))
        ξ =
      atiyahBottMoment hκ o hβ hA ξ + t * atiyahBottForm hκ o (-adCovariantDeriv hβ hA ξ) b +
        t ^ 2 / 2 * SmoothForm.integralTopFormₗ o (adPairing κ hκ (adBracket hβ b b) ξ) := by
  rw [atiyahBottMoment, atiyahBottMoment, atiyahBottForm, adCurvature_add_smul hβ hA b t]
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, adPairing_adCovariantExtDeriv hβ hκ hκs hA,
    SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero, smul_eq_mul]
  ring

/-- **The moment map equation** `ι_(ξ_A) Ω = dμ_ξ`, in directional form: along the line `A + t b`
through any connection form `A`, the derivative of `⟨μ, ξ⟩` at `t = 0` is `Ω(ξ_A, b)`, where
`ξ_A = -d_A ξ` is the infinitesimal generator of the gauge action. -/
theorem hasDerivAt_atiyahBottMoment_add_smul (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    HasDerivAt (fun t : ℝ ↦ atiyahBottMoment hκ o hβ
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) ξ)
      (atiyahBottForm hκ o (-adCovariantDeriv hβ hA ξ) b) 0 := by
  simp_rw [atiyahBottMoment_add_smul hκ o hβ hκs hA]
  set c₁ := atiyahBottForm hκ o (-adCovariantDeriv hβ hA ξ) b
  set c₂ := SmoothForm.integralTopFormₗ o (adPairing κ hκ (adBracket hβ b b) ξ)
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add
    (atiyahBottMoment hκ o hβ hA ξ)).add (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const c₂)
  convert h using 1
  · funext t
    simp only [Pi.add_apply, id, mul_comm t]
  · simp

end MomentMapEquation

/-! ### The flat connections -/

section Flat

variable [T2Space B]

/-- **The zero level of the curvature moment map is the flat connections**: for a nondegenerate
`κ`, `μ(A) = 0` exactly when the curvature `F_A` vanishes. -/
theorem atiyahBottMoment_eq_zero_iff (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) : atiyahBottMoment hκ o hβ hA = 0 ↔ gaugeCurvature β A = 0 := by
  refine ⟨fun h ↦ ?_, atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero hκ o hβ hA⟩
  by_contra hne
  have hF : adCurvature hβ hA ≠ 0 := fun h0 ↦ hne (by
    have h1 := congrArg Subtype.val h0
    rwa [coe_adCurvature] at h1)
  obtain ⟨ξ, hξ⟩ := exists_integralTopForm_adPairing_ne_zero o (show 2 + 0 = 2 from rfl) hκ' hF
  have hμ := LinearMap.congr_fun h ξ
  rw [atiyahBottMoment_apply, LinearMap.zero_apply] at hμ
  exact hξ (by rwa [LinearEquiv.cast_refl_apply])

end Flat

end TauCeti.PrincipalBundle
