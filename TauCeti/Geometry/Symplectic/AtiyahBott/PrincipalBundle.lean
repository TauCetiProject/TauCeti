/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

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
  (`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`).
* **The curvature moment map** `⟨μ(A), ξ⟩ = ∫_Σ κ(F_A, ξ)`
  (`TauCeti.PrincipalBundle.atiyahBottMoment`), for a connection form `A` with curvature `F_A`, a
  tensorial two-form (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`).
  It vanishes at flat connections
  (`TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero`).

Both are invariant under the gauge group. A gauge function `u` acts on connection forms and on
tensorial forms by pullback along its automorphism `Φ_u : x ↦ x · u(x)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`,
`TauCeti.PrincipalBundle.gaugePullback`), a right action. The Atiyah–Bott form is preserved,
`Ω(Φ_u^* a, Φ_u^* b) = Ω(a, b)` (`TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`), so the
gauge group acts by symplectomorphisms of the affine space of connections, whose linear part is the
action on tensorial one-forms. The moment map is equivariant,
`⟨μ(Φ_u^* A), Φ_u^* ξ⟩ = ⟨μ(A), ξ⟩` (`TauCeti.PrincipalBundle.atiyahBottMoment_gaugePullback`): the
curvature of `Φ_u^* A` is `Φ_u^* F_A`, and the pairing `κ(F_A, ξ)` on the base is gauge invariant
(`TauCeti.PrincipalBundle.adPairing_gaugePullback`). Read with the left action
`u · A = Φ_{u⁻¹}^* A`, this is the coadjoint equivariance `μ(u · A) = Ad*_u μ(A)` of the gauge
group acting on its Lie algebra by `u · ξ = Φ_{u⁻¹}^* ξ`.

**The moment map equation.** The infinitesimal generator of `ξ` at `A` is `ξ_A = -d_A ξ`, a
tensorial one-form (`TauCeti.PrincipalBundle.adCovariantDeriv`). Along a line of connections,
`F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`, and the covariant Leibniz rule on the total space
(`TauCeti.wedgeWith_gaugeCovariantExtDeriv`) descends to `κ(d_A b, ξ) = d κ(b, ξ) + κ(ξ_A ∧ b)` on
`Σ`, whose exact term integrates to zero by Stokes' theorem on the closed surface. Hence
`⟨μ(A + t b), ξ⟩ = ⟨μ(A), ξ⟩ + t Ω(ξ_A, b) + (t² / 2) ∫_Σ κ([b ∧ b], ξ)`
(`TauCeti.PrincipalBundle.atiyahBottMoment_add_smul`), and the derivative at `t = 0` is the moment
map equation `ι_(ξ_A) Ω = dμ_ξ` in directional form
(`TauCeti.PrincipalBundle.hasDerivAt_atiyahBottMoment_add_smul`). Besides the invariance of `κ`
under the adjoint action, this uses its symmetry and the infinitesimal invariance
`κ([u, v], w) = κ(u, [v, w])` that it implies (`TauCeti.Lie.lieInvariant_of_adjoint_invariant`).

The same constructions for the trivial bundle, written directly with `𝔤`-valued forms on `Σ`, are
`TauCeti.atiyahBottFormWith` and `TauCeti.atiyahBottMomentWith` of
`TauCeti.Geometry.Symplectic.AtiyahBott.TrivialBundle`.

## Main definitions

* `TauCeti.PrincipalBundle.atiyahBottForm hκ o`: the Atiyah–Bott form on the tensorial one-forms.
* `TauCeti.PrincipalBundle.atiyahBottMoment hκ o hβ hA`: the curvature pairing
  `ξ ↦ ∫_Σ κ(F_A, ξ)` of a connection form `A`.

## Main results

* `TauCeti.PrincipalBundle.atiyahBottForm_isAlt`: the Atiyah–Bott form of a symmetric `κ` is
  alternating.
* `TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`: gauge transformations preserve it.
* `TauCeti.PrincipalBundle.atiyahBottMoment_gaugePullback`: the curvature moment map is gauge
  equivariant.
* `TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero`: it vanishes at flat
  connections.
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
(`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`). -/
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

/-! ### The curvature moment map -/

variable [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The curvature `F_A` of a connection form, as a tensorial two-form. -/
private def curvatureForm (hA : IsConnectionForm A) : adTensorialForms G P IB IG 2 :=
  ⟨gaugeCurvature β A, mem_adTensorialForms.2 (hA.isAdTensorialForm_gaugeCurvature hβ)⟩

omit [FiniteDimensional ℝ EB] [CompactSpace B] in
private theorem coe_curvatureForm (hA : IsConnectionForm A) :
    (curvatureForm hβ hA : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      gaugeCurvature β A :=
  (rfl)

/-- The **curvature moment map** of the gauge action on the connections of a principal bundle over a
closed oriented surface: the pairing `⟨μ(A), ξ⟩ = ∫_Σ κ(F_A, ξ)` of the curvature `F_A` of a
connection form `A` with an element `ξ` of the Lie algebra of the gauge group, a tensorial
zero-form. Here `β` is the bracket of the Lie algebra. -/
def atiyahBottMoment (hA : IsConnectionForm A) : adTensorialForms G P IB IG 0 →ₗ[ℝ] ℝ :=
  (SmoothForm.integralTopFormₗ o).comp (adPairing κ hκ (curvatureForm hβ hA))

theorem atiyahBottMoment_apply (hA : IsConnectionForm A) (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ =
      integralTopForm o (adPairing κ hκ
        ⟨gaugeCurvature β A, mem_adTensorialForms.2 (hA.isAdTensorialForm_gaugeCurvature hβ)⟩
        ξ).val := by
  rw [atiyahBottMoment, LinearMap.comp_apply, SmoothForm.integralTopFormₗ_apply, curvatureForm]

/-- **The curvature moment map is gauge equivariant**: `⟨μ(Φ_u^* A), Φ_u^* ξ⟩ = ⟨μ(A), ξ⟩`. The
curvature of `Φ_u^* A` is `Φ_u^* F_A`, and the pairing on the base is gauge invariant. -/
theorem atiyahBottMoment_gaugePullback (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u ξ) =
      atiyahBottMoment hκ o hβ hA ξ := by
  have hF : curvatureForm hβ (hA.mpullback_gaugeMap u.property) =
      gaugePullback u (curvatureForm hβ hA) :=
    Subtype.ext <| by
      rw [coe_curvatureForm, coe_gaugePullback, coe_curvatureForm]
      exact (mpullback_gaugeCurvature β _ _ A).symm
  rw [atiyahBottMoment, atiyahBottMoment, LinearMap.comp_apply, LinearMap.comp_apply, hF,
    adPairing_gaugePullback]

/-- **The curvature moment map vanishes at flat connections.** -/
theorem atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) : atiyahBottMoment hκ o hβ hA = 0 := by
  have h0 : curvatureForm hβ hA = 0 := Subtype.ext hF
  rw [atiyahBottMoment, h0, map_zero, LinearMap.comp_zero]

/-! ### The moment map equation -/

section MomentMapEquation

variable [T2Space B]

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] in
/-- The curvature along a line of connections, as tensorial two-forms:
`F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`. -/
private theorem curvatureForm_add_smul (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1)
    (t : ℝ) :
    curvatureForm hβ (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) =
      curvatureForm hβ hA + t • adCovariantExtDeriv hβ hA b + (t ^ 2 / 2) • adBracket hβ b b := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have hskew (a c : GroupLieAlgebra IG G) : β a c = -β c a :=
    (hβ a c).trans ((lie_skew a c).symm.trans (congrArg Neg.neg (hβ c a).symm))
  refine Subtype.ext ?_
  rw [coe_curvatureForm, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, coe_curvatureForm, coe_adCovariantExtDeriv, coe_adBracket]
  exact gaugeCurvature_add_smul β hskew A b t

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [IB.Boundaryless] [IG.Boundaryless] in
include hκ hβ in
/-- The infinitesimal form `κ([u, v], w) = κ(u, [v, w])` of the invariance of `κ` under the adjoint
action (`TauCeti.Lie.lieInvariant_of_adjoint_invariant`). -/
private theorem apply_bracket_apply (u v w : GroupLieAlgebra IG G) :
    κ (β u v) w = κ u (β v w) := by
  have h := Lie.lieInvariant_of_adjoint_invariant (I := IG) (G := G) (b := κ) hκ v u w
  rw [← hβ, ← hβ] at h
  have h' : κ (β v u) w = -κ u (β v w) := h
  have hs : β u v = -β v u :=
    (hβ u v).trans ((lie_skew u v).symm.trans (congrArg Neg.neg (hβ v u).symm))
  rw [hs, map_neg]
  exact neg_eq_iff_eq_neg.2 h'

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] in
/-- **Integration by parts on the base**: `κ(d_A b, ξ)_B = d κ(b, ξ)_B + κ(-d_A ξ ∧ b)_B`, the
descent of the covariant Leibniz rule on the total space. -/
private theorem adPairing_adCovariantExtDeriv (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    adPairing κ hκ (adCovariantExtDeriv hβ hA b) ξ =
      mextDerivₗ IB 1 (adPairing κ hκ b ξ) + adPairing κ hκ (-adCovariantDeriv hβ hA ξ) b := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have hskew (a c : GroupLieAlgebra IG G) : β a c = -β c a :=
    (hβ a c).trans ((lie_skew a c).symm.trans (congrArg Neg.neg (hβ c a).symm))
  refine (eq_adPairing_iff.2 ?_).symm
  rw [map_add, ← SmoothForm.mextDerivₗ_mpullback]
  -- The degrees `1 + 0 + 1`, `1 + 1` and `2 + 0` of the summands agree only up to evaluation.
  convert (wedgeWith_gaugeCovariantExtDeriv β κ hκs (apply_bracket_apply hκ hβ) hskew A b ξ).symm
    using 2
  all_goals first
    | exact congrArg _ (mpullback_proj_adPairing (hκ := hκ) (η := b) (η' := ξ))
    | exact (mpullback_proj_adPairing (hκ := hκ) (η := -adCovariantDeriv hβ hA ξ) (η' := b)).trans
        (by rw [Submodule.coe_neg, coe_adCovariantDeriv])
    | rw [coe_adCovariantExtDeriv]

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
  have hS : SmoothForm.integralTopFormₗ o (mextDerivₗ IB 1 (adPairing κ hκ b ξ)) = 0 := by
    rw [SmoothForm.integralTopFormₗ_apply, mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero (n := 1) o
      ((adPairing κ hκ b ξ).isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact
  rw [atiyahBottMoment, atiyahBottMoment, atiyahBottForm, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.compr₂_apply, curvatureForm_add_smul hβ hA b t, map_add,
    map_add,
    map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, adPairing_adCovariantExtDeriv hκ hβ hκs hA]
  simp only [map_add, map_smul, hS, smul_eq_mul]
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

end TauCeti.PrincipalBundle
