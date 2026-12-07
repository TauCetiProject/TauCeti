/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Right
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Moment maps for the converted right action

Let a Lie group `G` act on the left on a manifold `M` with a two-form `σ`, and let
`TauCeti.LeftToRightAction G M` be the copy of `M` on which `G` acts on the right by
`y · g = g⁻¹ • y`. The identity map `TauCeti.LeftToRightAction.equiv` carries `σ` to the form
`σ' = (equiv⁻¹)^* σ` and a map `μ : M → 𝔤*` to `μ' = μ ∘ equiv⁻¹`. The generator `ξ♯` of the right
action is the opposite of the generator `ξ_M` of the left action
(`TauCeti.LeftToRightAction.rightFundamentalVectorField_apply_eq_neg`), so a moment-map statement
moved to the right action changes the sign of its contraction equation and keeps `σ` and `μ`:

* `σ'` evaluates as `σ` at the corresponding point
  (`TauCeti.LeftToRightAction.eval₂_mpullback_equiv_symm`). Since `equiv` underlies the
  diffeomorphism `TauCeti.LeftToRightAction.diffeomorph`, the general lemmas
  `TauCeti.SmoothForm.mpullback_mpullback_symm` and `IsLocalDiffeomorph.isSymplectic_mpullback_iff`
  show that `equiv^* σ' = σ` and that `σ'` is symplectic exactly when `σ` is;
* if `μ` is a moment map, then `ξ♯` is the Hamiltonian vector field of `-⟨μ', ξ⟩` for `σ'`,
  `ι_(ξ♯) σ' = -d⟨μ', ξ⟩`
  (`TauCeti.SmoothTwoForm.IsMomentMap.isHamiltonianVectorField_rightFundamentalVectorField`);
* if `μ` is moreover equivariant, then `μ'` is equivariant for the right coadjoint action,
  `μ'(y · g) = μ'(y) ∘ Ad_g`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_equiv_symm_op_smul_apply`; this holds for
  any coadjoint-equivariant map, `TauCeti.LeftToRightAction.apply_equiv_symm_op_smul_apply`), the
  generators differentiate it by `⟨dμ'(ξ♯), η⟩ = ⟨μ', ⁅ξ, η⁆⟩`
  (`mvfderiv_apply_equiv_symm_rightFundamentalVectorField`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), and the values of `σ'` on generators are those
  of `σ`, `σ'(ξ♯, η♯) = ⟨μ', ⁅ξ, η⁆⟩` (`eval₂_mpullback_equiv_symm_rightFundamentalVectorField`, in
  the same namespace).

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 9.3, 11.2 and 12.1 (left and right infinitesimal
  generators, momentum maps and their equivariance).
-/

public section

noncomputable section

open MulOpposite
open scoped Manifold ContDiff

namespace TauCeti

namespace LeftToRightAction

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {G : Type*}

/-- A two-form carried to `LeftToRightAction G M` evaluates as the original form at the
corresponding point of `M`. -/
theorem eval₂_mpullback_equiv_symm (σ : SmoothTwoForm I' M) (y : LeftToRightAction G M)
    (v w : TangentSpace I' y) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (equiv G M).symm contMDiff_equiv_symm σ) y v w =
      SmoothBundleForm.eval₂ σ ((equiv G M).symm y) v w := by
  rw [SmoothForm.eval₂_mpullback, mfderiv_equiv_symm_apply, mfderiv_equiv_symm_apply]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G] {N : Type*} [MulAction G N]

/-- **A coadjoint-equivariant map is equivariant for the converted right actions**: if
`μ(g • x) = Ad*_g μ(x)`, then for the right action `y · g = g⁻¹ • y`, `μ'(y · g) = μ'(y) ∘ Ad_g`,
the right coadjoint action `ν · g = ν ∘ Ad_g`. -/
theorem apply_equiv_symm_op_smul_apply {μ : N → Module.Dual 𝕜 (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : N), μ (g • x) = Lie.coadjointRepresentation 𝕜 I G g (μ x)) (g : G)
    (y : LeftToRightAction G N) (η : GroupLieAlgebra I G) :
    μ ((equiv G N).symm (op g • y)) η =
      μ ((equiv G N).symm y) (Lie.adjointContinuousLinearMap (I := I) g η) := by
  rw [equiv_symm_op_smul, hμ, Lie.coadjointRepresentation_apply, inv_inv]

end LeftToRightAction

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-- **The contraction equation for the converted right action.** If `μ` is a moment map of the
left action for `σ`, then on `LeftToRightAction G M`, with neither the form nor the moment map
negated, the generator `ξ♯` of the right action is the Hamiltonian vector field of `-⟨μ', ξ⟩`:
`ι_(ξ♯) σ' = -d⟨μ', ξ⟩`. -/
theorem IsMomentMap.isHamiltonianVectorField_rightFundamentalVectorField
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (ξ : GroupLieAlgebra I G) :
    IsHamiltonianVectorField
      (SmoothForm.mpullback (LeftToRightAction.equiv G M).symm
        LeftToRightAction.contMDiff_equiv_symm σ)
      (fun y ↦ -μ ((LeftToRightAction.equiv G M).symm y) ξ) (rightFundamentalVectorField I' ξ) :=
  (h.isHamiltonianVectorField ξ).neg.mpullback (X := rightFundamentalVectorField I' ξ)
    LeftToRightAction.contMDiff_equiv_symm (fun y ↦ (h.mdifferentiableAt ξ _).neg) fun y ↦ by
      rw [LeftToRightAction.mfderiv_equiv_symm_apply,
        LeftToRightAction.rightFundamentalVectorField_apply_eq_neg,
        InfinitesimalAction.fundamental_apply, Pi.neg_apply]

namespace IsEquivariantMomentMap

/-- **An equivariant moment map is equivariant for the converted right actions**: for the right
action `y · g = g⁻¹ • y`, `μ'(y · g) = μ'(y) ∘ Ad_g`, the right coadjoint action
`ν · g = ν ∘ Ad_g`. This is `TauCeti.LeftToRightAction.apply_equiv_symm_op_smul_apply`. -/
theorem apply_equiv_symm_op_smul_apply (h : σ.IsEquivariantMomentMap μ) (g : G)
    (y : LeftToRightAction G M) (η : GroupLieAlgebra I G) :
    μ ((LeftToRightAction.equiv G M).symm (op g • y)) η =
      μ ((LeftToRightAction.equiv G M).symm y) (Lie.adjointContinuousLinearMap (I := I) g η) :=
  LeftToRightAction.apply_equiv_symm_op_smul_apply h.apply_smul g y η

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- **The right generators realize the literature's infinitesimal coadjoint action.** Along the
generator `ξ♯` of the right action, the component `⟨μ', η⟩` of an equivariant moment map changes
at the rate `⟨μ', ⁅ξ, η⁆⟩`. -/
theorem mvfderiv_apply_equiv_symm_rightFundamentalVectorField (h : σ.IsEquivariantMomentMap μ)
    (y : LeftToRightAction G M) (ξ η : GroupLieAlgebra I G) :
    mvfderiv I' (fun y' ↦ μ ((LeftToRightAction.equiv G M).symm y') η) y
        (rightFundamentalVectorField I' ξ y) =
      μ ((LeftToRightAction.equiv G M).symm y) ⁅ξ, η⁆ := by
  rw [LeftToRightAction.mvfderiv_comp_equiv_symm (fun x ↦ μ x η),
    LeftToRightAction.rightFundamentalVectorField_apply_eq_neg, ← lie_skew,
    map_neg (μ ((LeftToRightAction.equiv G M).symm y))]
  have hc := momentCocycle_eq_zero_iff.1
    (h.momentCocycle_eq_zero ((LeftToRightAction.equiv G M).symm y)) η ξ
  rw [h.eval₂_apply, InfinitesimalAction.fundamental_apply] at hc
  -- The negation on the left is taken in the tangent space of `LeftToRightAction G M` at `y`,
  -- which is the tangent space of `M` at `(equiv G M).symm y` with the same charts, so
  -- `rw [map_neg]` cannot match it syntactically; `map_neg` applies up to this identification.
  exact (map_neg _ _).trans (congrArg Neg.neg hc)

/-- **The values of the form on generators are convention independent.** The carried form `σ'`
pairs the generators `ξ♯` and `η♯` of the right action to `⟨μ', ⁅ξ, η⁆⟩`, as `σ` pairs `ξ_M`
and `η_M`, because both generators change sign. -/
theorem eval₂_mpullback_equiv_symm_rightFundamentalVectorField (h : σ.IsEquivariantMomentMap μ)
    (y : LeftToRightAction G M) (ξ η : GroupLieAlgebra I G) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (LeftToRightAction.equiv G M).symm
          LeftToRightAction.contMDiff_equiv_symm σ) y
        (rightFundamentalVectorField I' ξ y) (rightFundamentalVectorField I' η y) =
      μ ((LeftToRightAction.equiv G M).symm y) ⁅ξ, η⁆ := by
  rw [LeftToRightAction.eval₂_mpullback_equiv_symm,
    LeftToRightAction.rightFundamentalVectorField_apply_eq_neg,
    LeftToRightAction.rightFundamentalVectorField_apply_eq_neg]
  have hc := momentCocycle_eq_zero_iff.1
    (h.momentCocycle_eq_zero ((LeftToRightAction.equiv G M).symm y)) ξ η
  simpa only [SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg,
    InfinitesimalAction.fundamental_apply] using hc

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
