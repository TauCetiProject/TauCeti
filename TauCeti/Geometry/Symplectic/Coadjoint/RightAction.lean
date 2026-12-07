/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Lie.FundamentalVectorField.Right

/-!
# The coadjoint orbit as a right space: the opposite sign convention for generators

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, let `ν ∈ 𝔤*`, and let
`O = G ⧸ G_ν` be its coadjoint orbit with the Kirillov–Kostant–Souriau form `ω`
(`Module.Dual.coadjointOrbitForm`) and the orbit map `μ : O → 𝔤*`, `[g] ↦ Ad*_g ν`. Tau Ceti's
conventions are those of a left action: `Ad*_g ν = ν ∘ Ad_(g⁻¹)`, the generator `ξ_O` of `ξ ∈ 𝔤`
is the derivative of `g ↦ g • x` at the identity, and `μ` is a moment map,
`d⟨μ, ξ⟩ = ι_(ξ_O) ω` (`Module.Dual.isEquivariantMomentMap_coadjointOrbitForm`). Differentiating
the coadjoint action gives `⟨dμ(ξ_O), η⟩ = ⟨μ, ⁅η, ξ⁆⟩`.

Much of the literature instead lets `𝔤` act on `𝔤*` by `⟨ξ · ν, η⟩ = ⟨ν, ⁅ξ, η⁆⟩`. This is the
infinitesimal form of the *right* action `ν · g = ν ∘ Ad_g = Ad*_(g⁻¹) ν`, so its generators are
the opposite vectors. This file makes that comparison on the orbit itself. The right space is
`TauCeti.LeftToRightAction G O`, a copy of `O` on which `G` acts by `y · g = g⁻¹ • y`, and the
comparison is the identity map `TauCeti.LeftToRightAction.equiv`, which carries `ω` to the form
`ω'` (`Module.Dual.rightCoadjointOrbitForm`) and `μ` to `μ' = μ ∘ equiv⁻¹`. Writing `ξ♯` for the
generator of the right action (`TauCeti.rightFundamentalVectorField`):

* the identity comparison preserves the form, `equiv^* ω' = ω`
  (`Module.Dual.mpullback_equiv_rightCoadjointOrbitForm`), so `ω'` is again symplectic
  (`Module.Dual.isSymplectic_rightCoadjointOrbitForm`);
* `μ'` is equivariant for the right actions, `μ'(y · g) = μ'(y) ∘ Ad_g`
  (`Module.Dual.orbitMap_equiv_symm_op_smul_apply`);
* the generators are opposite, `ξ♯ = -ξ_O`
  (`TauCeti.LeftToRightAction.rightFundamentalVectorField_apply_eq_neg`), and they differentiate
  `μ'` by the literature's rule `⟨dμ'(ξ♯), η⟩ = ⟨μ', ⁅ξ, η⁆⟩`
  (`Module.Dual.mvfderiv_orbitMap_equiv_symm_apply_rightFundamentalVectorField`);
* with neither the form nor the moment map negated, the contraction equation changes sign:
  `ι_(ξ♯) ω' = -d⟨μ', ξ⟩`, that is, `ξ♯` is the Hamiltonian vector field of `-⟨μ', ξ⟩`
  (`Module.Dual.isHamiltonianVectorField_rightCoadjointOrbitForm_rightFundamentalVectorField`);
* the KKS values on generators are unchanged, `ω'(ξ♯, η♯) = ⟨μ', ⁅ξ, η⁆⟩`
  (`Module.Dual.eval₂_rightCoadjointOrbitForm_rightFundamentalVectorField`), because both
  generators change sign.

In this convention `ξ ↦ ξ♯` is a homomorphism of Lie algebras, `[ξ♯, η♯] = ⁅ξ, η⁆♯`
(`TauCeti.mlieBracket_rightFundamentalVectorField`), whereas `ξ ↦ ξ_O` is an antihomomorphism.
In particular, the critical points of a height `f_X = ⟨μ, X⟩` are the zeros of `X♯` as well as
of `X_O`, and a moment-map statement transferred from a source using the right-action convention
changes the sign of its contraction equation, not of `ω` or of `μ`.

## Main definitions

* `Module.Dual.rightCoadjointOrbitForm ν`: the KKS form on the right space
  `LeftToRightAction G (G ⧸ G_ν)`.

## Main results

* `Module.Dual.mpullback_equiv_rightCoadjointOrbitForm`: the identity comparison preserves the KKS
  form.
* `Module.Dual.orbitMap_equiv_symm_op_smul_apply`: `μ'(y · g) = μ'(y) ∘ Ad_g`.
* `Module.Dual.mvfderiv_orbitMap_equiv_symm_apply_rightFundamentalVectorField`:
  `⟨dμ'(ξ♯), η⟩ = ⟨μ', ⁅ξ, η⁆⟩`.
* `Module.Dual.isHamiltonianVectorField_rightCoadjointOrbitForm_rightFundamentalVectorField`:
  `ι_(ξ♯) ω' = -d⟨μ', ξ⟩`.
* `Module.Dual.eval₂_rightCoadjointOrbitForm_rightFundamentalVectorField`:
  `ω'(ξ♯, η♯) = ⟨μ', ⁅ξ, η⁆⟩`.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 9.3 and 14.2 (left and right infinitesimal generators
  and the coadjoint action).
-/

public section

noncomputable section

open Function Module Manifold MulOpposite TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (ν : Module.Dual ℝ (GroupLieAlgebra I G))

/-- The **Kirillov–Kostant–Souriau form on the right space** `LeftToRightAction G (G ⧸ G_ν)`, on
which `G` acts by `y · g = g⁻¹ • y`: the KKS form `ω` carried along the identity map
`LeftToRightAction.equiv`. -/
def rightCoadjointOrbitForm :
    SmoothTwoForm
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :=
  SmoothForm.mpullback (LeftToRightAction.equiv G _).symm LeftToRightAction.contMDiff_equiv_symm
    ν.coadjointOrbitForm

/-- The form `ω'` evaluates as `ω` at the corresponding point of the orbit. -/
theorem eval₂_rightCoadjointOrbitForm
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (v w : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) y) :
    SmoothBundleForm.eval₂ ν.rightCoadjointOrbitForm y v w =
      SmoothBundleForm.eval₂ ν.coadjointOrbitForm ((LeftToRightAction.equiv G _).symm y) v w := by
  rw [rightCoadjointOrbitForm, SmoothForm.eval₂_mpullback,
    LeftToRightAction.mfderiv_equiv_symm_apply, LeftToRightAction.mfderiv_equiv_symm_apply]

/-- **The identity comparison preserves the KKS form**: pulled back along
`LeftToRightAction.equiv`, the form `ω'` is `ω`. -/
@[simp]
theorem mpullback_equiv_rightCoadjointOrbitForm :
    SmoothForm.mpullback (LeftToRightAction.equiv G _) LeftToRightAction.contMDiff_equiv
        ν.rightCoadjointOrbitForm = ν.coadjointOrbitForm := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, LeftToRightAction.mfderiv_equiv_apply,
    LeftToRightAction.mfderiv_equiv_apply]
  -- `(equiv G _).symm (equiv G _ x)` is `x` by definition, as `equiv G _` is the identity.
  exact ν.eval₂_rightCoadjointOrbitForm _ v w

/-- The KKS form on the right space is symplectic. -/
theorem isSymplectic_rightCoadjointOrbitForm : ν.rightCoadjointOrbitForm.IsSymplectic := by
  have hf : IsLocalDiffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞
      (LeftToRightAction.equiv G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)).symm := by
    simpa using (LeftToRightAction.diffeomorph _ ∞ G _).symm.isLocalDiffeomorph
  exact (hf.isSymplectic_mpullback_iff (LeftToRightAction.equiv G _).symm.surjective).2
    ν.isSymplectic_coadjointOrbitForm

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The orbit map is equivariant for the right actions**: for the right action
`y · g = g⁻¹ • y` on the orbit, `μ'(y · g) = μ'(y) ∘ Ad_g`, the right coadjoint action
`ν · g = ν ∘ Ad_g` of the literature convention. -/
theorem orbitMap_equiv_symm_op_smul_apply (g : G)
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (η : GroupLieAlgebra I G) :
    (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm (op g • y)) η =
      (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm y)
        (adjointContinuousLinearMap (I := I) g η) := by
  rw [LeftToRightAction.equiv_symm_op_smul, Representation.orbitMap_smul,
    coadjointRepresentation_apply, inv_inv]

/-- **The literature's infinitesimal coadjoint action.** Along the generator `ξ♯` of the right
action, the component `⟨μ', η⟩` of the orbit map changes at the rate `⟨μ', ⁅ξ, η⁆⟩`: the
generators `ξ♯` realize the action `⟨ξ · ν, η⟩ = ⟨ν, ⁅ξ, η⁆⟩` on the orbit. -/
theorem mvfderiv_orbitMap_equiv_symm_apply_rightFundamentalVectorField
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (ξ η : GroupLieAlgebra I G) :
    mvfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y' ↦ (coadjointRepresentation ℝ I G).orbitMap ν
          ((LeftToRightAction.equiv G _).symm y') η) y
        (rightFundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          ξ y) =
      (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm y)
        ⁅ξ, η⁆ := by
  have hμ := ν.isEquivariantMomentMap_coadjointOrbitForm.mdifferentiableAt η
    ((LeftToRightAction.equiv G _).symm y)
  rw [show (fun y' ↦ (coadjointRepresentation ℝ I G).orbitMap ν
      ((LeftToRightAction.equiv G _).symm y') η) =
      (fun x' ↦ (coadjointRepresentation ℝ I G).orbitMap ν x' η) ∘
        (LeftToRightAction.equiv G _).symm from rfl,
    mvfderiv_comp_apply _ hμ
      ((LeftToRightAction.contMDiff_equiv_symm (n := 1)).mdifferentiableAt one_ne_zero),
    LeftToRightAction.mfderiv_equiv_symm_apply,
    LeftToRightAction.rightFundamentalVectorField_apply_eq_neg, map_neg,
    mvfderiv_orbitMap_coadjointRepresentation_apply_fundamentalVectorField, ← map_neg, lie_skew]

/-- **The contraction equation in the right-action convention.** With the KKS form and the orbit
map both unchanged, the generator `ξ♯` of the right action is the Hamiltonian vector field of
`-⟨μ', ξ⟩`: `ι_(ξ♯) ω' = -d⟨μ', ξ⟩`. -/
theorem isHamiltonianVectorField_rightCoadjointOrbitForm_rightFundamentalVectorField
    (ξ : GroupLieAlgebra I G) :
    ν.rightCoadjointOrbitForm.IsHamiltonianVectorField
      (fun y ↦ -(coadjointRepresentation ℝ I G).orbitMap ν
        ((LeftToRightAction.equiv G _).symm y) ξ)
      (rightFundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ) := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun y v ↦ ?_
  have hμ := ν.isEquivariantMomentMap_coadjointOrbitForm.mdifferentiableAt ξ
    ((LeftToRightAction.equiv G _).symm y)
  rw [show (fun y' ↦ -(coadjointRepresentation ℝ I G).orbitMap ν
      ((LeftToRightAction.equiv G _).symm y') ξ) =
      -((fun x' ↦ (coadjointRepresentation ℝ I G).orbitMap ν x' ξ) ∘
        (LeftToRightAction.equiv G _).symm) from rfl,
    mvfderiv_neg, neg_apply,
    mvfderiv_comp_apply _ hμ
      ((LeftToRightAction.contMDiff_equiv_symm (n := 1)).mdifferentiableAt one_ne_zero),
    LeftToRightAction.mfderiv_equiv_symm_apply, eval₂_rightCoadjointOrbitForm,
    LeftToRightAction.rightFundamentalVectorField_apply_eq_neg]
  have hω (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
      (w : TangentSpace
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) :
      SmoothBundleForm.eval₂ ν.coadjointOrbitForm x (fundamentalVectorField _ ξ x) w =
        mvfderiv _ (fun x' ↦ (coadjointRepresentation ℝ I G).orbitMap ν x' ξ) x w := by
    simpa only [InfinitesimalAction.fundamental_apply] using
      ν.isEquivariantMomentMap_coadjointOrbitForm.eval₂_apply ξ x w
  -- `v` is a tangent vector at `y`, which is `(equiv G _).symm y` by definition.
  exact (SmoothBundleForm.eval₂_neg_left _ _ _ _).trans
    (congrArg Neg.neg (hω ((LeftToRightAction.equiv G _).symm y) v))

/-- **The KKS values on generators are convention independent.** The form `ω'` pairs the
generators `ξ♯` and `η♯` of the right action to `⟨μ', ⁅ξ, η⁆⟩`, as `ω` pairs `ξ_O` and `η_O`. -/
theorem eval₂_rightCoadjointOrbitForm_rightFundamentalVectorField
    (y : LeftToRightAction G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν))
    (ξ η : GroupLieAlgebra I G) :
    SmoothBundleForm.eval₂ ν.rightCoadjointOrbitForm y
        (rightFundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ y)
        (rightFundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) η y) =
      (coadjointRepresentation ℝ I G).orbitMap ν ((LeftToRightAction.equiv G _).symm y)
        ⁅ξ, η⁆ := by
  rw [eval₂_rightCoadjointOrbitForm, LeftToRightAction.rightFundamentalVectorField_apply_eq_neg,
    LeftToRightAction.rightFundamentalVectorField_apply_eq_neg, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_neg_right, neg_neg,
    eval₂_coadjointOrbitForm_fundamentalVectorField]

end Module.Dual
