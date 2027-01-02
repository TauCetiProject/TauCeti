/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Action
public import TauCeti.Geometry.Symplectic.Groupoid.Action
public import TauCeti.Geometry.Symplectic.Groupoid.Cotangent
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Hamiltonian actions as actions of the cotangent groupoid

Let a Lie group `G`, with Lie algebra `𝔤`, act smoothly on a manifold `P` carrying a two-form `σ`
preserved by every element of `G`, with an equivariant moment map `μ : P → 𝔤*`,
`d⟨μ, ξ⟩ = ι_{ξ_P} σ` and `μ (g • x) = Ad*_g (μ x)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This file shows that such a Hamiltonian
`G`-space is a symplectic space for the cotangent groupoid `T*G ⇉ 𝔤*`, the action groupoid
`G ⋉ 𝔤*` of the coadjoint action with the canonical symplectic form of `T*G`
(`TauCeti.CotangentGroupoid.symplecticForm`).

**The action map.** In the left trivialization `T*G ≅ G × 𝔤*` the canonical symplectic form is
`-d⟨a, θ⟩`, for the left Maurer–Cartan form `θ` (`TauCeti.CotangentBundle.leftTrivialization`).
The action map `A : G × P → P`, `(g, x) ↦ g • x`, satisfies

`A^* σ = (id × μ)^* (-d⟨a, θ⟩) + pr_P^* σ`

(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_eq_mpullback_prodMap_add`). At
`(g, x)` the differential of `A` sends `(v, u)` to `g_* (ξ_P(x) + u)` with `ξ = θ_g v`
(`TauCeti.mfderiv_smul_apply`), so by invariance of `σ` the left side pairs `(v, u)` with
`(w, u')` to `σ(ξ_P + u, η_P + u')`, `η = θ_g w`. The moment equation turns the cross terms into
`dμ(u')(ξ) - dμ(u)(η)`, and infinitesimal equivariance `σ(ξ_P, η_P) = μ(x) ⁅ξ, η⁆`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`) gives the Kirillov term
of `-d⟨μ, θ⟩`.

**The groupoid action.** The moment map, read in the coadjoint module, is an equivariant map
`P →[G] 𝔤*` (`TauCeti.CotangentGroupoid.momentHom`), so the action groupoid `G ⋉ 𝔤*` acts on it
(`TauCeti.GroupoidAction.instActionCategory`): the arrow `(g, μ(x))` sends `x` to `g • x`, and
this action is smooth (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`). Its
anchor fibre over a covector `c` (`TauCeti.CotangentGroupoid.objOf`) is the level `μ⁻¹(c)`
(`TauCeti.CotangentGroupoid.anchor_eq_objOf_iff`). The
action domain `{(a, x) | s(a) = μ(x)}` is diffeomorphic to `G × P` by `(a, x) ↦ (label a, x)`
(`TauCeti.GroupoidAction.actionDomainEquiv`, `TauCeti.ActionGroupoid.contMDiff_actionDomainEquiv`),
under which the action map becomes `A`, the projection to the arrows becomes `id × μ` read in
the left trivialization, and the projection to `P` becomes `pr_P`. So the identity above is the
multiplicativity `act^* σ = pr_Γ^* Ω + pr_P^* σ` of `σ` for the action
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMultiplicativeAction`), and a symplectic form
makes it a symplectic groupoid action
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`). In particular its
graph is a Lagrangian embedding of the action domain into `T*G × P × P` with the form
`Ω ⊕ σ ⊕ (-σ)` (`TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction.isLagrangianEmbedding_graph`).
Neither connectedness of `G` nor compactness is used.

**The converse.** Let `T*G ⇉ 𝔤*` act smoothly on `P` along an anchor `p`, with momentum map
`μ : P → 𝔤*` (`TauCeti.CotangentGroupoid.momentumMap`). Then `G` acts smoothly on `P`, `g • x` being
the result of acting on `x` by the arrow `(g, μ(x))` (`TauCeti.GroupoidAction.toMulAction`,
`TauCeti.ActionGroupoid.contMDiffSMul_toMulAction`), and `μ` is equivariant
(`TauCeti.CotangentGroupoid.momentumMap_smul_of_act_eq_smul`). A two-form `σ` on `P` is
multiplicative for the action of `T*G` exactly when `A^* σ = (id × μ)^* (-d⟨a, θ⟩) + pr_P^* σ` on
`G × P`. On two vectors tangent to `{g} × P` this identity says that `g` preserves `σ`
(`TauCeti.SmoothTwoForm.mpullback_const_smul_eq_of_mpullback_smul_eq`), and at `(1, x)`, on a vector
tangent to `G × {x}` and one tangent to `{1} × P`, it is the equation `ι_{ξ_P} σ = d⟨μ, ξ⟩`
(`TauCeti.SmoothTwoForm.isMomentMap_of_mpullback_smul_eq`). So the symplectic actions of `T*G` are
the Hamiltonian actions of `G` with an equivariant momentum map
(`TauCeti.CotangentGroupoid.isSymplecticGroupoidAction_iff_toMulAction`), for every Lie group `G`,
connected or not.

For the action of `T*G` on itself by left multiplication, along the target map, the recovered action
of `G` is the cotangent lift of left multiplication, with its momentum map
(`TauCeti.CotangentGroupoid.arrowDiffeomorph_toMulAction_smul`,
`TauCeti.CotangentGroupoid.momentumMap_totalRight`).

## Main definitions

* `TauCeti.CotangentGroupoid.momentHom`: an equivariant moment map as an equivariant map to the
  coadjoint module, the anchor of the cotangent groupoid action.
* `TauCeti.CotangentGroupoid.objOf`: a covector `c ∈ 𝔤*` as an object of the cotangent groupoid.
* `TauCeti.CotangentGroupoid.momentumMap`: the momentum map `P → 𝔤*` of an anchor of a cotangent
  groupoid action.

## Main results

* `TauCeti.CotangentGroupoid.anchor_eq_objOf_iff`: the fibre of the anchor over `c` is the level
  `μ⁻¹(c)`; `TauCeti.CotangentGroupoid.eq_objOf_iff` is the same for the momentum map of any anchor.
* `TauCeti.CotangentGroupoid.momentumMap_momentHom`,
  `TauCeti.CotangentGroupoid.objEquiv_momentHom_momentumMap`: equivariant maps `μ : P → 𝔤*` and
  equivariant anchors determine each other.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_eq_mpullback_prodMap_add`: the action
  map pulls `σ` back to `(id × μ)^* (-d⟨a, θ⟩) + pr_P^* σ`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`: the cotangent groupoid acts
  smoothly along the moment map.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMultiplicativeAction`: `σ` is multiplicative for
  this action.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`: a Hamiltonian
  `G`-space is a symplectic `T*G`-space.
* `TauCeti.CotangentGroupoid.isMultiplicativeAction_iff`,
  `TauCeti.CotangentGroupoid.isSymplecticGroupoidAction_iff`: an action of the cotangent groupoid is
  multiplicative, respectively symplectic, exactly when the action of `G` preserves the form, which
  is symplectic in the second case, and the anchor is an equivariant momentum map.
* `TauCeti.CotangentGroupoid.isSymplecticGroupoidAction_iff_toMulAction`: the same criterion for the
  action of `G` recovered from an arbitrary smooth action of the cotangent groupoid.
* `TauCeti.CotangentGroupoid.isMultiplicativeAction_momentHom_iff`,
  `TauCeti.CotangentGroupoid.isSymplecticGroupoidAction_momentHom_iff`: the same two criteria for a
  given action of `G` and a given equivariant map `μ`, along which the cotangent groupoid acts.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40 and Proposition 14.45.
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [MulAction G P] {μ : P → Module.Dual ℝ (GroupLieAlgebra I G)}

namespace CotangentGroupoid

variable (μ) in
/-- A coadjoint-equivariant map `μ : P → 𝔤*`, read in the coadjoint module `𝔤*` on which `G`
acts by `Ad*`, as an equivariant map. For a moment map this is the anchor along which the
cotangent groupoid `T*G ⇉ 𝔤*` acts. -/
def momentHom (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    P →[G] CoadjointModule I G where
  toFun x := CoadjointModule.of (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ)
  map_smul' g x := by
    apply CoadjointModule.of.symm.injective
    ext X
    -- Both sides are `μ x (Ad_{g⁻¹} X)`.
    rw [id_eq, CoadjointModule.of_symm_smul_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    -- `LinearMap.toContinuousLinearMap (μ x)` typechecks only after unfolding
    -- `Module.Dual ℝ 𝔤` to `E →ₗ[ℝ] ℝ`, which `rw` and `simp` do not do, so the steps through
    -- `toContinuousLinearMap_dual_apply` are chained as terms, unified at default transparency.
    exact (toContinuousLinearMap_dual_apply (μ (g • x)) X).trans
      ((congrArg (· X) (hμ g x)).trans ((coadjointRepresentation_apply g (μ x) X).trans
        (toContinuousLinearMap_dual_apply (μ x) _).symm))

@[simp]
theorem momentHom_apply
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) (x : P) :
    momentHom μ hμ x = CoadjointModule.of (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ) :=
  (rfl)

variable (I G) in
/-- A covector `c ∈ 𝔤*`, as an object of the cotangent groupoid `T*G ⇉ 𝔤*`, the action groupoid
of the coadjoint action on the coadjoint module. -/
abbrev objOf (c : Module.Dual ℝ (GroupLieAlgebra I G)) : ActionCategory G (CoadjointModule I G) :=
  ActionCategory.objEquiv G (CoadjointModule I G)
    (CoadjointModule.of (LinearMap.toContinuousLinearMap c : E →L[ℝ] ℝ))

/-- Distinct covectors are distinct objects of the cotangent groupoid. -/
theorem objOf_injective : Function.Injective (objOf I G) := fun _ _ h ↦
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).injective
    (CoadjointModule.of.injective ((ActionCategory.objEquiv G (CoadjointModule I G)).injective h))

/-- The **momentum map of an anchor** `p : P → 𝔤*` into the objects of the cotangent groupoid: the
covector `p x`, read as a linear form on the Lie algebra. -/
def momentumMap {P : Type*} (p : P → ActionCategory G (CoadjointModule I G)) (x : P) :
    Module.Dual ℝ (GroupLieAlgebra I G) :=
  ((CoadjointModule.of.symm (p x).back : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem momentumMap_apply {P : Type*} (p : P → ActionCategory G (CoadjointModule I G)) (x : P)
    (X : GroupLieAlgebra I G) :
    momentumMap p x X = CoadjointModule.of.symm (p x).back X :=
  (rfl)

/-- The momentum map of an anchor, read in the continuous dual, is the covector of the anchor. -/
@[simp]
theorem toContinuousLinearMap_momentumMap {P : Type*}
    (p : P → ActionCategory G (CoadjointModule I G)) (x : P) :
    (LinearMap.toContinuousLinearMap (momentumMap p x) : E →L[ℝ] ℝ) =
      CoadjointModule.of.symm (p x).back :=
  ContinuousLinearMap.ext fun X ↦ toContinuousLinearMap_dual_apply (momentumMap p x) X

/-- The object of the momentum map of an anchor is the anchor. -/
theorem objOf_momentumMap {P : Type*} (p : P → ActionCategory G (CoadjointModule I G)) (x : P) :
    objOf I G (momentumMap p x) = p x :=
  (congrArg (ActionCategory.objEquiv G (CoadjointModule I G))
    ((congrArg CoadjointModule.of (toContinuousLinearMap_momentumMap p x)).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _))).trans (ActionCategory.back_coe _)

/-- **The fibres of an anchor are the levels of its momentum map.** A point lies over the object
`c` of the cotangent groupoid exactly when its momentum is `c`. -/
theorem eq_objOf_iff {P : Type*} {p : P → ActionCategory G (CoadjointModule I G)} {x : P}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} : p x = objOf I G c ↔ momentumMap p x = c := by
  rw [← objOf_injective.eq_iff, objOf_momentumMap]

/-- The momentum map of the anchor `TauCeti.CotangentGroupoid.momentHom` of `μ` is `μ`. -/
theorem momentumMap_momentHom
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    momentumMap (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x)) =
      μ := by
  funext x
  refine LinearMap.ext fun X ↦ (momentumMap_apply _ x X).trans ?_
  rw [momentHom_apply]
  -- The point of the object of a covector is that covector.
  exact (congrArg (fun a : CoadjointModule I G ↦ CoadjointModule.of.symm a X)
    (ActionCategory.coe_back _)).trans ((congrArg (fun φ : E →L[ℝ] ℝ ↦ φ X)
      (ContinuousLinearEquiv.symm_apply_apply _ _)).trans
        (toContinuousLinearMap_dual_apply (μ x) X))

/-- The anchor of the momentum map of `p` is `p`, when this momentum map is equivariant. -/
theorem objEquiv_momentHom_momentumMap (p : P → ActionCategory G (CoadjointModule I G))
    (h : ∀ (g : G) (x : P),
      momentumMap p (g • x) = coadjointRepresentation ℝ I G g (momentumMap p x)) (x : P) :
    ActionCategory.objEquiv G (CoadjointModule I G) (momentHom (momentumMap p) h x) = p x :=
  (congrArg (ActionCategory.objEquiv G (CoadjointModule I G)) (momentHom_apply h x)).trans
    (objOf_momentumMap p x)

/-- **The fibres of the anchor are the levels of the moment map.** A point lies over the object
`c` of the cotangent groupoid exactly when its moment is `c`. -/
theorem anchor_eq_objOf_iff
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {x : P}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} :
    ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x) = objOf I G c ↔ μ x = c :=
  (eq_objOf_iff (x := x)
    (p := fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x))).trans
      (by rw [momentumMap_momentHom])

omit [FiniteDimensional ℝ E] in
/-- When the arrows of the cotangent groupoid act on `p` through their labels, for an action of `G`
on `P`, the momentum map of `p` is equivariant for the coadjoint action. -/
theorem momentumMap_smul_of_act_eq_smul {p : P → ActionCategory G (CoadjointModule I G)}
    [GroupoidAction (ActionCategory G (CoadjointModule I G)) p]
    (hact : ∀ (a : Quiver.Total (ActionCategory G (CoadjointModule I G))) (x : P)
      (h : a.left = p x), GroupoidAction.act a x h = a.hom.hom • x) (g : G) (x : P) :
    momentumMap p (g • x) = coadjointRepresentation ℝ I G g (momentumMap p x) :=
  (congrArg (fun a : CoadjointModule I G ↦ ((CoadjointModule.of.symm a : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ))
    (GroupoidAction.back_smul_of_act_eq_smul hact g x)).trans
      (CoadjointModule.coe_of_symm_smul g (p x).back)

/-! ### The cotangent lift -/

omit [FiniteDimensional ℝ E] in
/-- For the action of the cotangent groupoid on itself by left multiplication, along its target
map, the momentum map is that of the cotangent lift of left multiplication of `G`. -/
theorem momentumMap_totalRight (f : Quiver.Total (ActionCategory G (CoadjointModule I G))) :
    momentumMap Quiver.Total.right f = CotangentBundle.momentMap I G (arrowDiffeomorph I G f) :=
  (momentMap_arrowDiffeomorph f).symm

omit [FiniteDimensional ℝ E] in
/-- The action of `G` underlying the action of the cotangent groupoid on itself by left
multiplication is the cotangent lift of left multiplication of `G`. -/
theorem arrowDiffeomorph_toMulAction_smul (g : G)
    (f : Quiver.Total (ActionCategory G (CoadjointModule I G))) :
    letI := GroupoidAction.toMulAction
      (Quiver.Total.right : Quiver.Total (ActionCategory G (CoadjointModule I G)) → _)
    arrowDiffeomorph I G (g • f) = g • arrowDiffeomorph I G f := by
  refine (congrArg (arrowDiffeomorph I G) ((GroupoidAction.toMulAction_smul _ g f).trans
    (GroupoidAction.act_totalRight _ _ _))).trans ?_
  rw [arrowDiffeomorph_comp, ActionCategory.totalEquiv_symm_apply_hom_hom,
    CotangentBundle.leftTrivialization_mul, ← arrowDiffeomorph_apply]

end CotangentGroupoid

variable {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P}

omit [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P] in
/-- A smooth coadjoint-equivariant map, read as an equivariant map to the coadjoint module `𝔤*`, is
smooth. With `TauCeti.ActionGroupoid.isLieGroupoidAction` this gives the smooth action of the
cotangent groupoid along it. -/
theorem CotangentGroupoid.contMDiff_momentHom
    (hμ : ContMDiff IP 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
    (hG : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    ContMDiff IP 𝓘(ℝ, CoadjointModule I G) ∞ (CotangentGroupoid.momentHom μ hG) :=
  CoadjointModule.of.contDiff.contMDiff.comp hμ

omit [MulAction G P] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P] in
/-- The momentum map of a smooth anchor, read in the continuous dual, is smooth. -/
theorem CotangentGroupoid.contMDiff_toContinuousLinearMap_momentumMap
    {p : P → ActionCategory G (CoadjointModule I G)}
    (hp : ContMDiff IP 𝓘(ℝ, CoadjointModule I G) ∞ p) :
    ContMDiff IP 𝓘(ℝ, E →L[ℝ] ℝ) ∞ fun x ↦
      (LinearMap.toContinuousLinearMap (CotangentGroupoid.momentumMap p x) : E →L[ℝ] ℝ) :=
  (CoadjointModule.of.symm.contDiff.contMDiff.comp
    ((ActionGroupoid.contMDiff_objects_iff 𝓘(ℝ, CoadjointModule I G) ∞).1 hp)).congr
      (CotangentGroupoid.toContinuousLinearMap_momentumMap p)

namespace SmoothTwoForm

/-! ### The action map -/

omit [FiniteDimensional ℝ E] [IsManifold IP ∞ P] in
/-- The differential of the action map at `(g, x)` sends the vector with components `ξ = θ_g v` in
the left trivialization and `u` along `P` to `g_* (ξ_P(x) + u)`. -/
private theorem mfderiv_smul_apply_eq_mfderiv_add (g : G) (x : P)
    (v : TangentSpace (I.prod IP) (g, x)) (ξ : GroupLieAlgebra I G) (u : TangentSpace IP x)
    (hξ : mfderiv I I (g⁻¹ * ·) g v.1 = ξ) (hu : v.2 = u) :
    mfderiv (I.prod IP) IP (fun q : G × P ↦ q.1 • q.2) (g, x) v =
      mfderiv IP IP (fun y : P ↦ g • y) x (fundamentalVectorField IP ξ x + u) := by
  subst hξ hu
  -- `map_add` is applied as a term, since rewriting with it fails its motive check.
  exact (mfderiv_smul_apply (I := I) (I' := IP) g x v).trans (map_add _ _ _).symm

omit [MulAction G P] [ContMDiffSMul I IP ∞ G P] in
/-- The form `(id × μ)^* ω + pr_P^* σ` on `G × P`, for the canonical symplectic form `ω` of `T*G`
in the left trivialization, on tangent vectors at `(g, x)` with components `(ξ, u)` and
`(η, u')`. -/
private theorem eval₂_mpullback_prodMap_add
    (hμ : ContMDiff IP 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
    (g : G) (x : P) (v w : TangentSpace (I.prod IP) (g, x)) (ξ η : GroupLieAlgebra I G)
    (u u' : TangentSpace IP x) (hξ : mfderiv I I (g⁻¹ * ·) g v.1 = ξ)
    (hη : mfderiv I I (g⁻¹ * ·) g w.1 = η) (hu : v.2 = u) (hu' : w.2 = u') :
    (SmoothForm.mpullback
        (Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
        (contMDiff_id.prodMap hμ)
        (SmoothForm.mpullback (CotangentBundle.leftTrivialization I G)
          (CotangentBundle.leftTrivialization I G).contMDiff
          (CotangentBundle.symplecticForm I G)) +
      SmoothForm.mpullback Prod.snd contMDiff_snd σ).eval₂ (g, x) v w =
        mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x u' ξ -
          mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x u η +
          μ x ⁅ξ, η⁆ + σ.eval₂ x u u' := by
  subst hξ hη hu hu'
  have hk (ξ η : GroupLieAlgebra I G) : Module.Dual.kirillovForm (L := GroupLieAlgebra I G)
      ((LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ξ η = μ x ⁅ξ, η⁆ :=
    -- The middle step is `ContinuousLinearMap.coe_coe`, which holds by `rfl`: the linear map
    -- underlying a continuous linear map has the same values. It is left to unification, since
    -- `rw [Module.Dual.kirillovForm_apply]` cannot see `Module.Dual ℝ 𝔤` as `E →ₗ[ℝ] ℝ`.
    (Module.Dual.kirillovForm_apply _ ξ η).trans (toContinuousLinearMap_dual_apply (μ x) _)
  rw [SmoothBundleForm.eval₂_add,
    CotangentBundle.eval₂_mpullback_prodMap_leftTrivialization_symplecticForm hμ,
    SmoothForm.eval₂_mpullback_snd, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  linear_combination hk (mfderiv I I (g⁻¹ * ·) g v.1) (mfderiv I I (g⁻¹ * ·) g w.1)

/-- **The pullback identity of the action map, pointwise.** The identity
`A^* σ = (id × μ)^* ω + pr_P^* σ` of two-forms on `G × P`, for the action map `A (g, x) = g • x`
and the canonical symplectic form `ω` of `T*G` in the left trivialization, evaluated on the tangent
vectors `(g ξ, u)` and `(g η, u')` at `(g, x)`. -/
private theorem mpullback_smul_eq_iff_forall_eval₂
    (hμ : ContMDiff IP 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ)) :
    SmoothForm.mpullback (fun q : G × P ↦ q.1 • q.2)
        (ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)) σ =
      SmoothForm.mpullback
          (Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
          (contMDiff_id.prodMap hμ)
          (SmoothForm.mpullback (CotangentBundle.leftTrivialization I G)
            (CotangentBundle.leftTrivialization I G).contMDiff
            (CotangentBundle.symplecticForm I G)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd σ ↔
      ∀ (g : G) (x : P) (ξ η : GroupLieAlgebra I G) (u u' : TangentSpace IP x),
        σ.eval₂ (g • x)
            (mfderiv IP IP (fun y : P ↦ g • y) x (fundamentalVectorField IP ξ x + u))
            (mfderiv IP IP (fun y : P ↦ g • y) x (fundamentalVectorField IP η x + u')) =
          mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x u' ξ -
            mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x u η +
            μ x ⁅ξ, η⁆ + σ.eval₂ x u u' := by
  -- The left side on tangent vectors with components `(ξ, u)` and `(η, u')`.
  have hl (g : G) (x : P) (v w : TangentSpace (I.prod IP) (g, x)) (ξ η : GroupLieAlgebra I G)
      (u u' : TangentSpace IP x) (hξ : mfderiv I I (g⁻¹ * ·) g v.1 = ξ)
      (hη : mfderiv I I (g⁻¹ * ·) g w.1 = η) (hu : v.2 = u) (hu' : w.2 = u') :=
    (SmoothForm.eval₂_mpullback (fun q : G × P ↦ q.1 • q.2)
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)) σ (g, x) v w).trans
      (congrArg₂ (σ.eval₂ (g • x)) (mfderiv_smul_apply_eq_mfderiv_add g x v ξ u hξ hu)
        (mfderiv_smul_apply_eq_mfderiv_add g x w η u' hη hu'))
  rw [SmoothBundleForm.ext_eval₂_iff]
  refine ⟨fun h g x ξ η u u' ↦ ?_, ?_⟩
  · -- The left-invariant fields at `g` realize every pair of Lie algebra components.
    have hξ := mfderiv_inv_mul_mulInvariantVectorField ξ g
    have hη := mfderiv_inv_mul_mulInvariantVectorField η g
    exact (hl g x (mulInvariantVectorField ξ g, u) (mulInvariantVectorField η g, u')
      ξ η u u' hξ hη rfl rfl).symm.trans ((h (g, x) _ _).trans
        (eval₂_mpullback_prodMap_add hμ g x _ _ ξ η u u' hξ hη rfl rfl))
  · rintro h ⟨g, x⟩ v w
    exact (hl g x v w _ _ _ _ rfl rfl rfl rfl).trans ((h g x _ _ _ _).trans
      (eval₂_mpullback_prodMap_add hμ g x v w _ _ _ _ rfl rfl rfl rfl).symm)

/-- **The action map of a Hamiltonian `G`-space.** For an equivariant moment map `μ` of an action
preserving `σ`, the action map `(g, x) ↦ g • x` pulls `σ` back to `(id × μ)^* ω + pr_P^* σ`,
where `ω` is the canonical symplectic form of `T*G` read in the left trivialization `G × 𝔤*`.
Explicitly, `σ(d(g • x)(v, u), d(g • x)(w, u'))` is
`dμ(u')(θ v) - dμ(u)(θ w) + μ(x) ⁅θ v, θ w⁆ + σ(u, u')` for `θ = d(L_{g⁻¹})_g`. -/
theorem IsEquivariantMomentMap.mpullback_smul_eq_mpullback_prodMap_add [CompleteSpace EP]
    (h : σ.IsEquivariantMomentMap μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    SmoothForm.mpullback (fun q : G × P ↦ q.1 • q.2)
        (ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)) σ =
      SmoothForm.mpullback
          (Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
          (contMDiff_id.prodMap h.toIsMomentMap.contMDiff_toContinuousLinearMap)
          (SmoothForm.mpullback (CotangentBundle.leftTrivialization I G)
            (CotangentBundle.leftTrivialization I G).contMDiff
            (CotangentBundle.symplecticForm I G)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
  refine (mpullback_smul_eq_iff_forall_eval₂ h.toIsMomentMap.contMDiff_toContinuousLinearMap).2
    fun g x ξ η u u' ↦ ?_
  have hdμ (w : TangentSpace IP x) (Z : GroupLieAlgebra I G) :
      mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x w Z =
        h.toIsMomentMap.differential x w Z :=
    -- As in `CotangentGroupoid.momentHom`, `rw` cannot pass `toContinuousLinearMap_dual_apply`
    -- through the `Module.Dual ℝ 𝔤` versus `E →ₗ[ℝ] ℝ` mismatch, so the steps are chained as terms.
    (congrArg (fun φ : E →L[ℝ] ℝ ↦ φ Z)
      (h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply x w)).trans
      (toContinuousLinearMap_dual_apply (h.toIsMomentMap.differential x w) Z)
  -- The pointwise shifting identity evaluates `σ` through the equation `ι_{ξ_P} σ = d⟨μ, ξ⟩` of the
  -- momentum map and infinitesimal equivariance.
  linear_combination h.toIsMomentMap.eval₂_mfderiv_smul_add_fundamentalVectorField (hG g)
    (h.momentCocycle_eq_zero x) ξ η u u' - hdμ u' ξ + hdμ u η

section Converse

variable (hμ : ContMDiff IP 𝓘(ℝ, E →L[ℝ] ℝ) ∞
    fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
  (h : SmoothForm.mpullback (fun q : G × P ↦ q.1 • q.2)
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)) σ =
    SmoothForm.mpullback
        (Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
        (contMDiff_id.prodMap hμ)
        (SmoothForm.mpullback (CotangentBundle.leftTrivialization I G)
          (CotangentBundle.leftTrivialization I G).contMDiff
          (CotangentBundle.symplecticForm I G)) +
      SmoothForm.mpullback Prod.snd contMDiff_snd σ)

include h

/-- **Invariance from the action map.** If the action map `(g, x) ↦ g • x` pulls `σ` back to
`(id × μ)^* ω + pr_P^* σ`, for the canonical symplectic form `ω` of `T*G` in the left
trivialization, then every element of `G` preserves `σ`. The group need not be connected. -/
theorem mpullback_const_smul_eq_of_mpullback_smul_eq (g : G) :
    SmoothForm.mpullback (fun x : P ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := by
  refine SmoothBundleForm.ext_eval₂ fun x u u' ↦ ?_
  -- Evaluate the identity at `(g, x)` on the vectors `(0, u)` and `(0, u')`.
  have key := (mpullback_smul_eq_iff_forall_eval₂ hμ).1 h g x 0 0 u u'
  have h0 (φ : E →L[ℝ] ℝ) : φ (0 : GroupLieAlgebra I G) = 0 := φ.map_zero
  rw [SmoothForm.eval₂_mpullback]
  simpa only [fundamentalVectorField_zero, Pi.zero_apply, zero_add, map_zero, lie_self,
    sub_self, h0] using key

/-- **The momentum map from the action map.** If the action map `(g, x) ↦ g • x` pulls `σ` back
to `(id × μ)^* ω + pr_P^* σ`, for the canonical symplectic form `ω` of `T*G` in the left
trivialization, then `μ` is a momentum map of the action: `d⟨μ, ξ⟩ = ι_{ξ_P} σ`. -/
theorem isMomentMap_of_mpullback_smul_eq [CompleteSpace EP] :
    σ.IsMomentMap (InfinitesimalAction.fundamental I G IP P) μ where
  contMDiff Z := (hμ.clm_apply contMDiff_const).congr fun x ↦
    (toContinuousLinearMap_dual_apply (μ x) Z).symm
  isHamiltonianVectorField Z := isHamiltonianVectorField_iff.2 fun x u ↦ by
    -- Evaluate the identity at `(1, x)` on the vectors `(Z, 0)` and `(0, u)`.
    have key := (mpullback_smul_eq_iff_forall_eval₂ hμ).1 h 1 x Z 0 0 u
    rw [← SmoothForm.eval₂_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) (1 : G)),
      mpullback_const_smul_eq_of_mpullback_smul_eq hμ h 1] at key
    have h0 (φ : E →L[ℝ] ℝ) : φ (0 : GroupLieAlgebra I G) = 0 := φ.map_zero
    have hZ : (⁅Z, 0⁆ : GroupLieAlgebra I G) = 0 := lie_zero Z
    simp only [fundamentalVectorField_zero, Pi.zero_apply, zero_add, add_zero, map_zero, hZ, h0,
      SmoothBundleForm.eval₂_zero_left, sub_zero] at key
    have hfun : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ) Z) = fun y ↦ μ y Z :=
      funext fun y ↦ toContinuousLinearMap_dual_apply (μ y) Z
    rw [InfinitesimalAction.fundamental_apply]
    exact key.trans ((mvfderiv_clm_apply_const ((hμ x).mdifferentiableAt (by simp)) Z u).symm.trans
      (congrArg (fun f : P → ℝ ↦ mvfderiv IP f x u) hfun))

end Converse

end SmoothTwoForm

/-! ### Actions of the cotangent groupoid -/

section Groupoid

variable [I.Boundaryless] [SecondCountableTopology G] [FiniteDimensional ℝ EP] [IP.Boundaryless]

namespace CotangentGroupoid

variable {p : P → ActionCategory G (CoadjointModule I G)}
  [GroupoidAction (ActionCategory G (CoadjointModule I G)) p]
  [IsLieGroupoidAction 𝓘(ℝ, CoadjointModule I G) (I.prod 𝓘(ℝ, CoadjointModule I G)) IP p]

/-- **Multiplicative forms for the cotangent groupoid.** Let the cotangent groupoid `T*G ⇉ 𝔤*`
act smoothly on `P` along `p`, every arrow acting through its label for a smooth action of `G` on
`P`. A two-form `σ` on `P` is multiplicative for the action of `T*G` and its canonical symplectic
form exactly when `G` preserves `σ` and the anchor `p` is an equivariant momentum map of the action
of `G`. The group need not be connected. -/
theorem isMultiplicativeAction_iff
    (hact : ∀ (a : Quiver.Total (ActionCategory G (CoadjointModule I G))) (x : P)
      (h : a.left = p x), GroupoidAction.act a x h = a.hom.hom • x) :
    σ.IsMultiplicativeAction (symplecticForm I G) 𝓘(ℝ, CoadjointModule I G) p ↔
      σ.IsEquivariantMomentMap (momentumMap p) ∧
        ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := by
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := 𝓘(ℝ, CoadjointModule I G))
    (J := I.prod 𝓘(ℝ, CoadjointModule I G)) (K := IP) (p := p)
  have hμ := contMDiff_toContinuousLinearMap_momentumMap hp
  -- Read in the left trivialization of `T*G`, the arrow `(g, p x)` is `(g, μ x)`.
  have harrow : arrowDiffeomorph I G ∘ (fun q : G × P ↦
      (ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G
        (CoadjointModule I G)).symm (q.1, (p q.2).back)) =
      CotangentBundle.leftTrivialization I G ∘ Prod.map id fun x ↦
        (LinearMap.toContinuousLinearMap (momentumMap p x) : E →L[ℝ] ℝ) := by
    funext q
    have hback (b : CoadjointModule I G) :
        (ActionCategory.objEquiv G (CoadjointModule I G) b).back = b :=
      ActionCategory.coe_back b
    simp only [Function.comp_apply, arrowDiffeomorph_apply,
      ActionGroupoid.arrowDiffeomorph_symm_apply_hom_hom,
      ActionGroupoid.arrowDiffeomorph_symm_apply_left, hback, Prod.map_apply', id_eq,
      toContinuousLinearMap_momentumMap]
  rw [SmoothTwoForm.isMultiplicativeAction_iff_mpullback_smul hact, symplecticForm_def,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _
      ((CotangentBundle.leftTrivialization I G).contMDiff.comp (contMDiff_id.prodMap hμ)) harrow,
    ← SmoothForm.mpullback_mpullback _ (CotangentBundle.leftTrivialization I G)
      (contMDiff_id.prodMap hμ) (CotangentBundle.leftTrivialization I G).contMDiff]
  refine ⟨fun h ↦ ⟨⟨SmoothTwoForm.isMomentMap_of_mpullback_smul_eq hμ h,
    momentumMap_smul_of_act_eq_smul hact⟩,
    SmoothTwoForm.mpullback_const_smul_eq_of_mpullback_smul_eq hμ h⟩, fun h ↦ ?_⟩
  exact h.1.mpullback_smul_eq_mpullback_prodMap_add h.2

/-- **Symplectic actions of the cotangent groupoid are Hamiltonian actions.** Let the cotangent
groupoid `T*G ⇉ 𝔤*` act smoothly on `P` along `p`, every arrow acting through its label for a
smooth action of `G` on `P`. The action of `T*G` on `(P, σ)` is symplectic exactly when `σ` is
symplectic, `G` preserves `σ` and the anchor `p` is an equivariant momentum map of the action
of `G`. -/
theorem isSymplecticGroupoidAction_iff
    (hact : ∀ (a : Quiver.Total (ActionCategory G (CoadjointModule I G))) (x : P)
      (h : a.left = p x), GroupoidAction.act a x h = a.hom.hom • x) :
    (symplecticForm I G).IsSymplecticGroupoidAction σ 𝓘(ℝ, CoadjointModule I G) p ↔
      σ.IsSymplectic ∧ σ.IsEquivariantMomentMap (momentumMap p) ∧
        ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ :=
  ⟨fun h ↦ ⟨h.isSymplectic, (isMultiplicativeAction_iff hact).1 h.isMultiplicativeAction⟩,
    fun h ↦ ⟨isSymplecticGroupoid_symplecticForm, h.1, (isMultiplicativeAction_iff hact).2 h.2⟩⟩

omit [MulAction G P] [ContMDiffSMul I IP ∞ G P] in
variable (p) in
/-- **The Hamiltonian action of a symplectic `T*G`-action.** A smooth action of the cotangent
groupoid `T*G ⇉ 𝔤*` on `(P, σ)` along `p` is symplectic exactly when `σ` is symplectic and the
action of `G` on `P` in which `g • x` is the result of acting on `x` by the arrow `(g, p x)`
preserves `σ` and has `p` as an equivariant momentum map. -/
theorem isSymplecticGroupoidAction_iff_toMulAction :
    letI := GroupoidAction.toMulAction p
    haveI : ContMDiffSMul I IP ∞ G P :=
      ActionGroupoid.contMDiffSMul_toMulAction I 𝓘(ℝ, CoadjointModule I G) p
    (symplecticForm I G).IsSymplecticGroupoidAction σ 𝓘(ℝ, CoadjointModule I G) p ↔
      σ.IsSymplectic ∧ σ.IsEquivariantMomentMap (momentumMap p) ∧
        ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ :=
  letI := GroupoidAction.toMulAction p
  haveI : ContMDiffSMul I IP ∞ G P :=
    ActionGroupoid.contMDiffSMul_toMulAction I 𝓘(ℝ, CoadjointModule I G) p
  isSymplecticGroupoidAction_iff GroupoidAction.act_eq_toMulAction_smul

/-- **Multiplicative forms along an equivariant map.** Let `G` act smoothly on `P` and let
`μ : P → 𝔤*` be a coadjoint-equivariant map along which the cotangent groupoid acts smoothly, the
arrow `(g, μ(x))` sending `x` to `g • x`. A two-form `σ` on `P` is multiplicative for this action
exactly when `G` preserves `σ` and `μ` is a momentum map. -/
theorem isMultiplicativeAction_momentHom_iff
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    [IsLieGroupoidAction 𝓘(ℝ, CoadjointModule I G) (I.prod 𝓘(ℝ, CoadjointModule I G)) IP
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x))] :
    σ.IsMultiplicativeAction (symplecticForm I G) 𝓘(ℝ, CoadjointModule I G)
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x)) ↔
      σ.IsEquivariantMomentMap μ ∧
        ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := by
  rw [isMultiplicativeAction_iff (GroupoidAction.act_actionCategory (momentHom μ hμ)),
    momentumMap_momentHom]

/-- **Hamiltonian actions are the symplectic `T*G`-actions.** Let `G` act smoothly on `P` and let
`μ : P → 𝔤*` be a coadjoint-equivariant map along which the cotangent groupoid acts smoothly, the
arrow `(g, μ(x))` sending `x` to `g • x`. This action on `(P, σ)` is symplectic exactly when `σ` is
symplectic, `G` preserves `σ` and `μ` is a momentum map. -/
theorem isSymplecticGroupoidAction_momentHom_iff
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    [IsLieGroupoidAction 𝓘(ℝ, CoadjointModule I G) (I.prod 𝓘(ℝ, CoadjointModule I G)) IP
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x))] :
    (symplecticForm I G).IsSymplecticGroupoidAction σ 𝓘(ℝ, CoadjointModule I G)
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x)) ↔
      σ.IsSymplectic ∧ σ.IsEquivariantMomentMap μ ∧
        ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := by
  rw [isSymplecticGroupoidAction_iff (GroupoidAction.act_actionCategory (momentHom μ hμ)),
    momentumMap_momentHom]

end CotangentGroupoid

namespace SmoothTwoForm.IsEquivariantMomentMap

/-- **The cotangent groupoid acts smoothly along an equivariant moment map.** The action groupoid
`G ⋉ 𝔤*` of the coadjoint action, which is the cotangent groupoid `T*G ⇉ 𝔤*`, acts smoothly on `P`
along the moment map, the arrow `(g, μ(x))` sending `x` to `g • x`. -/
theorem isLieGroupoidAction (h : σ.IsEquivariantMomentMap μ) :
    IsLieGroupoidAction 𝓘(ℝ, CoadjointModule I G) (I.prod 𝓘(ℝ, CoadjointModule I G)) IP
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x)) :=
  ActionGroupoid.isLieGroupoidAction I 𝓘(ℝ, CoadjointModule I G)
    (CotangentGroupoid.momentHom μ h.apply_smul)
    (CotangentGroupoid.contMDiff_momentHom h.toIsMomentMap.contMDiff_toContinuousLinearMap
      h.apply_smul)

/-- **A Hamiltonian `G`-space is multiplicative for the cotangent groupoid.** For an equivariant
moment map `μ` of an action preserving `σ`, the form `σ` is multiplicative for the action of the
cotangent groupoid `T*G ⇉ 𝔤*` along `μ`: `act^* σ = pr_Γ^* Ω + pr_P^* σ` on the action domain,
where `Ω` is the canonical symplectic form of `T*G`. -/
theorem isMultiplicativeAction (h : σ.IsEquivariantMomentMap μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI := h.isLieGroupoidAction
    σ.IsMultiplicativeAction (CotangentGroupoid.symplecticForm I G) 𝓘(ℝ, CoadjointModule I G)
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x)) :=
  haveI := h.isLieGroupoidAction
  (CotangentGroupoid.isMultiplicativeAction_momentHom_iff h.apply_smul).2 ⟨h, hG⟩

/-- **A Hamiltonian `G`-space is a symplectic `T*G`-space.** For a symplectic form `σ` preserved by
the action of `G` and an equivariant moment map `μ`, the cotangent groupoid `T*G ⇉ 𝔤*` acts
symplectically on `(P, σ)` along `μ`, the arrow `(g, μ(x))` sending `x` to `g • x`. -/
theorem isSymplecticGroupoidAction (hσ : σ.IsSymplectic) (h : σ.IsEquivariantMomentMap μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : P ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI := h.isLieGroupoidAction
    (CotangentGroupoid.symplecticForm I G).IsSymplecticGroupoidAction σ
      𝓘(ℝ, CoadjointModule I G)
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x)) :=
  haveI := h.isLieGroupoidAction
  (CotangentGroupoid.isSymplecticGroupoidAction_momentHom_iff h.apply_smul).2 ⟨hσ, h, hG⟩

end SmoothTwoForm.IsEquivariantMomentMap

end Groupoid

end TauCeti
