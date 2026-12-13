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

## Main definitions

* `TauCeti.CotangentGroupoid.momentHom`: an equivariant moment map as an equivariant map to the
  coadjoint module, the anchor of the cotangent groupoid action.
* `TauCeti.CotangentGroupoid.objOf`: a covector `c ∈ 𝔤*` as an object of the cotangent groupoid.

## Main results

* `TauCeti.CotangentGroupoid.anchor_eq_objOf_iff`: the fibre of the anchor over `c` is the level
  `μ⁻¹(c)`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_eq_mpullback_prodMap_add`: the action
  map pulls `σ` back to `(id × μ)^* (-d⟨a, θ⟩) + pr_P^* σ`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`: the cotangent groupoid acts
  smoothly along the moment map.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMultiplicativeAction`: `σ` is multiplicative for
  this action.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`: a Hamiltonian
  `G`-space is a symplectic `T*G`-space.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40.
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

/-- **The fibres of the anchor are the levels of the moment map.** A point lies over the object
`c` of the cotangent groupoid exactly when its moment is `c`. -/
theorem anchor_eq_objOf_iff
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {x : P}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} :
    ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x) = objOf I G c ↔ μ x = c := by
  rw [(ActionCategory.objEquiv G (CoadjointModule I G)).injective.eq_iff, momentHom_apply,
    CoadjointModule.of.injective.eq_iff]
  exact ⟨fun h ↦ (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).injective h,
    fun h ↦ h ▸ rfl⟩

end CotangentGroupoid

variable {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P}

/-- A coadjoint-equivariant moment map, read as an equivariant map to `𝔤*`, is smooth. -/
theorem CotangentGroupoid.contMDiff_momentHom
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G IP P) μ)
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    ContMDiff IP 𝓘(ℝ, CoadjointModule I G) ∞ (CotangentGroupoid.momentHom μ hμ) :=
  CoadjointModule.of.contDiff.contMDiff.comp h.contMDiff_toContinuousLinearMap

namespace SmoothTwoForm.IsEquivariantMomentMap

/-! ### The action map -/

/-- **The action map of a Hamiltonian `G`-space.** For an equivariant moment map `μ` of an action
preserving `σ`, the action map `(g, x) ↦ g • x` pulls `σ` back to `(id × μ)^* ω + pr_P^* σ`,
where `ω` is the canonical symplectic form of `T*G` read in the left trivialization `G × 𝔤*`.
Explicitly, `σ(d(g • x)(v, u), d(g • x)(w, u'))` is
`dμ(u')(θ v) - dμ(u)(θ w) + μ(x) ⁅θ v, θ w⁆ + σ(u, u')` for `θ = d(L_{g⁻¹})_g`. -/
theorem mpullback_smul_eq_mpullback_prodMap_add (h : σ.IsEquivariantMomentMap μ)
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
  rw [SmoothBundleForm.ext_eval₂_iff]
  rintro ⟨g, x⟩ v w
  set X : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g v.1
  set Y : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g w.1
  have hdμ (u : TangentSpace IP x) (Z : GroupLieAlgebra I G) :
      mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x u Z =
        h.toIsMomentMap.differential x u Z :=
    -- As in `CotangentGroupoid.momentHom`, `rw` cannot pass `toContinuousLinearMap_dual_apply`
    -- through the `Module.Dual ℝ 𝔤` versus `E →ₗ[ℝ] ℝ` mismatch, so the steps are chained as terms.
    (congrArg (fun φ : E →L[ℝ] ℝ ↦ φ Z)
      (h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply x u)).trans
      (toContinuousLinearMap_dual_apply (h.toIsMomentMap.differential x u) Z)
  rw [SmoothForm.eval₂_mpullback]
  dsimp only
  -- The differential of the action map at `(g, x)` sends `(v, u)` to `g_* (ξ_P(x) + u)`, where
  -- `ξ = θ_g v` is the left translate of `v` to the Lie algebra. The pointwise shifting identity
  -- then evaluates `σ` through the moment equation and infinitesimal equivariance. It is moved to
  -- `g_* ξ_P(x) + g_* u` as a term, since rewriting with `map_add` there fails its motive check.
  have key := (congrArg₂ (SmoothBundleForm.eval₂ σ (g • x))
      (map_add (mfderiv IP IP (fun y : P ↦ g • y) x)
        (fundamentalVectorField (I := I) (G := G) IP X x) v.2)
      (map_add (mfderiv IP IP (fun y : P ↦ g • y) x)
        (fundamentalVectorField (I := I) (G := G) IP Y x) w.2)).symm.trans
    (h.toIsMomentMap.eval₂_mfderiv_smul_add_fundamentalVectorField (hG g)
      (h.momentCocycle_eq_zero x) X Y v.2 w.2)
  rw [mfderiv_smul_apply, mfderiv_smul_apply, SmoothBundleForm.eval₂_add,
    CotangentBundle.eval₂_mpullback_prodMap_leftTrivialization_symplecticForm
      h.toIsMomentMap.contMDiff_toContinuousLinearMap,
    SmoothForm.eval₂_mpullback_snd, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  have hk : Module.Dual.kirillovForm (L := GroupLieAlgebra I G)
      ((LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) X Y = μ x ⁅X, Y⁆ :=
    -- The middle step is `ContinuousLinearMap.coe_coe`, which holds by `rfl`: the linear map
    -- underlying a continuous linear map has the same values. It is left to unification, since
    -- `rw [Module.Dual.kirillovForm_apply]` fails on this form for the same reason as above.
    (Module.Dual.kirillovForm_apply _ X Y).trans (toContinuousLinearMap_dual_apply (μ x) _)
  linear_combination key - hdμ w.2 X + hdμ v.2 Y - hk

/-! ### The cotangent groupoid action -/

variable [I.Boundaryless] [SecondCountableTopology G] [FiniteDimensional ℝ EP] [IP.Boundaryless]

/-- **The cotangent groupoid acts smoothly along an equivariant moment map.** The action groupoid
`G ⋉ 𝔤*` of the coadjoint action, which is the cotangent groupoid `T*G ⇉ 𝔤*`, acts smoothly on `P`
along the moment map, the arrow `(g, μ(x))` sending `x` to `g • x`. -/
theorem isLieGroupoidAction (h : σ.IsEquivariantMomentMap μ) :
    IsLieGroupoidAction 𝓘(ℝ, CoadjointModule I G) (I.prod 𝓘(ℝ, CoadjointModule I G)) IP
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x)) :=
  ActionGroupoid.isLieGroupoidAction I 𝓘(ℝ, CoadjointModule I G)
    (CotangentGroupoid.momentHom μ h.apply_smul)
    (CotangentGroupoid.contMDiff_momentHom h.toIsMomentMap h.apply_smul)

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
        (CotangentGroupoid.momentHom μ h.apply_smul x)) := by
  have := h.isLieGroupoidAction
  set f := CotangentGroupoid.momentHom μ h.apply_smul
  have hf := CotangentGroupoid.contMDiff_momentHom h.toIsMomentMap h.apply_smul
  have hμ := ActionGroupoid.contMDiff_objEquiv (G := G) hf
  let := IsLieGroupoid.actionDomainChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) hμ
  have := IsLieGroupoid.isManifold_actionDomain 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) hμ
  -- The action domain is identified with `G × P` by `j (g, x) = ((g, μ x), x)`, smoothly in both
  -- directions, so two forms on it with the same pullback along `j` are equal.
  set j := GroupoidAction.actionDomainEquiv f
  have hj := ActionGroupoid.contMDiff_actionDomainEquiv (J := I) hf
  have hk := ActionGroupoid.contMDiff_actionDomainEquiv_symm (J := I) hf
  rw [isMultiplicativeAction_iff_mpullback]
  refine SmoothForm.mpullback_injective_of_rightInverse hj hk j.apply_symm_apply ?_
  -- Along `j`, the action map is `(g, x) ↦ g • x`, the projection to `P` is `pr_P`, and the
  -- projection to the arrows, read in `T*G`, is `id × μ` in the left trivialization.
  have hact : (fun q : {q : Quiver.Total (ActionCategory G (CoadjointModule I G)) × P //
      q.1.left = ActionCategory.objEquiv G (CoadjointModule I G) (f q.2)} ↦
        GroupoidAction.act (p := fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G) (f x))
          q.val.1 q.val.2 q.property) ∘ j = fun q ↦ q.1 • q.2 :=
    funext (GroupoidAction.act_actionDomainEquiv f)
  have harrow : CotangentGroupoid.arrowDiffeomorph I G ∘
      (fun q : {q : Quiver.Total (ActionCategory G (CoadjointModule I G)) × P //
        q.1.left = ActionCategory.objEquiv G (CoadjointModule I G) (f q.2)} ↦ q.val.1) ∘ j =
      CotangentBundle.leftTrivialization I G ∘
        Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ) := by
    funext q
    have hback (b : CoadjointModule I G) :
        (ActionCategory.objEquiv G (CoadjointModule I G) b).back = b :=
      ActionCategory.coe_back b
    simp [j, f, CotangentGroupoid.arrowDiffeomorph_apply, hback, Prod.map]
  have hsnd : (fun q : {q : Quiver.Total (ActionCategory G (CoadjointModule I G)) × P //
      q.1.left = ActionCategory.objEquiv G (CoadjointModule I G) (f q.2)} ↦ q.val.2) ∘ j =
      Prod.snd :=
    funext fun q ↦ congrArg Prod.snd (GroupoidAction.coe_actionDomainEquiv_apply f q)
  rw [map_add, CotangentGroupoid.symplecticForm_def, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)) hact,
    SmoothForm.mpullback_congr _ ((CotangentBundle.leftTrivialization I G).contMDiff.comp
      (contMDiff_id.prodMap h.toIsMomentMap.contMDiff_toContinuousLinearMap)) harrow,
    SmoothForm.mpullback_congr _ contMDiff_snd hsnd,
    h.mpullback_smul_eq_mpullback_prodMap_add hG, SmoothForm.mpullback_mpullback]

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
  { isSymplecticGroupoid := CotangentGroupoid.isSymplecticGroupoid_symplecticForm
    isSymplectic := hσ
    isMultiplicativeAction := h.isMultiplicativeAction hG }

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
