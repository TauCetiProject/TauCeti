/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Action
public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Symplectic.Groupoid
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd

/-!
# Symplectic actions of symplectic groupoids

Let `Γ ⇉ M` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`), with source `s` and target `t`, carrying a two-form `Ω`, and let it act
smoothly (`TauCeti.IsLieGroupoidAction I J K p`) along a smooth map `μ : X → M`, the moment map, on
a manifold `X` with a two-form `σ`. The action map `(g, x) ↦ g · x` is defined on the action
domain `Γ ×_{s, μ} X = {(g, x) | s(g) = μ(x)}`, a manifold
(`TauCeti.IsLieGroupoid.actionDomainChartedSpace`). The form `σ` is **multiplicative** for the
action (`TauCeti.SmoothTwoForm.IsMultiplicativeAction`) when

`act^* σ = pr_Γ^* Ω + pr_X^* σ` on `Γ ×_{s, μ} X`,

with both projections taken from the same fibre product. A **symplectic action** of a symplectic
groupoid `(Γ, Ω)` on a symplectic manifold `(X, σ)`
(`TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction`) is a smooth action for which `σ` is
multiplicative. This is the notion of Crainic, Fernandes and Mărcut (Definition 14.38). Its
moment map is equivariant, `μ(g · x) = t(g)`, as for every groupoid action
(`TauCeti.GroupoidAction.p_act`).

* **Pointwise and along families.** Multiplicativity says that
  `σ(d act ξ, d act η) = Ω(d pr_Γ ξ, d pr_Γ η) + σ(d pr_X ξ, d pr_X η)` for tangent vectors `ξ`,
  `η` of the action domain (`TauCeti.SmoothTwoForm.isMultiplicativeAction_iff`). Consequently,
  for smooth families of arrows `a(y)` and points `x(y)` with `s(a(y)) = μ(x(y))`, the family
  `a(y) · x(y)` pulls `σ` back to `a^* Ω + x^* σ`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.eval₂_mfderiv_groupoidAct`).
* **The graph is Lagrangian.** The graph `(g, x) ↦ (g, x, g · x)` of the action
  (`TauCeti.GroupoidAction.graph`) is a smooth embedding of the action domain into `Γ × X × X`
  (`TauCeti.IsLieGroupoidAction.isSmoothEmbedding_graph`), and the form
  `Ω ⊕ σ ⊕ (-σ)` pulls back along it to `pr_Γ^* Ω + pr_X^* σ - act^* σ`
  (`TauCeti.SmoothTwoForm.mpullback_graph_prod_twistedProd`). So `σ` is multiplicative
  exactly when the graph is isotropic, and, for a nondegenerate multiplicative `Ω` and a
  nondegenerate `σ`, exactly when the graph is a Lagrangian embedding
  (`TauCeti.SmoothTwoForm.isMultiplicativeAction_iff_isLagrangianEmbedding_graph`):
  by the dimension count `dim Γ = 2 dim M` of a symplectic groupoid, the action domain has half the
  dimension of `Γ × X × X`.
* **Left multiplication.** A Lie groupoid acts on its target map by composition, `g · a = a ≫ g`
  (`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalRight`). For this action, with `σ = Ω`, the
  action map is the groupoid multiplication and the two projections are the projections of the
  composable pairs, so `Ω` is multiplicative for the action exactly when it is a multiplicative
  form (`TauCeti.SmoothTwoForm.isMultiplicativeAction_totalRight_iff`). Hence every symplectic
  groupoid acts symplectically on itself by left multiplication along its target map
  (`TauCeti.SmoothTwoForm.isSymplecticGroupoidAction_totalRight_iff`).
* **The action on the objects.** A Lie groupoid acts on its objects along the identity map, an
  arrow sending its source to its target (`TauCeti.IsLieGroupoid.isLieGroupoidAction_id`). Every
  two-form `σ` on the objects is multiplicative for this action and the coboundary `t^* σ - s^* σ`
  (`TauCeti.SmoothTwoForm.isMultiplicativeAction_id_mpullback_target_sub_mpullback_source`). For
  the pair groupoid of a symplectic manifold `(M, σ)`, whose form is this coboundary, this is a
  symplectic action on `(M, σ)` with the identity as moment map
  (`TauCeti.PairGroupoid.isSymplecticGroupoidAction_id`).
* **Action groupoids.** Let a Lie action groupoid `G ⋉ Y` act on `p : X → G ⋉ Y`, every arrow
  acting through its label for an action of `G` on `X`. The action domain is then `G × X`, and `σ`
  is multiplicative exactly when `(g, x) ↦ g • x` pulls it back to the sum of the pullback of `Ω`
  along `(g, x) ↦ (g, p x)` and of `pr_X^* σ`
  (`TauCeti.SmoothTwoForm.isMultiplicativeAction_iff_mpullback_smul`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsMultiplicativeAction σ Ω I μ`: `act^* σ = pr_Γ^* Ω + pr_X^* σ` on the
  action domain.
* `TauCeti.SmoothTwoForm.IsSymplecticGroupoidAction Ω σ I μ`: a symplectic action of the
  symplectic groupoid `(Γ, Ω)` on the symplectic manifold `(X, σ)`.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Definition 14.38 and Example 14.39.
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]

/-! ### Multiplicative forms for an action -/

/-- A two-form `σ` on `X` is **multiplicative** for a smooth action of a Lie groupoid with a
two-form `Ω` on its arrows, along the moment map `μ : X → C`, when
`act^* σ = pr_Γ^* Ω + pr_X^* σ` on the action domain `Γ ×_{s, μ} X`, where `act(g, x) = g · x`
and `pr_Γ`, `pr_X` are the two projections. -/
def IsMultiplicativeAction (σ : SmoothTwoForm K X) (Ω : SmoothTwoForm J (Quiver.Total C))
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ C] [IsLieGroupoid I J C]
    (μ : X → C) [GroupoidAction C μ] [IsLieGroupoidAction I J K μ] : Prop :=
  letI := IsLieGroupoid.actionDomainChartedSpace I J
    (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
  haveI := IsLieGroupoid.isManifold_actionDomain I J
    (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
  SmoothForm.mpullback
      (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
        GroupoidAction.act q.val.1 q.val.2 q.property)
      (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ)) σ =
    SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
        (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
          (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))).contMDiff.fst
        Ω +
      SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
        (IsLieGroupoid.isSubmersion_snd_actionDomain I J
          (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))).contMDiff σ

/-- A **symplectic action** of the symplectic groupoid `(Γ, Ω)` on the symplectic manifold
`(X, σ)`, along the moment map `μ : X → C`: a smooth action for which `σ` is multiplicative,
`act^* σ = pr_Γ^* Ω + pr_X^* σ` on the action domain. -/
structure IsSymplecticGroupoidAction (Ω : SmoothTwoForm J (Quiver.Total C))
    (σ : SmoothTwoForm K X) (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ C]
    [IsLieGroupoid I J C] (μ : X → C) [GroupoidAction C μ] [IsLieGroupoidAction I J K μ] :
    Prop where
  /-- The acting groupoid is a symplectic groupoid. -/
  isSymplecticGroupoid : Ω.IsSymplecticGroupoid I
  /-- The form on the space acted on is symplectic. -/
  isSymplectic : σ.IsSymplectic
  /-- The form on the space acted on is multiplicative for the action. -/
  isMultiplicativeAction : σ.IsMultiplicativeAction Ω I μ

variable {Ω : SmoothTwoForm J (Quiver.Total C)} {σ : SmoothTwoForm K X} {μ : X → C}
  [GroupoidAction C μ] [IsLieGroupoidAction I J K μ]

/-- **Multiplicativity for an action, unfolded.** -/
theorem isMultiplicativeAction_iff_mpullback :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      SmoothForm.mpullback
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
            GroupoidAction.act q.val.1 q.val.2 q.property)
          (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ)) σ =
        SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
            (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
              (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
                (p := μ))).contMDiff.fst Ω +
          SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
            (IsLieGroupoid.isSubmersion_snd_actionDomain I J
              (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
                (p := μ))).contMDiff σ :=
  Iff.rfl

/-- **Multiplicativity for an action, pointwise.** The form `σ` is multiplicative for the action
exactly when `σ(d act ξ, d act η) = Ω(d pr_Γ ξ, d pr_Γ η) + σ(d pr_X ξ, d pr_X η)` for all tangent
vectors `ξ`, `η` of the action domain. -/
theorem isMultiplicativeAction_iff :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      ∀ (q : {q : Quiver.Total C × X // q.1.left = μ q.2})
        (ξ η : TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) q),
        σ.eval₂ (GroupoidAction.act q.val.1 q.val.2 q.property)
            (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
              (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
                GroupoidAction.act q.val.1 q.val.2 q.property) q ξ)
            (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
              (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
                GroupoidAction.act q.val.1 q.val.2 q.property) q η) =
          Ω.eval₂ q.val.1
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1) q ξ)
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) J
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1) q η) +
            σ.eval₂ q.val.2
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2) q ξ)
              (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
                (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2) q η) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  rw [isMultiplicativeAction_iff_mpullback, SmoothBundleForm.ext_eval₂_iff]
  simp only [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback]

/-- **Multiplicativity for an action along families.** If `σ` is multiplicative for the action and
`a(y)`, `x(y)` are `C¹` families of arrows and points with `s(a(y)) = μ(x(y))`, then the family
`a(y) · x(y)` pulls `σ` back to `a^* Ω + x^* σ`:
`σ(d(a · x) v, d(a · x) w) = Ω(da v, da w) + σ(dx v, dx w)`. -/
theorem IsMultiplicativeAction.eval₂_mfderiv_groupoidAct (h : σ.IsMultiplicativeAction Ω I μ)
    {F G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {L : ModelWithCorners ℝ F G} [TopologicalSpace Y] [ChartedSpace G Y]
    {a : Y → Quiver.Total C} {x : Y → X} (ha : ContMDiff L J 1 a) (hx : ContMDiff L K 1 x)
    (hax : ∀ y, (a y).left = μ (x y)) (y : Y) (v w : TangentSpace L y) :
    σ.eval₂ (GroupoidAction.act (a y) (x y) (hax y))
        (mfderiv L K (fun y ↦ GroupoidAction.act (a y) (x y) (hax y)) y v)
        (mfderiv L K (fun y ↦ GroupoidAction.act (a y) (x y) (hax y)) y w) =
      Ω.eval₂ (a y) (mfderiv L J a y v) (mfderiv L J a y w) +
        σ.eval₂ (x y) (mfderiv L K x y v) (mfderiv L K x y w) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  -- The family factors through the action domain by `φ y = (a y, x y)`.
  let φ : Y → {q : Quiver.Total C × X // q.1.left = μ q.2} := fun y ↦ ⟨(a y, x y), hax y⟩
  have hφ := ((IsLieGroupoid.contMDiff_actionDomain_iff I J hμ (by simp) (f := φ)).2
    ⟨ha, hx⟩ y).mdifferentiableAt one_ne_zero
  have hact := ((IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ))
    (φ y)).mdifferentiableAt (by simp)
  have hp₁ := ((IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hμ).contMDiff.fst
    (φ y)).mdifferentiableAt (by simp)
  have hp₂ := ((IsLieGroupoid.isSubmersion_snd_actionDomain I J hμ).contMDiff
    (φ y)).mdifferentiableAt (by simp)
  have key := isMultiplicativeAction_iff.1 h (φ y)
    (mfderiv L 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y v)
    (mfderiv L 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) φ y w)
  -- Each of `a · x`, `a` and `x` is the composite of `φ` with `act`, `pr_Γ` or `pr_X`.
  rwa [← mfderiv_comp_apply y hact hφ, ← mfderiv_comp_apply y hact hφ,
    ← mfderiv_comp_apply y hp₁ hφ, ← mfderiv_comp_apply y hp₁ hφ,
    ← mfderiv_comp_apply y hp₂ hφ, ← mfderiv_comp_apply y hp₂ hφ] at key

/-! ### The graph of the action -/

/-- **The graph pulls back `Ω ⊕ σ ⊕ (-σ)` to the defect of multiplicativity.** Along the graph
`(g, x) ↦ (g, x, g · x)`, the form `Ω ⊕ σ ⊕ (-σ)` on `Γ × X × X`, the product of `Ω` with the
twisted product of `σ` with itself, pulls back to `pr_Γ^* Ω + pr_X^* σ - act^* σ`. -/
theorem mpullback_graph_prod_twistedProd :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    SmoothForm.mpullback (GroupoidAction.graph (p := μ))
        (IsLieGroupoidAction.contMDiff_graph I J (K := K) (p := μ))
        (prod Ω (twistedProd σ σ)) =
      SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.1)
          (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
            (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
              (p := μ))).contMDiff.fst Ω +
        SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦ q.val.2)
          (IsLieGroupoid.isSubmersion_snd_actionDomain I J
            (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K)
              (p := μ))).contMDiff σ -
        SmoothForm.mpullback
          (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
            GroupoidAction.act q.val.1 q.val.2 q.property)
          (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := μ)) σ := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  -- The three components of the graph are `pr_Γ`, `pr_X` and the action map.
  have e₁ : Prod.fst ∘ GroupoidAction.graph (p := μ) = fun q ↦ q.val.1 :=
    funext fun q ↦ by simp
  have e₂ : (Prod.fst ∘ Prod.snd) ∘ GroupoidAction.graph (p := μ) = fun q ↦ q.val.2 :=
    funext fun q ↦ by simp
  have e₃ : (Prod.snd ∘ Prod.snd) ∘ GroupoidAction.graph (p := μ) =
      fun q ↦ GroupoidAction.act q.val.1 q.val.2 q.property :=
    funext fun q ↦ by simp
  simp only [prod_def, twistedProd_def, map_add, map_sub, SmoothForm.mpullback_mpullback, e₁, e₂,
    e₃]
  rw [add_sub_assoc]

/-- **Multiplicativity is isotropy of the graph.** The form `σ` is multiplicative for the action
exactly when the graph `(g, x) ↦ (g, x, g · x)` pulls `Ω ⊕ σ ⊕ (-σ)` back to zero. -/
theorem isMultiplicativeAction_iff_mpullback_graph_eq_zero :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      SmoothForm.mpullback (GroupoidAction.graph (p := μ))
        (IsLieGroupoidAction.contMDiff_graph I J (K := K) (p := μ))
        (prod Ω (twistedProd σ σ)) = 0 := by
  rw [isMultiplicativeAction_iff_mpullback, mpullback_graph_prod_twistedProd, sub_eq_zero,
    eq_comm]

/-- **The graph of a symplectic action is Lagrangian.** For a nondegenerate multiplicative form
`Ω` on the arrows and a nondegenerate form `σ` on `X`, the form `σ` is multiplicative for the
action exactly when the graph `(g, x) ↦ (g, x, g · x)` is a Lagrangian embedding of the action
domain into `Γ × X × X` with the form `Ω ⊕ σ ⊕ (-σ)`. -/
theorem isMultiplicativeAction_iff_isLagrangianEmbedding_graph
    (hΩ : Ω.IsMultiplicative I) (hΩnd : Ω.IsNondegenerate) (hσ : σ.IsNondegenerate) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    σ.IsMultiplicativeAction Ω I μ ↔
      (hΩnd.prod (hσ.twistedProd hσ)).IsLagrangianEmbedding
        𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
        (GroupoidAction.graph (p := μ)) := by
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  have hemb := IsLieGroupoidAction.isSmoothEmbedding_graph I J (K := K) (p := μ)
  rw [IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb,
    isMultiplicativeAction_iff_mpullback_graph_eq_zero,
    ← IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero (hσ := hΩnd.prod (hσ.twistedProd hσ))]
  refine ⟨fun h ↦ IsNondegenerate.isLagrangianMap_iff_forall.2 fun q ↦ ?_,
    fun h ↦ h.isIsotropicMap⟩
  -- The action domain has half the dimension of `Γ × X × X`, since `dim Γ = 2 dim M`.
  have : Nonempty C := ⟨q.val.1.left⟩
  have hdim := hΩ.finrank_eq_two_mul hΩnd
  refine IsNondegenerate.isLagrangianMap_iff_forall.1
    (h.isLagrangianMap_of_finrank (hemb.isImmersion.mfderiv_injective (by simp)) ?_) q
  simp only [finrank_fin_fun, finrank_prod]
  omega

/-- A symplectic action of a symplectic groupoid has a Lagrangian graph
`(g, x) ↦ (g, x, g · x)` in `Γ × X × X` with the form `Ω ⊕ σ ⊕ (-σ)`. -/
theorem IsSymplecticGroupoidAction.isLagrangianEmbedding_graph
    (h : IsSymplecticGroupoidAction Ω σ I μ) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ))
    (h.isSymplecticGroupoid.isSymplectic.isNondegenerate.prod
      (h.isSymplectic.isNondegenerate.twistedProd
        h.isSymplectic.isNondegenerate)).IsLagrangianEmbedding
        𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
        (GroupoidAction.graph (p := μ)) :=
  (isMultiplicativeAction_iff_isLagrangianEmbedding_graph
    h.isSymplecticGroupoid.isMultiplicative h.isSymplecticGroupoid.isSymplectic.isNondegenerate
    h.isSymplectic.isNondegenerate).1 h.isMultiplicativeAction

/-! ### Left multiplication -/

/-- **The left action of a groupoid on itself.** For the action of a Lie groupoid on its target
map by composition, `g · a = a ≫ g`, a two-form `Ω` on the arrows is multiplicative for the action
exactly when it is a multiplicative form: the action map is the groupoid multiplication, read on the
composable pairs `(a, g)`. -/
theorem isMultiplicativeAction_totalRight_iff :
    Ω.IsMultiplicativeAction Ω I (Quiver.Total.right : Quiver.Total C → C) ↔
      Ω.IsMultiplicative I := by
  have ht := IsLieGroupoid.contMDiff_target I J C
  let := IsLieGroupoid.actionDomainChartedSpace I J ht
  let := IsLieGroupoid.composablePairsChartedSpace I J C
  have := IsLieGroupoid.isManifold_composablePairs I J C
  refine ⟨fun h ↦ isMultiplicative_iff.2 fun q ξ η ↦ ?_, fun h ↦
    isMultiplicativeAction_iff.2 fun q ξ η ↦ ?_⟩
  · -- On the composable pairs `(a, b)`, the arrow `b` acts on `a` by `a ≫ b`.
    have hp₁ := (IsLieGroupoid.isSubmersion_fst_composablePairs I J C).contMDiff.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hp₂ := (IsLieGroupoid.isSubmersion_snd_composablePairs I J C).contMDiff.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
    have key := h.eval₂_mfderiv_groupoidAct hp₂ hp₁
      (fun q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦ q.property.symm)
      q ξ η
    -- The action map `(b, a) ↦ b · a` is `a ≫ b`, at the point and as a function.
    have hc : (fun q : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        GroupoidAction.act q.val.2 q.val.1 q.property.symm) =
        fun q ↦ q.val.1.comp q.val.2 q.property :=
      funext fun q ↦ GroupoidAction.act_totalRight _ _ _
    rw [GroupoidAction.act_totalRight, hc] at key
    exact key.trans (add_comm _ _)
  · -- On the action domain `(g, a)`, the action map is `a ≫ g`.
    have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J ht).contMDiff
    have key := h.eval₂_mfderiv_of_comp_eq (hemb.snd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (hemb.fst.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (fun q : {q : Quiver.Total C × Quiver.Total C // q.1.left = q.2.right} ↦ q.property.symm)
      (fun q ↦ (GroupoidAction.act_totalRight q.val.1 q.val.2 q.property).symm) q ξ η
    exact key.trans (add_comm _ _)

/-- **Every symplectic groupoid acts symplectically on itself.** The left action of a Lie groupoid
on its target map by composition, `g · a = a ≫ g`, with the form `Ω` on both sides, is a symplectic
action exactly when `(Γ, Ω)` is a symplectic groupoid. -/
theorem isSymplecticGroupoidAction_totalRight_iff :
    IsSymplecticGroupoidAction Ω Ω I (Quiver.Total.right : Quiver.Total C → C) ↔
      Ω.IsSymplecticGroupoid I :=
  ⟨fun h ↦ h.isSymplecticGroupoid, fun h ↦
    ⟨h, h.isSymplectic, isMultiplicativeAction_totalRight_iff.2 h.isMultiplicative⟩⟩

/-! ### The action on the objects -/

/-- **The action on the objects.** For the action of a Lie groupoid on its objects along the
identity map, an arrow sending its source to its target, every two-form `σ` on the objects is
multiplicative for the coboundary `t^* σ - s^* σ`: on the action domain the action map is `t ∘ pr_Γ`
and `s ∘ pr_Γ = pr_C`. -/
theorem isMultiplicativeAction_id_mpullback_target_sub_mpullback_source (σ : SmoothTwoForm I C) :
    σ.IsMultiplicativeAction
      (SmoothForm.mpullback Quiver.Total.right (IsLieGroupoid.contMDiff_target I J C) σ -
        SmoothForm.mpullback Quiver.Total.left (IsLieGroupoid.contMDiff_source I J C) σ)
      I (id : C → C) := by
  let := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_id (I := I) (n := ∞) (M := C))
  have := IsLieGroupoid.isManifold_actionDomain I J (contMDiff_id (I := I) (n := ∞) (M := C))
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
    (contMDiff_id (I := I) (n := ∞) (M := C))).contMDiff
  have ht := IsLieGroupoid.contMDiff_target I J C
  have hs := IsLieGroupoid.contMDiff_source I J C
  rw [isMultiplicativeAction_iff_mpullback, map_sub,
    SmoothForm.mpullback_mpullback_of_comp_eq hemb.fst ht
      (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := I) (p := (id : C → C)))
      contMDiff_id (funext fun q ↦ (GroupoidAction.act_id q.val.1 q.val.2 q.property).symm),
    SmoothForm.mpullback_mpullback_of_comp_eq hemb.fst hs hemb.snd contMDiff_id
      (funext fun q ↦ q.property)]
  simp only [SmoothForm.mpullback_id, LinearMap.id_apply, sub_add_cancel]

/-- **The pair groupoid acts symplectically on its objects.** For a symplectic form `σ` on `M`,
the pair groupoid of `M`, a symplectic groupoid for the twisted product `pr₁^* σ - pr₂^* σ` on its
arrows `M × M` in `(target, source)` coordinates, acts symplectically on its objects, carrying `σ`,
along the identity map: the arrow `(y, x)` sends `x` to `y`. -/
theorem _root_.TauCeti.PairGroupoid.isSymplecticGroupoidAction_id {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    IsSymplecticGroupoidAction
      (SmoothForm.mpullback (PairGroupoid.arrowDiffeomorph I ∞ M)
        (PairGroupoid.arrowDiffeomorph I ∞ M).contMDiff (twistedProd σ σ))
      (SmoothForm.mpullback (PairGroupoid.objectDiffeomorph I ∞ M)
        (PairGroupoid.objectDiffeomorph I ∞ M).contMDiff σ)
      I (id : Codiscrete M → Codiscrete M) where
  isSymplecticGroupoid :=
    PairGroupoid.isSymplecticGroupoid_mpullback_arrowDiffeomorph_twistedProd hσ
  isSymplectic :=
    ((PairGroupoid.objectDiffeomorph I ∞ M).isLocalDiffeomorph.isSymplectic_mpullback_iff
      (PairGroupoid.objectDiffeomorph I ∞ M).surjective).2 hσ
  isMultiplicativeAction := by
    -- In `(target, source)` coordinates, the form is `t^* σ - s^* σ` for `σ` read on the objects.
    have ho := (PairGroupoid.objectDiffeomorph I ∞ M).contMDiff
    rw [twistedProd_def, map_sub,
      SmoothForm.mpullback_mpullback_of_comp_eq (PairGroupoid.arrowDiffeomorph I ∞ M).contMDiff
        contMDiff_fst (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M)) ho
        (funext fun a ↦ by simp),
      SmoothForm.mpullback_mpullback_of_comp_eq (PairGroupoid.arrowDiffeomorph I ∞ M).contMDiff
        contMDiff_snd (IsLieGroupoid.contMDiff_source I (I.prod I) (Codiscrete M)) ho
        (funext fun a ↦ by simp)]
    exact isMultiplicativeAction_id_mpullback_target_sub_mpullback_source _

/-! ### Actions of action groupoids -/

section ActionGroupoid

open scoped TauCeti.ActionGroupoid

variable {F HG G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ F HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [SecondCountableTopology G]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContMDiffSMul IG I ∞ G Y]
  [MulAction G X] [ContMDiffSMul IG K ∞ G X]

/-- **Multiplicativity for an action groupoid, read on `G × X`.** Let the Lie action groupoid
`G ⋉ Y` act smoothly on `p : X → G ⋉ Y`, every arrow acting through its label for a smooth action
of `G` on `X`. A two-form `σ` on `X` is multiplicative for this action and a two-form `Ω` on the
arrows exactly when the action map `(g, x) ↦ g • x` pulls `σ` back to the sum of the pullback of
`Ω` along `(g, x) ↦ (g, p x)`, the arrow labelled `g` with source `p x`, and of `pr_X^* σ`. -/
theorem isMultiplicativeAction_iff_mpullback_smul {p : X → ActionCategory G Y}
    [GroupoidAction (ActionCategory G Y) p] [IsLieGroupoidAction I (IG.prod I) K p]
    {Ω : SmoothTwoForm (IG.prod I) (Quiver.Total (ActionCategory G Y))}
    (hact : ∀ (a : Quiver.Total (ActionCategory G Y)) (x : X) (h : a.left = p x),
      GroupoidAction.act a x h = a.hom.hom • x) :
    σ.IsMultiplicativeAction Ω I p ↔
      SmoothForm.mpullback (fun q : G × X ↦ q.1 • q.2)
          (ContMDiffSMul.contMDiff_smul (I := IG) (I' := K) (n := ∞)) σ =
        SmoothForm.mpullback
            (fun q : G × X ↦
              (ActionGroupoid.arrowDiffeomorph IG I ∞ G Y).symm (q.1, (p q.2).back))
            (ActionGroupoid.contMDiff_arrowDiffeomorph_symm_prodMk_back IG I ∞
              (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := IG.prod I) (K := K)
                (p := p))) Ω +
          SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := IG.prod I) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I (IG.prod I) hp
  have := IsLieGroupoid.isManifold_actionDomain I (IG.prod I) hp
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I (IG.prod I) hp).contMDiff
  have hA := ContMDiffSMul.contMDiff_smul (I := IG) (I' := K) (n := ∞) (G := G) (M := X)
  have ha := ActionGroupoid.contMDiff_arrowDiffeomorph_symm_prodMk_back IG I ∞ hp
  -- The action domain is identified with `G × X` by `j (g, x) = ((g, p x), x)`, with inverse
  -- `k (a, x) = (label a, x)`, so two forms on it with the same pullback along `j` are equal.
  let j : G × X → {q : Quiver.Total (ActionCategory G Y) × X // q.1.left = p q.2} := fun q ↦
    ⟨((ActionGroupoid.arrowDiffeomorph IG I ∞ G Y).symm (q.1, (p q.2).back), q.2),
      (ActionGroupoid.arrowDiffeomorph_symm_apply_left IG I ∞ G Y _).trans
        (ActionCategory.back_coe _)⟩
  let k : {q : Quiver.Total (ActionCategory G Y) × X // q.1.left = p q.2} → G × X := fun q ↦
    (q.val.1.hom.hom, q.val.2)
  have hj := (IsLieGroupoid.contMDiff_actionDomain_iff I (IG.prod I) hp le_rfl (f := j)).2
    ⟨ha, contMDiff_snd⟩
  have hk := (((ActionGroupoid.contMDiff_productLabel IG I ∞ G Y).comp hemb.fst).prodMk
    hemb.snd : ContMDiff _ (IG.prod K) ∞ k)
  have hjk : Function.RightInverse k j := fun q ↦ by
    refine Subtype.ext (Prod.ext ((Equiv.symm_apply_eq
      (ActionGroupoid.arrowDiffeomorph IG I ∞ G Y).toEquiv).2 ?_) rfl)
    exact (congrArg (fun c : ActionCategory G Y ↦ (q.val.1.hom.hom, c.back)) q.property.symm).trans
      (ActionGroupoid.arrowDiffeomorph_apply IG I ∞ G Y q.val.1).symm
  -- Along `j`, the action map is `(g, x) ↦ g • x`.
  have hact' : (fun q : {q : Quiver.Total (ActionCategory G Y) × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) ∘ j = fun q ↦ q.1 • q.2 :=
    funext fun q ↦ (hact _ _ _).trans (congrArg (· • q.2)
      (ActionGroupoid.arrowDiffeomorph_symm_apply_hom_hom IG I ∞ G Y _))
  rw [isMultiplicativeAction_iff_mpullback]
  refine (SmoothForm.mpullback_injective_of_rightInverse hj hk hjk).eq_iff.symm.trans ?_
  rw [map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ hA hact']
  -- The projections composed with `j` are the arrow `(g, p x)` and the point `x`, by definition.
  exact Iff.rfl

end ActionGroupoid

end SmoothTwoForm

end TauCeti
