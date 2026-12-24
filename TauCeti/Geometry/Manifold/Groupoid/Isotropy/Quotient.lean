/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Manifold.Groupoid.Isotropy.Basic
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent

/-!
# The isotropy quotient of a regular fibre is a smooth manifold

Let a Lie groupoid `Γ ⇉ M` (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`) act smoothly (`TauCeti.IsLieGroupoidAction I J K p`) along a smooth anchor
`p : X → C`. For an object `ξ`, the isotropy group `Γ_ξ` of the arrows `ξ ⟶ ξ` acts on the fibre
`Z_ξ = p⁻¹(ξ)` (`TauCeti.GroupoidAction.instMulActionIsotropy`), and its orbit space
`Z_ξ / Γ_ξ` is `TauCeti.GroupoidAction.IsotropyQuotient C p ξ`. An arrow `f : ξ ⟶ η` induces the
bijection `[x] ↦ [f · x]` of orbit spaces (`TauCeti.GroupoidAction.isotropyQuotientEquiv`).
This file gives these orbit spaces their smooth structure.

Let `ξ` be a regular value of `p`, so that `Z_ξ` is an embedded submanifold of `X` of dimension
`dim X - dim M` (`TauCeti.IsLieGroupoidAction.fiberChartedSpace`), and give `Γ_ξ` its Lie group
structure (`TauCeti.IsLieGroupoid.isotropyChartedSpace`, `TauCeti.IsLieGroupoid.lieGroup_isotropy`).

* **The isotropy action is smooth.** The action `Γ_ξ × Z_ξ → Z_ξ`, `(g, x) ↦ g · x`, is the
  action map of the groupoid restricted to the isotropy arrows and the fibre, so it is smooth
  (`TauCeti.IsLieGroupoidAction.contMDiffSMul_isotropy`). Its orbit directions at `x`, the
  differential at the unit of `h ↦ h · x` followed by the inclusion of the fibre, are the
  infinitesimal actions of the tangent vectors of `Γ_ξ`
  (`TauCeti.IsLieGroupoidAction.mfderiv_coe_mfderiv_smul_isotropy`).
* **The quotient manifold.** If moreover `Γ_ξ` acts freely and properly on `Z_ξ`, the quotient
  manifold theorem `ProperSMul.orbitRelQuotientChartedSpace` applies, and `Z_ξ / Γ_ξ` is a smooth
  manifold (`TauCeti.IsLieGroupoidAction.isotropyQuotientChartedSpace`,
  `TauCeti.IsLieGroupoidAction.isManifold_isotropyQuotient`), Hausdorff by properness alone
  (`t2Space_quotient_mulAction_of_properSMul`) and second countable when `X` is, since the
  isotropy action is continuous on every fibre
  (`TauCeti.IsLieGroupoidAction.continuousSMul_isotropy`,
  `TauCeti.IsLieGroupoidAction.secondCountableTopology_isotropyQuotient`), modelled on a space of
  dimension `dim X - dim M - dim Γ_ξ`
  (`TauCeti.IsLieGroupoidAction.finrank_quotientModelSpace_isotropy`), where
  `dim Γ_ξ = dim Γ - dim M - r_ξ` for the anchor rank `r_ξ` of the groupoid at `ξ`
  (`TauCeti.IsLieGroupoid.anchorRank`).
* **The projection.** The orbit projection `q : Z_ξ → Z_ξ / Γ_ξ` is a surjective smooth
  submersion (`TauCeti.IsLieGroupoidAction.isSubmersion_quotientMk_isotropy`), whose vertical
  tangent space at `z` is the tangent space of the orbit of `z`,
  `ker dq_z = range d(h ↦ h · z)_1`
  (`TauCeti.IsLieGroupoidAction.ker_mfderiv_quotientMk_isotropy`).
* **Descent.** A function on `Z_ξ` invariant under the arrows `ξ ⟶ ξ` descends to `Z_ξ / Γ_ξ`
  (`TauCeti.GroupoidAction.isotropyQuotientLift`), and the descent is `C^m` exactly when the
  function is (`TauCeti.IsLieGroupoidAction.contMDiff_isotropyQuotientLift_iff`).
* **Arrows act by diffeomorphisms.** When these hypotheses hold at both ends of an arrow
  `f : ξ ⟶ η`, the bijection `[x] ↦ [f · x]` is a diffeomorphism
  `Z_ξ / Γ_ξ ≃ Z_η / Γ_η` (`TauCeti.IsLieGroupoidAction.isotropyQuotientDiffeomorph`). It does not
  depend on the arrow (`TauCeti.IsLieGroupoidAction.isotropyQuotientDiffeomorph_eq`), and it
  respects identities, composites and inverses.
* **Equivariant maps.** A smooth equivariant map `φ : X → Y` between two actions induces a smooth
  map `[x] ↦ [φ x]` of the isotropy quotients at a common regular value
  (`TauCeti.GroupoidAction.IsEquivariant.contMDiff_isotropyQuotientMap`), which is a diffeomorphism
  when `φ` is (`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientDiffeomorph`).

Reduction by a symplectic groupoid action takes place on these manifolds: when the anchor is the
moment map of a symplectic action, the restriction of the symplectic form to a regular level
descends along `q`. A Hamiltonian action of a Lie group `G` is such an action of the cotangent
groupoid `T*G ⇉ 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`), whose
isotropy group at `ν ∈ 𝔤*` consists of the arrows `(g, ν)` with `g` in the coadjoint stabilizer
`G_ν`; the descended form and its comparison with Marsden–Weinstein–Meyer reduction are not part of
this file.

## Main definitions

* `TauCeti.IsLieGroupoidAction.isotropyQuotientChartedSpace`: the slice charts on `Z_ξ / Γ_ξ`.
* `TauCeti.IsLieGroupoidAction.isotropyQuotientDiffeomorph`: the diffeomorphism
  `Z_ξ / Γ_ξ ≃ Z_η / Γ_η` induced by an arrow `ξ ⟶ η`.
* `TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientDiffeomorph`: the diffeomorphism of
  isotropy quotients induced by an equivariant diffeomorphism.

## Main results

* `TauCeti.IsLieGroupoidAction.contMDiffSMul_isotropy`: the isotropy group acts smoothly on a
  regular fibre.
* `TauCeti.IsLieGroupoidAction.mfderiv_coe_mfderiv_smul_isotropy`: the orbit directions of the
  isotropy group are infinitesimal actions.
* `TauCeti.IsLieGroupoidAction.isManifold_isotropyQuotient`: the isotropy quotient of a regular
  fibre with free proper isotropy action is a smooth manifold.
* `TauCeti.IsLieGroupoidAction.isSubmersion_quotientMk_isotropy`,
  `TauCeti.IsLieGroupoidAction.ker_mfderiv_quotientMk_isotropy`: the orbit projection is a
  submersion whose kernel is the orbit tangent space.
* `TauCeti.IsLieGroupoidAction.contMDiff_isotropyQuotientLift_iff`: smooth descent of invariant
  functions.
* `TauCeti.GroupoidAction.IsEquivariant.contMDiff_isotropyQuotientMap`: a smooth equivariant map
  induces smooth maps of isotropy quotients.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4 (reduction by a symplectic
  groupoid action through the isotropy quotients of the levels of its moment map).
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]

namespace IsLieGroupoidAction

variable {p : X → C} [GroupoidAction C p] [IsLieGroupoidAction I J K p] {ξ : C}
  (hξ : IsRegularValue K I p ξ)

/-! ### The isotropy action on a fibre -/

include I J K in
/-- **The isotropy group acts continuously on every fibre.** For a smooth action of a Lie
groupoid, the action `(g, x) ↦ g · x` of the isotropy group `Γ_ξ` on the fibre `p⁻¹(ξ)` is
continuous, whether or not `ξ` is a regular value of the anchor. -/
theorem continuousSMul_isotropy : ContinuousSMul (Isotropy C ξ) {x : X // p x = ξ} := by
  have hp := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hact := (contMDiff_act (I := I) (J := J) (K := K) (p := p)).continuous
  refine ⟨continuous_induced_rng.2 ?_⟩
  -- Followed by the inclusion of the fibre, the isotropy action is the action map, restricted
  -- along `(g, x) ↦ (g, x)` from `Γ_ξ × p⁻¹(ξ)` to the action domain.
  have h : (Subtype.val ∘ fun q : Isotropy C ξ × {x : X // p x = ξ} ↦ q.1 • q.2) =
      (fun d : {d : Quiver.Total C × X // d.1.left = p d.2} ↦
        GroupoidAction.act d.val.1 d.val.2 d.property) ∘
      fun q ↦ ⟨(q.1.arrow, q.2.val), q.1.left_eq.trans q.2.property.symm⟩ :=
    funext fun q ↦ GroupoidAction.coe_smul q.1 q.2
  rw [h]
  exact hact.comp (((Isotropy.isEmbedding_arrow.continuous.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)

/-! ### The isotropy action on a regular fibre -/

/-- **The isotropy group acts smoothly on a regular fibre.** For a smooth action of a Lie
groupoid and a regular value `ξ` of its anchor, the action `(g, x) ↦ g · x` of the isotropy Lie
group `Γ_ξ` on the fibre `p⁻¹(ξ)` is smooth. -/
theorem contMDiffSMul_isotropy :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := fiberChartedSpace I J hξ
    ContMDiffSMul
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
        IsLieGroupoid.anchorRank I J ξ) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞ (Isotropy C ξ) {x : X // p x = ξ} := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  have := IsLieGroupoid.isManifold_isotropy I J ξ
  have := isManifold_fiber I J hξ
  have hemb := isSmoothEmbedding_coe_fiber I J hξ
  refine ⟨hemb.contMDiff_iff_comp.2 ?_⟩
  -- Followed by the inclusion of the fibre, the isotropy action is the groupoid action map.
  have h : (Subtype.val ∘ fun q : Isotropy C ξ × {x : X // p x = ξ} ↦ q.1 • q.2) =
      fun q ↦ GroupoidAction.act q.1.arrow q.2.val (q.1.left_eq.trans q.2.property.symm) :=
    funext fun q ↦ GroupoidAction.coe_smul q.1 q.2
  rw [h]
  exact ((IsLieGroupoid.contMDiff_isotropyArrow I J ξ).comp contMDiff_fst).groupoidAct I J le_rfl
    (hemb.contMDiff.comp contMDiff_snd) _

/-- The orbit map `h ↦ h · z` of the isotropy group on a regular fibre is differentiable at the
unit. -/
private theorem mdifferentiableAt_smul_const_isotropy (z : {x : X // p x = ξ}) :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := fiberChartedSpace I J hξ
    MDifferentiableAt
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
        IsLieGroupoid.anchorRank I J ξ) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) (fun h : Isotropy C ξ ↦ h • z) 1 := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  have := contMDiffSMul_isotropy I J hξ
  exact ((contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const) : ContMDiff
    𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
      IsLieGroupoid.anchorRank I J ξ) → ℝ)
    𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞
    (fun h : Isotropy C ξ ↦ h • z)) 1).mdifferentiableAt (by simp)

/-- **The orbit directions of the isotropy group.** At the point `x` of the regular fibre
`p⁻¹(p x)`, the differential at the unit of the orbit map `h ↦ h · x` of the isotropy group,
followed by the inclusion of the fibre, is the infinitesimal action of the tangent vectors of the
isotropy group, read in the source fibre through `TauCeti.Isotropy.toSourceFiber`. -/
theorem mfderiv_coe_mfderiv_smul_isotropy (x : X) (hx : IsRegularValue K I p (p x))
    (u : letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
      TangentSpace
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J (p x)) → ℝ) (1 : Isotropy C (p x))) :
    letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    letI := fiberChartedSpace I J hx
    mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) K Subtype.val
        (⟨x, rfl⟩ : {y : X // p y = p x})
        (mfderiv
          𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
            IsLieGroupoid.anchorRank I J (p x)) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
          (fun h : Isotropy C (p x) ↦ h • (⟨x, rfl⟩ : {y : X // p y = p x})) 1 u) =
      infinitesimalAction I J K p x
        (mfderiv
          𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
            IsLieGroupoid.anchorRank I J (p x)) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber 1 u) := by
  let := IsLieGroupoid.isotropyChartedSpace I J (p x)
  let := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  let := fiberChartedSpace I J hx
  have := IsLieGroupoid.isManifold_isotropy I J (p x)
  have := isManifold_fiber I J hx
  have := contMDiffSMul_isotropy I J hx
  have hval := ((isSmoothEmbedding_coe_fiber I J hx).contMDiff
    ((1 : Isotropy C (p x)) • (⟨x, rfl⟩ : {y : X // p y = p x}))).mdifferentiableAt (by simp)
  have hsmul := mdifferentiableAt_smul_const_isotropy I J hx (⟨x, rfl⟩ : {y : X // p y = p x})
  -- The chain rule at the unit, read at `1 · x = x`.
  have hcomp := mfderiv_comp_apply (1 : Isotropy C (p x)) hval hsmul u
  rw [one_smul] at hcomp
  refine hcomp.symm.trans ?_
  -- Followed by the inclusion, the orbit map of the isotropy group is the orbit map of the
  -- groupoid on the source fibre, restricted to the isotropy arrows.
  have horbit := ((contMDiff_act_sourceFiber I J (K := K) x)
    (Isotropy.toSourceFiber (1 : Isotropy C (p x)))).mdifferentiableAt (by simp)
  have hsf := ((IsLieGroupoid.isSmoothEmbedding_isotropyToSourceFiber I J (p x)).contMDiff
    (1 : Isotropy C (p x))).mdifferentiableAt (by simp)
  have hfun : (Subtype.val ∘ fun h : Isotropy C (p x) ↦ h • (⟨x, rfl⟩ : {y : X // p y = p x})) =
      (fun g : {g : Quiver.Total C // g.left = p x} ↦ GroupoidAction.act g.val x g.property) ∘
        Isotropy.toSourceFiber :=
    funext fun h ↦ by simp
  rw [hfun, mfderiv_comp_apply (1 : Isotropy C (p x)) horbit hsf u]
  -- The unit of the isotropy group is the unit arrow of the source fibre.
  have key : ∀ (g : {g : Quiver.Total C // g.left = p x}), g = ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ →
      ∀ w, mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K
          (fun g : {g : Quiver.Total C // g.left = p x} ↦ GroupoidAction.act g.val x g.property)
          g w = infinitesimalAction I J K p x w := by
    rintro _ rfl w
    rw [infinitesimalAction_apply]
    exact eq_of_heq (heq_tangentSpaceCast (GroupoidAction.act_unit x) _).symm
  exact key _ (Subtype.ext (Isotropy.coe_toSourceFiber 1)) _

/-! ### The quotient manifold -/

variable [ProperSMul (Isotropy C ξ) {x : X // p x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X // p x = ξ}]

omit [ProperSMul (Isotropy C ξ) {x : X // p x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X // p x = ξ}] in
/-- The hypotheses of the quotient manifold theorem for the isotropy action on a regular fibre,
other than properness and freeness. -/
private theorem quotient_hypotheses :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := fiberChartedSpace I J hξ
    LieGroup
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ) ∞ (Isotropy C ξ) ∧
      IsManifold 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞ {x : X // p x = ξ} ∧
      ContMDiffSMul
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) ∞ (Isotropy C ξ) {x : X // p x = ξ} :=
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  ⟨IsLieGroupoid.lieGroup_isotropy I J ξ, isManifold_fiber I J hξ, contMDiffSMul_isotropy I J hξ⟩

/-- **The atlas of the isotropy quotient** `Z_ξ / Γ_ξ` of the fibre over a regular value `ξ`: the
slice charts of the quotient manifold theorem `ProperSMul.orbitRelQuotientChartedSpace`, for the
free and proper action of the isotropy Lie group `Γ_ξ` on the fibre `Z_ξ = p⁻¹(ξ)`. It is not a
global instance. -/
@[instance_reducible]
def isotropyQuotientChartedSpace :
    ChartedSpace
      (ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      (GroupoidAction.IsotropyQuotient C p ξ) :=
  letI := IsLieGroupoid.isotropyChartedSpace I J ξ
  letI := fiberChartedSpace I J hξ
  haveI := (quotient_hypotheses I J hξ).1
  haveI := (quotient_hypotheses I J hξ).2.1
  haveI := (quotient_hypotheses I J hξ).2.2
  ProperSMul.orbitRelQuotientChartedSpace
    𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
      IsLieGroupoid.anchorRank I J ξ) → ℝ)
    (Isotropy C ξ) 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) {x : X // p x = ξ}

/-- **The isotropy quotient of a regular fibre is a smooth manifold**, for the atlas
`TauCeti.IsLieGroupoidAction.isotropyQuotientChartedSpace`. -/
theorem isManifold_isotropyQuotient :
    letI := isotropyQuotientChartedSpace I J hξ
    IsManifold
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      ∞ (GroupoidAction.IsotropyQuotient C p ξ) := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  obtain ⟨_, _, _⟩ := quotient_hypotheses I J hξ
  exact ProperSMul.instIsManifoldOrbitRelQuotient

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [FiniteDimensional ℝ EX] [IsGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)]
  [IsLieGroupoid I J C] in
/-- **The dimension of the isotropy quotient.** The model space of `Z_ξ / Γ_ξ` has dimension
`dim X - dim M - dim Γ_ξ`, where the isotropy group has dimension `dim Γ - dim M - r_ξ` for the
anchor rank `r_ξ` at `ξ`. -/
theorem finrank_quotientModelSpace_isotropy :
    finrank ℝ (ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) =
      finrank ℝ EX - finrank ℝ E -
        (finrank ℝ E' - finrank ℝ E - IsLieGroupoid.anchorRank I J ξ) := by
  simp only [ProperSMul.finrank_quotientModelSpace, finrank_fin_fun]

omit [ProperSMul (Isotropy C ξ) {x : X // p x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X // p x = ξ}] in
include I J K in
/-- The isotropy quotient of every fibre is second countable when `X` is. -/
theorem secondCountableTopology_isotropyQuotient [SecondCountableTopology X] :
    SecondCountableTopology (GroupoidAction.IsotropyQuotient C p ξ) := by
  have := continuousSMul_isotropy I J (K := K) (p := p) (ξ := ξ)
  have : SecondCountableTopology {x : X // p x = ξ} :=
    inferInstanceAs (SecondCountableTopology ({x | p x = ξ} : Set X))
  exact ContinuousConstSMul.secondCountableTopology

/-! ### The orbit projection -/

/-- **The orbit projection onto the isotropy quotient is a smooth submersion.** In particular a
map out of `Z_ξ / Γ_ξ` is smooth exactly when its composite with the projection is
(`Manifold.IsSubmersion.contMDiff_comp_iff`). -/
theorem isSubmersion_quotientMk_isotropy :
    letI := fiberChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ
    IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) ∞
      (Quotient.mk'' : {x : X // p x = ξ} → GroupoidAction.IsotropyQuotient C p ξ) := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  obtain ⟨_, _, _⟩ := quotient_hypotheses I J hξ
  exact ProperSMul.isSubmersion_quotientMk

/-- **The vertical directions of the orbit projection are the orbit directions.** The kernel of
the differential at `z` of the projection `Z_ξ → Z_ξ / Γ_ξ` is the tangent space of the orbit of
`z`, the range of the differential at the unit of the orbit map `h ↦ h · z` of the isotropy
group. -/
theorem ker_mfderiv_quotientMk_isotropy (z : {x : X // p x = ξ}) :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := fiberChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      (Quotient.mk'' : {x : X // p x = ξ} → GroupoidAction.IsotropyQuotient C p ξ) z).ker =
      LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
        (fun h : Isotropy C ξ ↦ h • z) 1).toLinearMap := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  obtain ⟨hlie, _, _⟩ := quotient_hypotheses I J hξ
  have : LieGroup
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
        IsLieGroupoid.anchorRank I J ξ) → ℝ) (minSmoothness ℝ 3) (Isotropy C ξ) :=
    hlie.of_le (by simp)
  have h := range_mfderiv_smul_const
    (I := 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
      IsLieGroupoid.anchorRank I J ξ) → ℝ))
    (I' := 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) z (1 : Isotropy C ξ)
  rw [one_smul] at h
  exact (ProperSMul.ker_mfderiv_quotientMk z).trans h.symm

/-! ### Descent -/

/-- **Smooth descent to the isotropy quotient.** For `m ≤ ∞`, the descent
`TauCeti.GroupoidAction.isotropyQuotientLift F hF` of a function `F` on the fibre over `ξ`,
invariant under the arrows `ξ ⟶ ξ`, is `C^m` on `Z_ξ / Γ_ξ` exactly when `F` is `C^m` on the
fibre. -/
theorem contMDiff_isotropyQuotientLift_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {m : ℕ∞ω} (hm : m ≤ ∞) {F : {x : X // p x = ξ} → N}
    {hF : ∀ (f : ξ ⟶ ξ) x, F (GroupoidAction.fiberMap f x) = F x} :
    letI := fiberChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ
    ContMDiff
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) IN m
      (GroupoidAction.isotropyQuotientLift F hF) ↔
      ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) IN m F := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  obtain ⟨_, _, _⟩ := quotient_hypotheses I J hξ
  -- The descent along the arrows `ξ ⟶ ξ` is the descent along the isotropy group.
  have hinv : ∀ (g : Isotropy C ξ) x, F (g • x) = F x := fun g x ↦ by
    induction g using Isotropy.induction_on with
    | hom f => rw [← GroupoidAction.fiberMap_eq_smul, hF]
  rw [← GroupoidAction.eq_isotropyQuotientLift F hF (MulAction.orbitRelQuotientLift F hinv)
    fun x ↦ MulAction.orbitRelQuotientLift_mk x]
  exact ProperSMul.contMDiff_orbitRelQuotientLift_iff
    (I := 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
      IsLieGroupoid.anchorRank I J ξ) → ℝ)) hm

/-! ### Arrows act by diffeomorphisms -/

variable {η : C} (hη : IsRegularValue K I p η) [ProperSMul (Isotropy C η) {x : X // p x = η}]
  [IsCancelSMul (Isotropy C η) {x : X // p x = η}]

/-- The map `[x] ↦ [f · x]` of isotropy quotients induced by an arrow `f : ξ ⟶ η` between regular
values with free proper isotropy actions is smooth. -/
private theorem contMDiff_isotropyQuotientEquiv (f : ξ ⟶ η) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    ContMDiff
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J η) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) ∞
      (GroupoidAction.isotropyQuotientEquiv (p := p) f) := by
  let := fiberChartedSpace I J hξ
  let := fiberChartedSpace I J hη
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hη
  rw [← (isSubmersion_quotientMk_isotropy I J hξ).contMDiff_comp_iff Quotient.mk_surjective le_rfl]
  -- On representatives the map is the transport `x ↦ f · x` between the two fibres.
  have h : (GroupoidAction.isotropyQuotientEquiv (p := p) f ∘ Quotient.mk'') =
      (Quotient.mk'' : {x : X // p x = η} → GroupoidAction.IsotropyQuotient C p η) ∘
        GroupoidAction.fiberMap f :=
    funext fun x ↦ GroupoidAction.isotropyQuotientEquiv_mk f x
  rw [h]
  exact (isSubmersion_quotientMk_isotropy I J hη).contMDiff.comp (contMDiff_fiberMap I J f hξ hη)

/-- **Arrows act by diffeomorphisms between isotropy quotients.** For an arrow `f : ξ ⟶ η`
between two regular values of the anchor at which the isotropy groups act freely and properly,
the bijection `[x] ↦ [f · x]` (`TauCeti.GroupoidAction.isotropyQuotientEquiv`) is a
diffeomorphism `Z_ξ / Γ_ξ ≃ Z_η / Γ_η`, with inverse induced by `f⁻¹`. -/
def isotropyQuotientDiffeomorph (f : ξ ⟶ η) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    GroupoidAction.IsotropyQuotient C p ξ ≃ₘ^∞⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J η) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))⟯
      GroupoidAction.IsotropyQuotient C p η :=
  letI := isotropyQuotientChartedSpace I J hξ
  letI := isotropyQuotientChartedSpace I J hη
  { toEquiv := GroupoidAction.isotropyQuotientEquiv f
    contMDiff_toFun := contMDiff_isotropyQuotientEquiv I J hξ hη f
    contMDiff_invFun := by
      rw [GroupoidAction.isotropyQuotientEquiv_symm]
      exact contMDiff_isotropyQuotientEquiv I J hη hξ (inv f) }

/-- The diffeomorphism induced by an arrow is the bijection `[x] ↦ [f · x]` of orbit spaces. -/
@[simp]
theorem coe_isotropyQuotientDiffeomorph (f : ξ ⟶ η) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    ⇑(isotropyQuotientDiffeomorph I J hξ hη f) = GroupoidAction.isotropyQuotientEquiv f :=
  (rfl)

/-- The inverse of the diffeomorphism induced by `f` is induced by `f⁻¹`. -/
theorem coe_isotropyQuotientDiffeomorph_symm (f : ξ ⟶ η) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    ⇑(isotropyQuotientDiffeomorph I J hξ hη f).symm =
      GroupoidAction.isotropyQuotientEquiv (p := p) (inv f) := by
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hη
  exact congrArg
    (fun e : GroupoidAction.IsotropyQuotient C p η ≃ GroupoidAction.IsotropyQuotient C p ξ ↦ ⇑e)
    (GroupoidAction.isotropyQuotientEquiv_symm (p := p) f)

/-- The inverse of the diffeomorphism induced by `f` is the diffeomorphism induced by `f⁻¹`. -/
@[simp]
theorem isotropyQuotientDiffeomorph_symm (f : ξ ⟶ η) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    (isotropyQuotientDiffeomorph I J hξ hη f).symm =
      isotropyQuotientDiffeomorph I J hη hξ (inv f) := by
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hη
  ext q
  simp [coe_isotropyQuotientDiffeomorph_symm]

/-- The diffeomorphism induced by an arrow `ξ ⟶ η` does not depend on the arrow. -/
theorem isotropyQuotientDiffeomorph_eq (f f' : ξ ⟶ η) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    isotropyQuotientDiffeomorph I J hξ hη f = isotropyQuotientDiffeomorph I J hξ hη f' := by
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hη
  ext q
  simp [GroupoidAction.isotropyQuotientEquiv_eq f f']

/-- The identity arrow induces the identity diffeomorphism. -/
@[simp]
theorem isotropyQuotientDiffeomorph_id :
    letI := isotropyQuotientChartedSpace I J hξ
    isotropyQuotientDiffeomorph I J hξ hξ (𝟙 ξ) = Diffeomorph.refl _ _ _ := by
  let := isotropyQuotientChartedSpace I J hξ
  ext q
  simp [GroupoidAction.isotropyQuotientEquiv_id]

/-- A composite arrow induces the composite diffeomorphism. -/
theorem isotropyQuotientDiffeomorph_comp {ζ : C} (hζ : IsRegularValue K I p ζ)
    [ProperSMul (Isotropy C ζ) {x : X // p x = ζ}] [IsCancelSMul (Isotropy C ζ) {x : X // p x = ζ}]
    (f : ξ ⟶ η) (g : η ⟶ ζ) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hη
    letI := isotropyQuotientChartedSpace I J hζ
    isotropyQuotientDiffeomorph I J hξ hζ (f ≫ g) =
      (isotropyQuotientDiffeomorph I J hξ hη f).trans
        (isotropyQuotientDiffeomorph I J hη hζ g) := by
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hη
  let := isotropyQuotientChartedSpace I J hζ
  ext q
  simp [GroupoidAction.isotropyQuotientEquiv_comp]

end IsLieGroupoidAction

/-! ### Equivariant maps -/

namespace GroupoidAction.IsEquivariant

open IsLieGroupoidAction

variable {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [L.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold L ∞ Y] {p : X → C} {p' : Y → C} [GroupoidAction C p]
  [GroupoidAction C p'] [IsLieGroupoidAction I J K p] [IsLieGroupoidAction I J L p'] {ξ : C}

/-- **Equivariant maps carry orbit directions to orbit directions.** For an equivariant map `φ`
differentiable at a point `z` over a common regular value `ξ` of the two anchors, the differential
at `z` of the restriction of `φ` to the fibres over `ξ` carries the orbit direction
`d(h ↦ h · z)_1 u` of the isotropy group to the orbit direction `d(h ↦ h · φ z)_1 u`. -/
theorem mfderiv_fiberRestrict_mfderiv_smul {φ : X → Y} (hφ : IsEquivariant p p' φ)
    (hξ : IsRegularValue K I p ξ) (hξ' : IsRegularValue L I p' ξ) (z : {x : X // p x = ξ})
    (hφz : MDifferentiableAt K L φ z)
    (u : letI := IsLieGroupoid.isotropyChartedSpace I J ξ
      TangentSpace
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ) (1 : Isotropy C ξ)) :
    letI := IsLieGroupoid.isotropyChartedSpace I J ξ
    letI := fiberChartedSpace I J hξ
    letI := fiberChartedSpace I J hξ'
    mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EY - finrank ℝ E) → ℝ) (hφ.fiberRestrict ξ) z
        (mfderiv
          𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
            IsLieGroupoid.anchorRank I J ξ) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) (fun h : Isotropy C ξ ↦ h • z) 1 u) =
      mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ EY - finrank ℝ E) → ℝ)
        (fun h : Isotropy C ξ ↦ h • hφ.fiberRestrict ξ z) 1 u := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := fiberChartedSpace I J hξ
  let := fiberChartedSpace I J hξ'
  have hcomp := mfderiv_comp_apply_of_eq (1 : Isotropy C ξ)
    (hφ.mdifferentiableAt_fiberRestrict I J hξ hξ' hφz)
    (mdifferentiableAt_smul_const_isotropy I J hξ z) (one_smul (Isotropy C ξ) z) u
  -- The restriction of `φ` intertwines the orbit maps of `z` and of `φ z`.
  have hfun : hφ.fiberRestrict ξ ∘ (fun h : Isotropy C ξ ↦ h • z) =
      fun h ↦ h • hφ.fiberRestrict ξ z :=
    funext fun h ↦ hφ.fiberRestrict_smul h z
  rw [hfun] at hcomp
  exact hcomp.symm

variable [ProperSMul (Isotropy C ξ) {x : X // p x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X // p x = ξ}]
  [ProperSMul (Isotropy C ξ) {y : Y // p' y = ξ}]
  [IsCancelSMul (Isotropy C ξ) {y : Y // p' y = ξ}]

/-- **Equivariant maps are smooth between isotropy quotients.** Let `φ : X → Y` be equivariant for
smooth actions of a Lie groupoid on `p : X → C` and `p' : Y → C`, and let `ξ` be a regular value of
both anchors at which the isotropy group `Γ_ξ` acts freely and properly on both fibres. If `φ` is
`C^n`, for `n ≤ ∞`, then so is the induced map `[x] ↦ [φ x]` from `p⁻¹(ξ) / Γ_ξ` to
`p'⁻¹(ξ) / Γ_ξ`. -/
theorem contMDiff_isotropyQuotientMap {φ : X → Y} (hφ : IsEquivariant p p' φ) {n : ℕ∞ω}
    (hn : n ≤ ∞) (hφn : ContMDiff K L n φ) (hξ : IsRegularValue K I p ξ)
    (hξ' : IsRegularValue L I p' ξ) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ'
    ContMDiff
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ))
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EY - finrank ℝ E) → ℝ)) n
      (hφ.isotropyQuotientMap ξ) := by
  let := fiberChartedSpace I J hξ
  let := fiberChartedSpace I J hξ'
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hξ'
  rw [← (isSubmersion_quotientMk_isotropy I J hξ).contMDiff_comp_iff Quotient.mk''_surjective hn,
    hφ.isotropyQuotientMap_comp_quotientMk]
  exact ((isSubmersion_quotientMk_isotropy I J hξ').contMDiff.of_le hn).comp
    (hφ.contMDiff_fiberRestrict I J hn hφn hξ hξ')

variable {e : X ≃ₘ⟮K, L⟯ Y}

/-- **Equivariant diffeomorphisms induce diffeomorphisms of isotropy quotients.** Let `e` be a
diffeomorphism equivariant for smooth actions of a Lie groupoid on `p : X → C` and `p' : Y → C`, and
let `ξ` be a regular value of both anchors at which the isotropy group `Γ_ξ` acts freely and
properly on both fibres. Then `[x] ↦ [e x]` is a diffeomorphism from `p⁻¹(ξ) / Γ_ξ` to
`p'⁻¹(ξ) / Γ_ξ`, with inverse induced by `e⁻¹`. -/
def isotropyQuotientDiffeomorph (he : IsEquivariant p p' e) (hξ : IsRegularValue K I p ξ)
    (hξ' : IsRegularValue L I p' ξ) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ'
    IsotropyQuotient C p ξ ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EX - finrank ℝ E) → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) -
          IsLieGroupoid.anchorRank I J ξ) → ℝ)
        (Fin (finrank ℝ EY - finrank ℝ E) → ℝ))⟯
      IsotropyQuotient C p' ξ :=
  letI := isotropyQuotientChartedSpace I J hξ
  letI := isotropyQuotientChartedSpace I J hξ'
  { toEquiv := isotropyQuotientCongr (e := e.toEquiv) he ξ
    contMDiff_toFun := by
      rw [coe_isotropyQuotientCongr]
      exact he.contMDiff_isotropyQuotientMap I J le_rfl e.contMDiff hξ hξ'
    contMDiff_invFun := by
      rw [isotropyQuotientCongr_symm, coe_isotropyQuotientCongr]
      exact contMDiff_isotropyQuotientMap I J _ le_rfl e.symm.contMDiff hξ' hξ }

/-- The diffeomorphism of isotropy quotients induced by an equivariant diffeomorphism `e` is the
map `[x] ↦ [e x]`. -/
@[simp]
theorem coe_isotropyQuotientDiffeomorph (he : IsEquivariant p p' e)
    (hξ : IsRegularValue K I p ξ) (hξ' : IsRegularValue L I p' ξ) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ'
    ⇑(he.isotropyQuotientDiffeomorph I J hξ hξ') = he.isotropyQuotientMap ξ :=
  coe_isotropyQuotientCongr (e := e.toEquiv) he ξ

/-- The inverse of the diffeomorphism of isotropy quotients induced by an equivariant
diffeomorphism `e` is induced by `e⁻¹`. -/
@[simp]
theorem isotropyQuotientDiffeomorph_symm (he : IsEquivariant p p' e)
    (hξ : IsRegularValue K I p ξ) (hξ' : IsRegularValue L I p' ξ) :
    letI := isotropyQuotientChartedSpace I J hξ
    letI := isotropyQuotientChartedSpace I J hξ'
    (he.isotropyQuotientDiffeomorph I J hξ hξ').symm =
      isotropyQuotientDiffeomorph I J (e := e.symm)
        (IsEquivariant.symm (e := e.toEquiv) he) hξ' hξ := by
  let := isotropyQuotientChartedSpace I J hξ
  let := isotropyQuotientChartedSpace I J hξ'
  exact Diffeomorph.toEquiv_injective (isotropyQuotientCongr_symm (e := e.toEquiv) he ξ)

end GroupoidAction.IsEquivariant

end TauCeti
