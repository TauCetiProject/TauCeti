/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Local potentials of connection forms

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), a one-form on the charted total space
`TauCeti.ManifoldTotalSpace G P` with values in the Lie algebra `𝔤`. Pulled back along a local
section `s` of `P`, it becomes the **local potential** `s^* A`, a `𝔤`-valued one-form on the base.
This file proves how the local potential changes with the section, that the potential along
one section through a point determines the connection over that point, and that conversely local
potentials which transform correctly glue to a unique connection form.

**The transformation law.** If the section `s` is changed to `s · g` by a map `g` into `G`, the
potential changes by

`(s · g)^* A = Ad(g⁻¹) (s^* A) + g^* θ`,

where `θ` is the left Maurer–Cartan form of `G` (`TauCeti.leftMaurerCartanForm`), so that
`g^* θ = g⁻¹ dg` for a matrix group
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply`). The
law holds for maps `s` and `g` defined on any manifold, not only for sections over the base. The
derivative of `y ↦ s y · g y` is `d(R_g) (ds v) + (θ (dg v))♯` by the Leibniz rule for a right
action (`TauCeti.mfderiv_op_smul_apply`); equivariance of `A` turns the first term into
`Ad(g⁻¹) (A (ds v))`, and reproduction `A(ξ♯) = ξ` evaluates the second. For a commutative group
the adjoint action is trivial and the law reads `(s · g)^* A = s^* A + g^* θ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_of_isMulCommutative`); for the
circle and `g = exp (i φ)` this is the familiar change `A + i dφ` of an abelian gauge potential.
Applied with `s` the identity of the total space and `g` a smooth map `u : P → G`, the same
theorem computes the pullback of `A` by the map `p ↦ p · u(p)`, which for an equivariant `u` is
a gauge transformation. Since the pullback at a point depends only on the map near that point
(`Filter.EventuallyEq.mpullback_eq`), the law holds as well for any second map `s'` equal to `s · g`
near the point, which is how it is read for two local sections over overlapping open sets.

**Uniqueness.** A connection form is determined over a point `b` of the base by its local
potential at `b` along one section through `b`. At the point `s b` every tangent vector `w` is
`ds (dπ w)` plus a vertical vector `ξ♯`, since `π ∘ s = id` near `b`
(`TauCeti.PrincipalBundle.exists_eq_mfderiv_add_rightFundamentalVectorField`), so
`A (w) = (s^* A)(dπ w) + ξ`, and equivariance carries this to the whole fibre over `b`, which is
the orbit of `s b`. Hence two connection forms whose potentials along `s` agree at `b` agree at
every point of the fibre over `b`
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_of_mpullback_apply_eq`).

**Gluing.** Conversely, let `σ i` be sections, smooth over open sets `U i` covering the base, and
`a i` smooth `𝔤`-valued one-forms on `U i` with `a j - g^* θ = Ad(g⁻¹) (a i)` wherever
`σ j = σ i · g`. Then there is exactly one connection form with local potential `a i` along each
`σ i` (`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`). Over `U i`, a point
is `x = σ i (π x) · h(x)` for the relative fibre coordinate `h`, the division map
`TauCeti.PrincipalBundle.division` from `σ i (π x)` to `x`, which is smooth, and

`A_i = Ad(h⁻¹) (π^* a i) + h^* θ`

is a connection form there, by the same computation as for the transformation law: `dπ` kills
fundamental vector fields, `h` carries them to left-invariant vector fields and intertwines the
right actions. Its pullback along `σ j` at a point `b` of `U i ∩ U j` is
`Ad(g⁻¹) (a i) + g^* θ = a j`, where `g = h ∘ σ j` is the transition from `σ i` to `σ j`.
A smooth partition of unity on the base, subordinate to the sets `U i`, glues the forms `A_i` as in
the existence of connection forms
(`TauCeti.PrincipalBundle.isConnectionForm_of_apply_eq_sum_finsupport_smul` and
`TauCeti.isSmoothForm_sum_finsupport_smul`): the weights add up to `1`, so reproduction and the
prescribed potentials survive, and they are invariant under the action, so equivariance does.
Uniqueness is the previous paragraph. For the abelian group `U(1)` these are the local potentials
`a i` of a Hermitian connection with `a j = a i + i dφ_ij` on overlaps.

## Main definitions

* `TauCeti.PrincipalBundle.localPotential A x`: the pullback of a one-form `A` along the preferred
  section of `P` at `x`, at the point `x`.
* `TauCeti.PrincipalBundle.relCoord`: the fibre coordinate `h(x) = division G (σ (π x)) x` of `x`
  relative to a section `σ`.
* `TauCeti.PrincipalBundle.roughSectionConnectionForm`: the rough one-form
  `Ad(h⁻¹) (π^* a) + h^* θ` associated to a section `σ` and base one-form `a`.
* `TauCeti.PrincipalBundle.sectionConnectionForm`: for a globally smooth section `σ` and smooth
  base one-form `a`, `roughSectionConnectionForm` packaged as a `SmoothForm`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply`: the
  transformation law `(s · g)^* A = Ad(g⁻¹) (s^* A) + g^* θ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_sub_mpullback_apply`: the same law for
  a local section `s = s₀ g` written in the preferred section `s₀`
  (`TauCeti.PrincipalBundle.preferredSection`), the point with coordinate `1` in the preferred
  trivialization.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_of_mpullback_apply_eq`: a connection form is
  determined over a point by its local potential there.
* `TauCeti.PrincipalBundle.isConnectionForm_sectionConnectionForm`,
  `TauCeti.PrincipalBundle.mpullback_sectionConnectionForm`, and
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_sectionConnectionForm_of_mpullback_eq`: for a
  globally smooth section `σ`, `sectionConnectionForm` is the unique connection form with local
  potential `a` along `σ`.
* `TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`: local potentials which
  transform correctly glue to a unique connection form.
* `TauCeti.ManifoldTotalSpace.mpullback_fiberwiseMap_section_apply` and
  `TauCeti.ManifoldTotalSpace.mpullback_apply_of_mpullback_eq_mapCoeff`: for a smooth fibrewise map
  `f : P → Q`, the local potential along `f ∘ s` of a one-form `A'` on `Q` is the potential of
  `f^* A'` along `s`, so it is `N (s^* A)` if `f^* A' = N ∘ A`. These hold for all smooth fibre
  bundles.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1, Proposition 1.4 (the local form of a connection and its transformation law).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.4 (local descriptions of principal connections, and their gluing).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (fiberwiseMap fiberwiseMap_homeomorph homeomorph proj
  proj_homeomorph proj_smul)

namespace TauCeti.ManifoldTotalSpace

section LocalPotential

/-! ### Local potentials along the image of a section

These statements use only the smooth fibre bundles, not the actions of the structure groups. -/

variable {B F F' : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {P : B → Type*} [TopologicalSpace (TotalSpace F P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle F P] [ContMDiffFiberBundle ∞ F P IB IF]
  {EF' : Type*} [NormedAddCommGroup EF'] [NormedSpace ℝ EF']
  {HF' : Type*} [TopologicalSpace HF'] {IF' : ModelWithCorners ℝ EF' HF'}
  [TopologicalSpace F'] [ChartedSpace HF' F'] [IsManifold IF' ∞ F']
  {Q : B → Type*} [TopologicalSpace (TotalSpace F' Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle F' Q] [ContMDiffFiberBundle ∞ F' Q IB IF']
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : ∀ b, P b → Q b}
  {hf : ContMDiff (IB.prod IF) (IB.prod IF') ∞ (fiberwiseMap (F := F) (F' := F') f)}

/-- **The local potential along `f ∘ s`.** For a section `s` of `P` differentiable at `b`, the
pullback of a form `η` on `Q` along the section `f ∘ s` of `Q` is, at `b`, the pullback along `s`
of `f^* η`. -/
theorem mpullback_fiberwiseMap_section_apply
    (η : SmoothForm (IB.prod IF') (ManifoldTotalSpace F' Q) V 1) {s : ∀ b, P b} {b : B}
    (hs : MDifferentiableAt IB (IB.prod IF) (fun y ↦ homeomorph F P ⟨y, s y⟩) b) :
    mpullback (F := V) IB (IB.prod IF') (fun y ↦ homeomorph F' Q ⟨y, f y (s y)⟩) η.val b =
      mpullback (F := V) IB (IB.prod IF) (fun y ↦ homeomorph F P ⟨y, s y⟩)
        (SmoothForm.mpullback _ hf η).val b := by
  have hfun : (fun y ↦ homeomorph F' Q ⟨y, f y (s y)⟩) =
      fiberwiseMap (F := F) (F' := F') f ∘ fun y ↦ homeomorph F P ⟨y, s y⟩ :=
    funext fun y ↦ (fiberwiseMap_homeomorph f ⟨y, s y⟩).symm
  rw [hfun, mpullback_comp_at hs ((hf _).mdifferentiableAt (by simp)),
    SmoothForm.coe_mpullback]

/-- **Local potentials of related forms.** Let `f : P → Q` be a smooth fibrewise map, and let `A`
on `P` and `A'` on `Q` be one-forms with `f^* A' = N ∘ A` for a continuous linear map `N` of the
coefficients. For a section `s` of `P` differentiable at `b`, the local potential of `A'` along
`f ∘ s` at `b` is `N` applied to the local potential of `A` along `s`. -/
theorem mpullback_apply_of_mpullback_eq_mapCoeff
    {A' : SmoothForm (IB.prod IF') (ManifoldTotalSpace F' Q) V 1}
    {A : SmoothForm (IB.prod IF) (ManifoldTotalSpace F P) W 1} {N : W →L[ℝ] V}
    (h : SmoothForm.mpullback _ hf A' = SmoothForm.mapCoeff N A) {s : ∀ b, P b} {b : B}
    (hs : MDifferentiableAt IB (IB.prod IF) (fun y ↦ homeomorph F P ⟨y, s y⟩) b)
    (v : TangentSpace IB b) :
    TauCeti.mpullback (F := V) IB (IB.prod IF') (fun y ↦ homeomorph F' Q ⟨y, f y (s y)⟩)
        A'.val b ![v] =
      N (TauCeti.mpullback (F := W) IB (IB.prod IF) (fun y ↦ homeomorph F P ⟨y, s y⟩)
        A.val b ![v]) := by
  rw [mpullback_fiberwiseMap_section_apply (hf := hf) A' hs, h, SmoothForm.coe_mapCoeff,
    TauCeti.mpullback_mapCoeff, RoughForm.mapCoeff_apply]

end LocalPotential

end TauCeti.ManifoldTotalSpace

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-! ### The local potential along the preferred section -/

/-- The local potential of a `𝔤`-valued one-form `A` along the preferred section of `P` at `x`,
at the point `x`, as a linear map on the tangent space. -/
def localPotential (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x : B) :
    EB →L[ℝ] EG :=
  (SmoothForm.degreeOneEquiv A (preferredSection G P x x)).comp
    (mfderiv IB (IB.prod IG) (preferredSection G P x) x)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The local potential of `A` at `x` is the value at `x` of the pullback of `A` along the preferred
section of `P` at `x`. -/
theorem localPotential_apply (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x : B) (v : TangentSpace IB x) :
    localPotential A x v =
      mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x) A.val x
        ![v] := by
  rw [mpullback_apply_one]
  exact SmoothForm.degreeOneEquiv_apply_apply_vec A _ _

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The transformation law -/

/-- **The transformation law of local potentials.** Let `A` be a connection form, and `s` and `g`
maps from a manifold into the total space and into the structure group, differentiable at `x`.
The pullback of `A` along `y ↦ s y · g y` satisfies

`(s · g)^* A - g^* θ = Ad(g⁻¹) (s^* A)`

at `x`, where `θ` is the left Maurer–Cartan form, so `g^* θ = g⁻¹ dg` for a matrix group. For a
local section `s` of the bundle this is the change `(s · g)^* A = Ad(g⁻¹) (s^* A) + g^* θ` of the
local potential `s^* A` under the change of section `s ↦ s · g`. -/
theorem mpullback_op_smul_apply_sub_mpullback_apply (hA : IsConnectionForm A)
    {s : M → ManifoldTotalSpace G P} {g : M → G} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IG) s x) (hg : MDifferentiableAt IM IG g x)
    (v : TangentSpace IM x) :
    mpullback (F := EG) IM (IB.prod IG) (fun y ↦ op (g y) • s y) A.val x ![v] -
        mpullback (F := EG) IM IG g (leftMaurerCartanForm IG G).val x ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (g x)⁻¹
        (mpullback (F := EG) IM (IB.prod IG) s A.val x ![v]) := by
  have hact : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG)
      (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) (s x, g x) :=
    (contMDiff_op_smul (n := 1) _).mdifferentiableAt one_ne_zero
  rw [mpullback_apply_one, mpullback_apply_one, mpullback_apply_one,
    mfderiv_op_smul_apply hact hs hg, ← leftMaurerCartanForm_apply,
    ContinuousAlternatingMap.vecCons_add, hA.apply_mfderiv_op_smul]
  -- By reproduction, `A` takes the value `θ (dg v)` on the vertical term.
  have hθ : A.val (op (g x) • s x) ![rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG)
      ((leftMaurerCartanForm IG G).val (g x) ![mfderiv IM IG g x v]) (op (g x) • s x)] =
      (leftMaurerCartanForm IG G).val (g x) ![mfderiv IM IG g x v] :=
    hA.apply_rightFundamentalVectorField _ _
  rw [hθ]
  exact add_sub_cancel_right _ _

/-- **The transformation law for a commutative structure group.** When `G` is commutative its
adjoint action is trivial, and the pullback of a connection form `A` along `y ↦ s y · g y` is
`(s · g)^* A = s^* A + g^* θ`. -/
theorem mpullback_op_smul_apply_of_isMulCommutative [IsMulCommutative G]
    (hA : IsConnectionForm A) {s : M → ManifoldTotalSpace G P} {g : M → G} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IG) s x) (hg : MDifferentiableAt IM IG g x)
    (v : TangentSpace IM x) :
    mpullback (F := EG) IM (IB.prod IG) (fun y ↦ op (g y) • s y) A.val x ![v] =
      mpullback (F := EG) IM (IB.prod IG) s A.val x ![v] +
        mpullback (F := EG) IM IG g (leftMaurerCartanForm IG G).val x ![v] := by
  rw [← sub_eq_iff_eq_add, hA.mpullback_op_smul_apply_sub_mpullback_apply hs hg,
    Lie.adjointContinuousLinearMap_eq_id]
  -- The identity of the Lie algebra applied to a value in the model space `EG`.
  rfl

/-- **The local potential along a local section.** Let `A` be a connection form, and `s` a local
section of `P` differentiable at `x`, so that near `x` it is `s = s₀ g` with `s₀` the preferred
section at `x` and `g` the coordinate of `s` in the preferred trivialization at `x`
(`TauCeti.PrincipalBundle.eventuallyEq_op_smul_preferredSection`). Then at `x`,
`s^* A - g^* θ = Ad(g⁻¹) (s₀^* A)`. -/
theorem mpullback_apply_sub_mpullback_apply (hA : IsConnectionForm A) {s : ∀ y, P y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x) (v : TangentSpace IB x) :
    mpullback (F := EG) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v] -
      mpullback (F := EG) IB IG (fun y ↦ (trivializationAt G P x ⟨y, s y⟩).2)
        (leftMaurerCartanForm IG G).val x ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (trivializationAt G P x ⟨x, s x⟩).2⁻¹
        (mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x) A.val x ![v]) := by
  have h := hA.mpullback_op_smul_apply_sub_mpullback_apply
    (mdifferentiableAt_preferredSection (IB := IB) (IG := IG) x)
    (ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd (IF := IG) hs) v
  rwa [← (eventuallyEq_op_smul_preferredSection s x).mpullback_eq] at h

/-! ### Uniqueness -/

/-- **A connection form is determined by a local potential.** Let `s` be a map from the base into
the total space which is a section near `b` and differentiable at `b`. If two connection forms
have the same local potential `s^* A = s^* A'` at `b`, they agree at every point of the fibre over
`b`. -/
theorem apply_eq_of_mpullback_apply_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {s : B → ManifoldTotalSpace G P} {b : B} (hs : MDifferentiableAt IB (IB.prod IG) s b)
    (hsec : (fun y ↦ ((ManifoldTotalSpace.homeomorph G P).symm (s y)).proj) =ᶠ[𝓝 b] id)
    (heq : ∀ v : TangentSpace IB b, mpullback (F := EG) IB (IB.prod IG) s A.val b ![v] =
      mpullback (F := EG) IB (IB.prod IG) s A'.val b ![v])
    {x : ManifoldTotalSpace G P} (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj = b) :
    A.val x = A'.val x := by
  -- The two forms agree at `s b`, on the image of `ds` by hypothesis and on vertical vectors by
  -- reproduction.
  have hsb (w : TangentSpace (IB.prod IG) (s b)) : A.val (s b) ![w] = A'.val (s b) ![w] := by
    obtain ⟨ξ, hξ⟩ := exists_eq_mfderiv_add_rightFundamentalVectorField hs hsec w
    rw [hξ, ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_add,
      hA.apply_rightFundamentalVectorField, hA'.apply_rightFundamentalVectorField]
    congr 1
    exact (mpullback_apply_one _ _ _ _).symm.trans ((heq _).trans (mpullback_apply_one _ _ _ _))
  -- The point `x` lies in the fibre over `b`, so it is `s b · g` for some `g`.
  obtain ⟨g, rfl⟩ : ∃ g : G, op g • s b = x :=
    exists_op_smul_eq_of_proj_eq (hsec.self_of_nhds.trans hx.symm)
  -- Equivariance carries the agreement at `s b` to `s b · g`: every tangent vector there is the
  -- right translate of a tangent vector at `s b`.
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  have hw := (ContMDiffConstSMul.mfderiv_smul_mfderiv_inv_smul (I := IB.prod IG) (n := 1)
    one_ne_zero (op g) (s b) rfl (w 0)).symm
  have hw' : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  rw [hw', hw]
  exact (hA.apply_mfderiv_op_smul g (s b) _).trans
    ((congrArg _ (hsb _)).trans (hA'.apply_mfderiv_op_smul g (s b) _).symm)

end IsConnectionForm

/-! ### Gluing local potentials -/

section Gluing

/-- The fibre coordinate of `x` relative to the section `σ`: the element `h` of the group with
`x = σ (π x) · h`, the division map from `σ (π x)` to `x`. -/
def relCoord (σ : ∀ b, P b) (x : ManifoldTotalSpace G P) : G :=
  division G (σ ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
    ((ManifoldTotalSpace.homeomorph G P).symm x).snd

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Evaluating `relCoord σ` on `(b, p)` gives `division G (σ b) p`. -/
@[simp]
theorem relCoord_homeomorph (σ : ∀ b, P b) (b : B) (p : P b) :
    relCoord σ (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) = division G (σ b) p := by
  rw [relCoord, Homeomorph.symm_apply_apply]

/-- The relative fibre coordinate intertwines the right bundle action with right multiplication. -/
@[simp]
theorem relCoord_op_smul (σ : ∀ b, P b) (x : ManifoldTotalSpace G P) (g : G) :
    relCoord σ (op g • x) = relCoord σ x * g := by
  rw [relCoord, relCoord, ManifoldTotalSpace.homeomorph_symm_smul]
  exact division_smul_right _ _ g

variable {σ : ∀ b, P b} {U : Set B}

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Over an open set `U` on which the section `σ` is smooth, the relative fibre coordinate is
smooth. -/
theorem contMDiffAt_relCoord (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ U) :
    ContMDiffAt (IB.prod IG) IG ∞ (relCoord σ) x :=
  (contMDiffOn_division_section hσ).contMDiffAt
    ((hU.preimage (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds hx)

variable (IG) in
/-- The rough candidate connection form `Ad(h⁻¹) (π^* a) + h^* θ` associated to a section `σ` and
base one-form `a`, where `h = relCoord σ` is the relative fibre coordinate. For a globally smooth
section `σ` and smooth `a`, `sectionConnectionForm` packages this as a smooth connection form with
local potential `a`. -/
def roughSectionConnectionForm (σ : ∀ b, P b) (a : RoughForm IB B EG 1) :
    RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  RoughForm.wedgeWith (ContinuousLinearMap.id ℝ (EG →L[ℝ] EG))
      (RoughForm.ofFunction (IB.prod IG) fun x ↦
        -- `GroupLieAlgebra IG G` reduces to the model `EG`; the ascription exposes it.
        show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG) (relCoord σ x)⁻¹)
      (mpullback (IB.prod IG) IB (proj G P) a) +
    mpullback (IB.prod IG) IG (relCoord σ) (leftMaurerCartanForm IG G).val

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Pointwise evaluation of `roughSectionConnectionForm`: at `x` with relative fibre coordinate `h`,
`ω_x v = Ad(h⁻¹) ((π^* a)_x v) + (h^* θ)_x v`. -/
theorem roughSectionConnectionForm_apply (a : RoughForm IB B EG 1)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    roughSectionConnectionForm IG σ a x ![v] =
      HAdd.hAdd (α := EG) (β := EG)
        (Lie.adjointContinuousLinearMap (I := IG) (relCoord σ x)⁻¹
          (mpullback (F := EG) (IB.prod IG) IB (proj G P) a x ![v]))
        (mpullback (F := EG) (IB.prod IG) IG (relCoord σ)
          (leftMaurerCartanForm IG G).val x ![v]) := by
  have hcast :
      (![v] : Fin 1 → TangentSpace (IB.prod IG) x) ∘ Fin.cast (zero_add 1).symm = ![v] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [roughSectionConnectionForm, Pi.add_apply, _root_.add_apply,
    RoughForm.wedgeWith_apply_zero_left,
    RoughForm.ofFunction_apply, ContinuousLinearMap.id_apply, hcast]
  -- Both sides agree in the model space `EG`, which is definitionally `GroupLieAlgebra IG G`.
  rfl

/-- Over an open set `U` on which the section `σ` and the form `a` are smooth, the local
connection form is smooth. -/
theorem contMDiffAt_roughSectionConnectionForm (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U)
    {a : RoughForm IB B EG 1}
    (ha : ContMDiffOn IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b (a b)) U)
    {x : ManifoldTotalSpace G P} (hxU : proj G P x ∈ U) :
    ContMDiffAt (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun y ↦ TotalSpace.mk' ((EB × EG) [⋀^Fin 1]→L[ℝ] EG) y (roughSectionConnectionForm IG σ a y))
      x := by
  have hrel := contMDiffAt_relCoord hU hσ hxU
  -- The ascription reads `GroupLieAlgebra IG G` as the model `EG`.
  have hAd : ContMDiffAt (IB.prod IG) 𝓘(ℝ, EG →L[ℝ] EG) ∞
      (fun y ↦ show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG) (relCoord σ y)⁻¹) x :=
    (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp x hrel.inv
  have hpot := ContMDiffAt.mpullback_form (I := IB.prod IG) (I' := IB) (x := x)
    (f := proj G P) (ha.contMDiffAt (hU.mem_nhds hxU))
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x)
    (by simp)
  have hθ := ((leftMaurerCartanForm IG G).contMDiff (relCoord σ x)).mpullback_form hrel
    (by simp)
  exact ((contMDiffAt_ofFunction_iff.2 hAd).wedgeWith_form _ hpot).add_section hθ

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- At a point `x` where `relCoord σ` is differentiable, `roughSectionConnectionForm` reproduces the
generators of fundamental vector fields. -/
theorem roughSectionConnectionForm_apply_rightFundamentalVectorField (a : RoughForm IB B EG 1)
    {x : ManifoldTotalSpace G P} (hd : MDifferentiableAt (IB.prod IG) IG (relCoord σ) x)
    (ξ : GroupLieAlgebra IG G) :
    roughSectionConnectionForm IG σ a x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ := by
  rw [roughSectionConnectionForm_apply, mpullback_apply_one, mpullback_apply_one,
    mfderiv_proj_rightFundamentalVectorField,
    mfderiv_rightFundamentalVectorField_of_apply_op_smul hd (relCoord_op_smul σ x),
    leftMaurerCartanForm_apply_mulInvariantVectorField,
    -- `dπ` kills the fundamental vector field, so the potential is evaluated on the zero vector.
    ContinuousAlternatingMap.map_coord_zero _ (m := ![0]) 0 rfl]
  -- The adjoint operator is read as a linear map of the model space `EG`.
  have key (L : EG →L[ℝ] EG) (X : EG) : L 0 + X = X := by rw [map_zero, zero_add]
  exact key _ ξ

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- When `relCoord σ` is differentiable at both `x` and `op g • x`, `roughSectionConnectionForm` is
equivariant under right translation by `g`. -/
theorem roughSectionConnectionForm_apply_mfderiv_op_smul (a : RoughForm IB B EG 1)
    {x : ManifoldTotalSpace G P} (g : G) (hd : MDifferentiableAt (IB.prod IG) IG (relCoord σ) x)
    (hd' : MDifferentiableAt (IB.prod IG) IG (relCoord σ) (op g • x))
    (v : TangentSpace (IB.prod IG) x) :
    roughSectionConnectionForm IG σ a (op g • x)
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (roughSectionConnectionForm IG σ a x ![v]) := by
  have hsmul : MDifferentiableAt (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x :=
    (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero
  -- The base point is invariant under the action, so the potential term is pulled back along the
  -- same projection.
  have hproj_comp : proj G P ∘ (fun y ↦ op g • y) = proj G P := funext (proj_smul (op g))
  have hpot := mpullback_comp_at (F := EG) hsmul (ManifoldTotalSpace.mdifferentiableAt_proj _) a
  rw [hproj_comp] at hpot
  have hpot' : mpullback (F := EG) (IB.prod IG) IB (proj G P) a
        (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      mpullback (F := EG) (IB.prod IG) IB (proj G P) a x ![v] := by
    rw [← mpullback_apply_one (fun y ↦ op g • y), ← hpot]
  have hθ : mpullback (F := EG) (IB.prod IG) IG (relCoord σ) (leftMaurerCartanForm IG G).val
        (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹
        (mpullback (F := EG) (IB.prod IG) IG (relCoord σ) (leftMaurerCartanForm IG G).val x
          ![v]) := by
    rw [mpullback_apply_one, mpullback_apply_one,
      mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul g hd hd'
        (.of_forall fun y ↦ relCoord_op_smul σ y g),
      relCoord_op_smul σ x g, leftMaurerCartanForm_apply_mfderiv_mul_right]
  -- The adjoint operators are read as linear maps of the model space `EG`.
  have key (L₂ L₃ : EG →L[ℝ] EG) (X X' Y Y' : EG) (hX : X = X') (hY : Y = L₃ Y') :
      (L₃.comp L₂) X + Y = L₃ (L₂ X' + Y') := by
    rw [hX, hY, ContinuousLinearMap.comp_apply, map_add]
  rw [roughSectionConnectionForm_apply, roughSectionConnectionForm_apply,
    relCoord_op_smul σ x g, mul_inv_rev,
    Lie.adjointContinuousLinearMap_mul]
  exact key _ _ _ _ _ _ hpot' hθ

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **The local connection form has the prescribed potentials.** Let `σ` and `σ'` be sections,
smooth over open sets `U` and `U'`, and `a` and `a'` one-forms satisfying the transformation law
at `b ∈ U ∩ U'`. Then the pullback along `σ'` of the local connection form with potential `a`
along `σ` is `a'` at `b`. -/
theorem roughSectionConnectionForm_apply_mfderiv_of_sub_eq (hU : IsOpen U)
    (hσ : ContMDiffOn IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U)
    {U' : Set B} {σ' : ∀ b, P b} (hU' : IsOpen U')
    (hσ' : ContMDiffOn IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ' b⟩) U')
    {a a' : RoughForm IB B EG 1} {b : B} (hbU : b ∈ U) (hbU' : b ∈ U')
    (htrans : ∀ g : B → G, MDifferentiableAt IB IG g b → (∀ᶠ y in 𝓝 b, σ' y = op (g y) • σ y) →
      ∀ v : TangentSpace IB b,
        a' b ![v] - mpullback (F := EG) IB IG g (leftMaurerCartanForm IG G).val b ![v] =
          Lie.adjointContinuousLinearMap (I := IG) (g b)⁻¹ (a b ![v]))
    (v : TangentSpace IB b) :
    roughSectionConnectionForm IG σ a (ManifoldTotalSpace.homeomorph G P ⟨b, σ' b⟩)
        ![mfderiv IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ' y⟩) b v] =
      a' b ![v] := by
  set s' : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ' y⟩
  have hs'b : MDifferentiableAt IB (IB.prod IG) s' b :=
    (hσ'.contMDiffAt (hU'.mem_nhds hbU')).mdifferentiableAt (by simp)
  have hrel : MDifferentiableAt (IB.prod IG) IG (relCoord σ) (s' b) :=
    (contMDiffAt_relCoord hU hσ ((proj_homeomorph G b (σ' b)).symm ▸ hbU)).mdifferentiableAt
      (by simp)
  -- Along `σ'`, the relative fibre coordinate is the division map from `σ` to `σ'`, so `σ'` is
  -- `σ` translated by it.
  have hcomp : relCoord σ ∘ s' = fun y ↦ division G (σ y) (σ' y) :=
    funext fun y ↦ relCoord_homeomorph σ y (σ' y)
  have hsπ : proj G P ∘ s' = id :=
    funext fun y ↦ proj_homeomorph G y (σ' y)
  rw [roughSectionConnectionForm_apply, ← mpullback_apply_one s',
    ← mpullback_comp_at hs'b (ManifoldTotalSpace.mdifferentiableAt_proj _), hsπ,
    mpullback_id, ← mpullback_apply_one s', ← mpullback_comp_at hs'b hrel, hcomp,
    relCoord_homeomorph]
  have hg : MDifferentiableAt IB IG (fun y ↦ division G (σ y) (σ' y)) b := by
    rw [← hcomp]
    exact hrel.comp b hs'b
  exact (eq_add_of_sub_eq (htrans _ hg (.of_forall fun y ↦ (smul_division (σ y) (σ' y)).symm)
    v)).symm

variable (IG) in
/-- **The global connection form determined by a smooth global section `σ` and base one-form `a`**,
packaging `roughSectionConnectionForm IG σ a.val` as a `SmoothForm`. -/
def sectionConnectionForm (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (a : SmoothForm IB B EG 1) :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  ⟨roughSectionConnectionForm IG σ a.val, by
    have his : IsSmoothForm (IB.prod IG) ∞ (roughSectionConnectionForm (G := G) IG σ a.val) := by
      rw [isSmoothForm_def]
      intro x
      exact contMDiffAt_roughSectionConnectionForm (G := G) (P := P) isOpen_univ hσ.contMDiffOn
        a.contMDiff.contMDiffOn (mem_univ (proj G P x))
    exact his.mem_smoothBundleForms⟩

/-- The underlying rough form of `sectionConnectionForm` is `roughSectionConnectionForm`. -/
theorem sectionConnectionForm_val
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (a : SmoothForm IB B EG 1) :
    (sectionConnectionForm IG σ hσ a).val = roughSectionConnectionForm IG σ a.val :=
  (rfl)

/-- Pointwise evaluation of `sectionConnectionForm`: at `x` with relative fibre coordinate `h`,
`ω_x v = Ad(h⁻¹) ((π^* a)_x v) + (h^* θ)_x v`. -/
theorem sectionConnectionForm_apply
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (a : SmoothForm IB B EG 1) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    (sectionConnectionForm IG σ hσ a).val x ![v] =
      HAdd.hAdd (α := EG) (β := EG)
        (Lie.adjointContinuousLinearMap (I := IG) (relCoord σ x)⁻¹
          (mpullback (F := EG) (IB.prod IG) IB (proj G P) a.val x ![v]))
        (mpullback (F := EG) (IB.prod IG) IG (relCoord σ)
          (leftMaurerCartanForm IG G).val x ![v]) :=
  roughSectionConnectionForm_apply a.val x v

/-- `sectionConnectionForm IG σ hσ a` is a principal connection form on `P`. -/
theorem isConnectionForm_sectionConnectionForm
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (a : SmoothForm IB B EG 1) :
    IsConnectionForm (sectionConnectionForm IG σ hσ a) where
  apply_rightFundamentalVectorField x ξ :=
    roughSectionConnectionForm_apply_rightFundamentalVectorField a.val
      ((contMDiffAt_relCoord isOpen_univ hσ.contMDiffOn (mem_univ _)).mdifferentiableAt (by simp))
      ξ
  apply_mfderiv_op_smul g x v :=
    roughSectionConnectionForm_apply_mfderiv_op_smul a.val g
      ((contMDiffAt_relCoord isOpen_univ hσ.contMDiffOn (mem_univ _)).mdifferentiableAt (by simp))
      ((contMDiffAt_relCoord isOpen_univ hσ.contMDiffOn (mem_univ _)).mdifferentiableAt (by simp))
      v

/-- The pullback of `sectionConnectionForm IG σ hσ a` along `σ` is `a`. -/
@[simp]
theorem mpullback_sectionConnectionForm
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) hσ
      (sectionConnectionForm IG σ hσ a) = a := by
  refine SmoothBundleForm.ext_eval₁ fun b v ↦ ?_
  rw [SmoothForm.mpullback_apply_one, sectionConnectionForm_val]
  refine roughSectionConnectionForm_apply_mfderiv_of_sub_eq isOpen_univ hσ.contMDiffOn isOpen_univ
    hσ.contMDiffOn (mem_univ b) (mem_univ b) (fun g _ hg w ↦ ?_) v
  have h1 : g =ᶠ[𝓝 b] fun _ ↦ (1 : G) :=
    hg.mono fun y hy ↦ by
      have hd := division_eq_iff.mpr hy.symm
      simpa only [division_self] using hd.symm
  have hgb : g b = 1 := h1.self_of_nhds
  rw [h1.mpullback_eq, mpullback_const (hk := one_ne_zero), Pi.zero_apply, _root_.zero_apply,
    sub_zero, hgb, inv_one, Lie.adjointContinuousLinearMap_one]
  exact (ContinuousLinearMap.id_apply (R₁ := ℝ) (a.val b ![w])).symm

/-- **Every connection form is determined by its local potential along a smooth global section**:
`A = sectionConnectionForm IG σ hσ (σ^* A)`. -/
theorem IsConnectionForm.eq_sectionConnectionForm_mpullback
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩)) :
    A = sectionConnectionForm IG σ hσ
      (SmoothForm.mpullback (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) hσ A) := by
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  have h := hA.apply_eq_of_mpullback_apply_eq
    (isConnectionForm_sectionConnectionForm hσ
      (SmoothForm.mpullback (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) hσ A))
    (s := fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) (b := proj G P x)
    ((hσ _).mdifferentiableAt (by simp))
    (.of_forall fun y ↦ proj_homeomorph G y (σ y))
    (fun v ↦ by
      rw [← SmoothForm.coe_mpullback _ hσ, ← SmoothForm.coe_mpullback _ hσ,
        mpullback_sectionConnectionForm])
    rfl
  exact congrArg (fun φ ↦ φ ![w]) h

/-- **Uniqueness of `sectionConnectionForm`**: a connection form on `P` whose local potential
along a smooth global section `σ` is `a` equals `sectionConnectionForm IG σ hσ a`. -/
theorem IsConnectionForm.eq_sectionConnectionForm_of_mpullback_eq
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    {a : SmoothForm IB B EG 1}
    (ha : SmoothForm.mpullback (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) hσ A = a) :
    A = sectionConnectionForm IG σ hσ a :=
  ha ▸ hA.eq_sectionConnectionForm_mpullback hσ

section Glued

variable {ι : Type*} {U : ι → Set B} {σ : ι → ∀ b, P b}
  {a : ι → RoughForm IB B EG 1} {ρ : SmoothPartitionOfUnity ι IB B}

variable (IG) in
/-- The local connection forms with potentials `a i` along `σ i`, glued by a partition of unity
`ρ` on the base. -/
private def gluedForm (ρ : SmoothPartitionOfUnity ι IB B) (σ : ι → ∀ b, P b)
    (a : ι → RoughForm IB B EG 1) : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  fun x ↦ ∑ i ∈ ρ.finsupport (proj G P x),
    ρ i (proj G P x) • roughSectionConnectionForm IG (σ i) (a i) x

/-- The glued form is a connection form, given sections `σ i` smooth over the open sets `U i`. -/
private theorem isConnectionForm_gluedForm (hU : ∀ i, IsOpen (U i))
    (hσ : ∀ i, ContMDiffOn IB (IB.prod IG) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ i b⟩) (U i))
    (hρ : ρ.IsSubordinate U) {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : A.val = gluedForm IG ρ σ a) : IsConnectionForm A := by
  have hrel {i : ι} {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ tsupport (ρ i)) :
      MDifferentiableAt (IB.prod IG) IG (relCoord (σ i)) x :=
    (contMDiffAt_relCoord (hU i) (hσ i) (hρ i hx)).mdifferentiableAt (by simp)
  refine isConnectionForm_of_apply_eq_sum_finsupport_smul (congrFun hA)
    (fun i x hx ξ ↦ roughSectionConnectionForm_apply_rightFundamentalVectorField _ (hrel hx) ξ)
    fun i x hx g v ↦ roughSectionConnectionForm_apply_mfderiv_op_smul _ g (hrel hx) (hrel ?_) v
  rwa [proj_smul]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The local potentials of the glued form are the prescribed ones. -/
private theorem mpullback_gluedForm (hU : ∀ i, IsOpen (U i))
    (hσ : ∀ i, ContMDiffOn IB (IB.prod IG) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ i b⟩) (U i))
    (htrans : ∀ i j (g : B → G) (b : B), b ∈ U i → b ∈ U j → MDifferentiableAt IB IG g b →
      (∀ᶠ y in 𝓝 b, σ j y = op (g y) • σ i y) → ∀ v : TangentSpace IB b,
        a j b ![v] - mpullback (F := EG) IB IG g (leftMaurerCartanForm IG G).val b ![v] =
          Lie.adjointContinuousLinearMap (I := IG) (g b)⁻¹ (a i b ![v]))
    (hρ : ρ.IsSubordinate U) {j : ι} {b : B} (hb : b ∈ U j) (v : TangentSpace IB b) :
    mpullback (F := EG) IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ j y⟩)
      (gluedForm IG ρ σ a) b ![v] = a j b ![v] := by
  rw [mpullback_apply_one, gluedForm, proj_homeomorph, _root_.sum_apply]
  simp only [_root_.smul_apply]
  refine ρ.sum_finsupport_smul_eq_of_forall_eq (mem_univ _) fun i hi ↦ ?_
  have hi' : b ∈ U i := hρ.mem_of_mem_finsupport hi
  exact roughSectionConnectionForm_apply_mfderiv_of_sub_eq (hU i) (hσ i) (hU j) (hσ j) hi' hb
    (fun g hg hgσ ↦ htrans i j g b hi' hb hg hgσ) v

end Glued

/-- **Gluing local potentials.** Let `σ i` be local sections of a smooth principal bundle, smooth
over open sets `U i` covering the base, and `a i` one-forms on the base with values in the Lie
algebra, smooth over `U i`, which transform like local potentials: wherever `σ j = σ i · g` near a
point `b` of `U i ∩ U j`,

`a j - g^* θ = Ad(g⁻¹) (a i)`

at `b`, with `θ` the left Maurer–Cartan form. Then there is exactly one connection form `A` whose
local potential along each `σ i` is `a i` over `U i`. The local potentials of every connection form
transform in this way, by the transformation law
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply`) and
locality of pullbacks (`Filter.EventuallyEq.mpullback_eq`), so connection forms are the same as
compatible families of local potentials.

The base is assumed Hausdorff, σ-compact and finite-dimensional, as for the existence of connection
forms (`TauCeti.PrincipalBundle.exists_isConnectionForm`): the connection form is glued with a
smooth partition of unity. -/
theorem existsUnique_isConnectionForm_mpullback_eq [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] {ι : Type*} {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ b, ∃ i, b ∈ U i) {σ : ι → ∀ b, P b}
    (hσ : ∀ i, ContMDiffOn IB (IB.prod IG) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ i b⟩) (U i))
    {a : ι → RoughForm IB B EG 1}
    (ha : ∀ i, ContMDiffOn IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b (a i b)) (U i))
    (htrans : ∀ i j (g : B → G) (b : B), b ∈ U i → b ∈ U j → MDifferentiableAt IB IG g b →
      (∀ᶠ y in 𝓝 b, σ j y = op (g y) • σ i y) → ∀ v : TangentSpace IB b,
        a j b ![v] - mpullback (F := EG) IB IG g (leftMaurerCartanForm IG G).val b ![v] =
          Lie.adjointContinuousLinearMap (I := IG) (g b)⁻¹ (a i b ![v])) :
    ∃! A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A ∧
      ∀ i, ∀ b ∈ U i, ∀ v : TangentSpace IB b,
        mpullback (F := EG) IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ i y⟩)
          A.val b ![v] = a i b ![v] := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ U hU
    fun b _ ↦ mem_iUnion.2 (hcov b)
  let A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
    ⟨gluedForm IG ρ σ a, (isSmoothForm_sum_finsupport_smul hρ hU
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
      fun i _ hx ↦
        contMDiffAt_roughSectionConnectionForm (hU i) (hσ i) (ha i) hx).mem_smoothBundleForms⟩
  have hA : IsConnectionForm A := isConnectionForm_gluedForm hU hσ hρ rfl
  refine ⟨A, ⟨hA, fun j b hb v ↦ mpullback_gluedForm hU hσ htrans hρ hb v⟩,
    fun A' ⟨hA', hpull'⟩ ↦ ?_⟩
  -- Over each point the two connection forms have the same local potential along some `σ i`.
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  obtain ⟨i, hi⟩ := hcov (proj G P x)
  rw [hA'.apply_eq_of_mpullback_apply_eq hA
    (((hσ i).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp))
    (.of_forall fun y ↦ proj_homeomorph G y (σ i y))
    (fun v ↦ (hpull' i _ hi v).trans (mpullback_gluedForm hU hσ htrans hρ hi v).symm) rfl]

end Gluing

end TauCeti.PrincipalBundle
