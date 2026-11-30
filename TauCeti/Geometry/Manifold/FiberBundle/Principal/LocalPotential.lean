/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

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
a gauge transformation. The law holds as well for any second map `s'` equal to `s · g` near the
point (`TauCeti.PrincipalBundle.IsConnectionForm.`
`mpullback_apply_sub_mpullback_apply_of_eventuallyEq`), which is how it is read for two local
sections over overlapping open sets.

**Uniqueness.** A connection form is determined over a point `b` of the base by its local
potential at `b` along one section through `b`. At the point `s b` every tangent vector `w` is
`ds (dπ w)` plus a vertical vector `ξ♯`, since `π ∘ s = id` near `b`
(`TauCeti.PrincipalBundle.exists_eq_mfderiv_add_rightFundamentalVectorField`), so
`A (w) = (s^* A)(dπ w) + ξ`, and equivariance carries this to the whole fibre over `b`, which is
the orbit of `s b`. Hence two connection forms whose potentials along `s` agree at `b` agree at
every point of the fibre over `b`
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_of_mpullback_apply_eq`).

**Gluing.** Conversely, let `s i` be smooth sections over open sets `U i` covering the base, and
`a i` smooth `𝔤`-valued one-forms on `U i` with `a j - g^* θ = Ad(g⁻¹) (a i)` wherever
`s j = s i · g`. Then there is exactly one connection form with local potential `a i` along each
`s i` (`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`). Over `U i` and the
base set of a trivialization of the atlas, a point is `x = s i (π x) · h(x)` for a smooth relative
fibre coordinate `h`, read in that trivialization, and

`A_i = Ad(h⁻¹) (π^* a i) + h^* θ`

is a connection form there, by the same computation as for the transformation law: `dπ` kills
fundamental vector fields, `h` carries them to left-invariant vector fields and intertwines the
right actions. Its pullback along `s j` at a point `b` of `U i ∩ U j` is
`Ad(g⁻¹) (a i) + g^* θ = a j`, where `g = h ∘ s j` is the transition from `s i` to `s j` near `b`.
A smooth partition of unity on the base, subordinate to these sets, glues the forms `A_i` as in the
existence of connection forms: the weights add up to `1`, so reproduction and the prescribed
potentials survive, and they are invariant under the action, so equivariance does. Uniqueness is
the previous paragraph. For the abelian group `U(1)` these are the local potentials `A_i` of a
Hermitian connection with `A_j = A_i + i dφ_ij` on overlaps.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply`: the
  transformation law `(s · g)^* A = Ad(g⁻¹) (s^* A) + g^* θ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `mpullback_apply_sub_mpullback_apply_of_eventuallyEq`: the transformation law for a second
  section equal to `s · g` near the point.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_of_mpullback_apply_eq`: a connection form is
  determined over a point by its local potential there.
* `TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`: local potentials which
  transform correctly glue to a unique connection form.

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

/-- **The transformation law for an arbitrary second section.** Let `A` be a connection form, `s`
and `g` maps into the total space and into the structure group, differentiable at `x`, and `s'` a
map equal to `y ↦ s y · g y` near `x`. Then

`s'^* A - g^* θ = Ad(g⁻¹) (s^* A)`

at `x`. So the local potentials of a connection form along a family of local sections satisfy the
compatibility under which local potentials glue to a connection form
(`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`). -/
theorem mpullback_apply_sub_mpullback_apply_of_eventuallyEq (hA : IsConnectionForm A)
    {s s' : M → ManifoldTotalSpace G P} {g : M → G} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IG) s x) (hg : MDifferentiableAt IM IG g x)
    (hs' : s' =ᶠ[𝓝 x] fun y ↦ op (g y) • s y) (v : TangentSpace IM x) :
    mpullback (F := EG) IM (IB.prod IG) s' A.val x ![v] -
        mpullback (F := EG) IM IG g (leftMaurerCartanForm IG G).val x ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (g x)⁻¹
        (mpullback (F := EG) IM (IB.prod IG) s A.val x ![v]) := by
  rw [hs'.mpullback_eq, hA.mpullback_op_smul_apply_sub_mpullback_apply hs hg]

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
  obtain ⟨g, rfl⟩ : ∃ g : G, op g • s b = x := by
    obtain ⟨⟨b₁, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    obtain ⟨⟨b₂, q⟩, hq⟩ := (ManifoldTotalSpace.homeomorph G P).surjective (s b)
    have hb₂ : b₂ = b := by simpa [← hq] using hsec.self_of_nhds
    rw [Homeomorph.symm_apply_apply] at hx
    subst hx hb₂
    exact ⟨division G q p, by rw [← hq, ManifoldTotalSpace.smul_homeomorph, smul_division]⟩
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

open TauCeti.ManifoldTotalSpace (fiberCoord contMDiffAt_fiberCoord eq_of_fiberCoord_eq
  eventually_mem_baseSet_trivializationAt)

/-- The fibre coordinate of `x` relative to the point `s b` over its base point `b`, read in the
trivialization of the atlas at `b₀`: the element `g` with `x = s b · g` when `s b` lies over `b`
and `b` lies in the base set of that trivialization. -/
private def relCoord (s : B → ManifoldTotalSpace G P) (b₀ : B) (x : ManifoldTotalSpace G P) : G :=
  (fiberCoord G P b₀ (s ((ManifoldTotalSpace.homeomorph G P).symm x).proj))⁻¹ *
    fiberCoord G P b₀ x

private theorem relCoord_op_smul (s : B → ManifoldTotalSpace G P) {b₀ : B}
    {x : ManifoldTotalSpace G P}
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet)
    (g : G) : relCoord s b₀ (op g • x) = relCoord s b₀ x * g := by
  simp only [relCoord, ManifoldTotalSpace.homeomorph_symm_smul, fiberCoord_op_smul hx g, mul_assoc]

variable {s : B → ManifoldTotalSpace G P} {U : Set B} {b₀ : B}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B] in
/-- Over an open set `U` on which `s` is a smooth section, the relative fibre coordinate is smooth
over the base set of the trivialization. -/
private theorem contMDiffAt_relCoord (hU : IsOpen U) (hs : ContMDiffOn IB (IB.prod IG) ∞ s U)
    (hsec : ∀ b ∈ U, ((ManifoldTotalSpace.homeomorph G P).symm (s b)).proj = b)
    {x : ManifoldTotalSpace G P} (hxU : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ U)
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet) :
    ContMDiffAt (IB.prod IG) IG ∞ (relCoord s b₀) x := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x
  have hsx := (hs.contMDiffAt (hU.mem_nhds hxU)).comp x hπ
  have hc := (contMDiffAt_fiberCoord (n := ∞) (IB := IB) (IF := IG) (b₀ := b₀)
    (by simp only [Function.comp_apply]; rwa [hsec _ hxU])).comp x hsx
  exact hc.inv.mul (contMDiffAt_fiberCoord hx)

variable (IG) in
/-- The adjoint action of `h⁻¹`, as an operator on the model space `EG` of the Lie algebra. -/
private def adjointInv (h : G) : EG →L[ℝ] EG :=
  Lie.adjointContinuousLinearMap (I := IG) h⁻¹

variable (IG) in
/-- The connection form over the base set of the trivialization at `b₀` with local potential `a`
along `s`: at `x = s b · h` it is `Ad(h⁻¹) (π^* a) + h^* θ`, where `h` is the relative fibre
coordinate. -/
private def localConnectionForm (s : B → ManifoldTotalSpace G P) (a : RoughForm IB B EG 1)
    (b₀ : B) : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  RoughForm.wedgeWith (ContinuousLinearMap.id ℝ (EG →L[ℝ] EG))
      (RoughForm.ofFunction (IB.prod IG) fun x ↦ adjointInv IG (relCoord s b₀ x))
      (mpullback (IB.prod IG) IB
        (fun x : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm x).proj) a) +
    mpullback (IB.prod IG) IG (relCoord s b₀) (leftMaurerCartanForm IG G).val

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem localConnectionForm_apply_sub (a : RoughForm IB B EG 1)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    localConnectionForm IG s a b₀ x ![v] -
        mpullback (F := EG) (IB.prod IG) IG (relCoord s b₀) (leftMaurerCartanForm IG G).val x
          ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (relCoord s b₀ x)⁻¹
        (mpullback (F := EG) (IB.prod IG) IB
          (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj) a x
          ![v]) := by
  rw [localConnectionForm, Pi.add_apply, ContinuousAlternatingMap.add_apply, add_sub_cancel_right,
    RoughForm.wedgeWith_apply_zero_left, RoughForm.ofFunction_apply,
    ContinuousLinearMap.id_apply]
  -- `Fin.cast` along `0 + 1 = 1` reindexes the single tangent vector.
  congr 2

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Over an open set `U` on which `s` is a smooth section and `a` a smooth form, the local
connection form is smooth over the base set of the trivialization. -/
private theorem contMDiffAt_localConnectionForm (hU : IsOpen U)
    (hs : ContMDiffOn IB (IB.prod IG) ∞ s U)
    (hsec : ∀ b ∈ U, ((ManifoldTotalSpace.homeomorph G P).symm (s b)).proj = b)
    {a : RoughForm IB B EG 1}
    (ha : ContMDiffOn IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b (a b)) U)
    {x : ManifoldTotalSpace G P} (hxU : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ U)
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet) :
    ContMDiffAt (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun y ↦ TotalSpace.mk' ((EB × EG) [⋀^Fin 1]→L[ℝ] EG) y (localConnectionForm IG s a b₀ y))
      x := by
  have hrel := contMDiffAt_relCoord hU hs hsec hxU hx
  have hAd : ContMDiffAt (IB.prod IG) 𝓘(ℝ, EG →L[ℝ] EG) ∞
      (fun y ↦ adjointInv IG (relCoord s b₀ y)) x :=
    (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp x hrel.inv
  have hpot := ContMDiffAt.mpullback_form (I := IB.prod IG) (I' := IB) (x := x)
    (f := fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj)
    (ha.contMDiffAt (hU.mem_nhds hxU)) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x)
    (by simp)
  have hθ := ((leftMaurerCartanForm IG G).contMDiff (relCoord s b₀ x)).mpullback_form hrel
    (by simp)
  exact ((contMDiffAt_ofFunction_iff.2 hAd).wedgeWith_form _ hpot).add_section hθ

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The local connection form reproduces the generators of fundamental vector fields. -/
private theorem localConnectionForm_apply_rightFundamentalVectorField (a : RoughForm IB B EG 1)
    {x : ManifoldTotalSpace G P} (hd : MDifferentiableAt (IB.prod IG) IG (relCoord s b₀) x)
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet)
    (ξ : GroupLieAlgebra IG G) :
    localConnectionForm IG s a b₀ x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ := by
  have h := localConnectionForm_apply_sub (s := s) (b₀ := b₀) a x
    (rightFundamentalVectorField (IB.prod IG) ξ x)
  rw [eq_add_of_sub_eq h, mpullback_apply_one, mpullback_apply_one,
    mfderiv_proj_rightFundamentalVectorField,
    mfderiv_rightFundamentalVectorField_of_apply_op_smul hd (relCoord_op_smul s hx),
    leftMaurerCartanForm_apply_mulInvariantVectorField, ← Matrix.zero_empty,
    Matrix.cons_zero_zero, ContinuousAlternatingMap.map_zero]
  -- The adjoint operator is read as a linear map of the model space, where the values live.
  have key (L : EG →L[ℝ] EG) (X : EG) : L 0 + X = X := by rw [map_zero, zero_add]
  exact key _ ξ

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The local connection form is equivariant. -/
private theorem localConnectionForm_apply_mfderiv_op_smul (a : RoughForm IB B EG 1)
    {x : ManifoldTotalSpace G P}
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet)
    (g : G) (hd : MDifferentiableAt (IB.prod IG) IG (relCoord s b₀) x)
    (hd' : MDifferentiableAt (IB.prod IG) IG (relCoord s b₀) (op g • x))
    (v : TangentSpace (IB.prod IG) x) :
    localConnectionForm IG s a b₀ (op g • x)
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (localConnectionForm IG s a b₀ x ![v]) := by
  have h₁ := localConnectionForm_apply_sub (s := s) (b₀ := b₀) a (op g • x)
    (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v)
  have h₂ := localConnectionForm_apply_sub (s := s) (b₀ := b₀) a x v
  have hsmul : MDifferentiableAt (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x :=
    (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero
  have hπ (y : ManifoldTotalSpace G P) : MDifferentiableAt (IB.prod IG) IB
      (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj) y :=
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG y).mdifferentiableAt one_ne_zero
  -- The base point is invariant under the action, so the potential term is pulled back along the
  -- same projection.
  have hproj : (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj)
      ∘ (fun y ↦ op g • y) =
      fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj :=
    funext fun y ↦ by simp
  have hpot := mpullback_comp_at (F := EG) hsmul (hπ _) a
  rw [hproj] at hpot
  have hpot' : mpullback (F := EG) (IB.prod IG) IB
        (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj) a
        (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      mpullback (F := EG) (IB.prod IG) IB
        (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj) a x
        ![v] := by
    rw [← mpullback_apply_one (fun y ↦ op g • y), ← hpot]
  have hθ : mpullback (F := EG) (IB.prod IG) IG (relCoord s b₀) (leftMaurerCartanForm IG G).val
        (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹
        (mpullback (F := EG) (IB.prod IG) IG (relCoord s b₀) (leftMaurerCartanForm IG G).val x
          ![v]) := by
    rw [mpullback_apply_one, mpullback_apply_one,
      mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul g hd hd'
        ((eventually_mem_baseSet_trivializationAt hx).mono fun y hy ↦ relCoord_op_smul s hy g),
      relCoord_op_smul s hx g, leftMaurerCartanForm_apply_mfderiv_mul_right]
  -- The adjoint operators are read as linear maps of the model space, where the values live.
  have key (L₁ L₂ L₃ : EG →L[ℝ] EG) (X X' Y Y' : EG) (hX : X = X') (hY : Y = L₃ Y')
      (hL : L₁ = L₃.comp L₂) : L₁ X + Y = L₃ (L₂ X' + Y') := by
    rw [hX, hY, hL, ContinuousLinearMap.comp_apply, map_add]
  rw [eq_add_of_sub_eq h₁, eq_add_of_sub_eq h₂]
  exact key _ _ _ _ _ _ _ hpot' hθ
    (by rw [relCoord_op_smul s hx g, mul_inv_rev, Lie.adjointContinuousLinearMap_mul]; rfl)

omit [IsManifold IB ∞ B] in
/-- **The local connection form has the prescribed potentials.** Let `s` and `s'` be smooth
sections over open sets `U` and `U'`, and `a` and `a'` one-forms satisfying the transformation law
at `b ∈ U ∩ U'`. Then over the base set of the trivialization at `b₀`, the pullback along `s'` of
the local connection form with potential `a` along `s` is `a'` at `b`. -/
private theorem localConnectionForm_apply_mfderiv_of_sub_eq (hU : IsOpen U)
    (hs : ContMDiffOn IB (IB.prod IG) ∞ s U)
    (hsec : ∀ b ∈ U, ((ManifoldTotalSpace.homeomorph G P).symm (s b)).proj = b)
    {U' : Set B} {s' : B → ManifoldTotalSpace G P} (hU' : IsOpen U')
    (hs' : ContMDiffOn IB (IB.prod IG) ∞ s' U')
    (hsec' : ∀ b ∈ U', ((ManifoldTotalSpace.homeomorph G P).symm (s' b)).proj = b)
    {a a' : RoughForm IB B EG 1} {b : B} (hbU : b ∈ U) (hbU' : b ∈ U')
    (hb : b ∈ (trivializationAt G P b₀).baseSet)
    (htrans : ∀ g : B → G, MDifferentiableAt IB IG g b →
      (∀ᶠ y in 𝓝 b, s' y = op (g y) • s y) → ∀ v : TangentSpace IB b,
        a' b ![v] - mpullback (F := EG) IB IG g (leftMaurerCartanForm IG G).val b ![v] =
          Lie.adjointContinuousLinearMap (I := IG) (g b)⁻¹ (a b ![v]))
    (v : TangentSpace IB b) :
    localConnectionForm IG s a b₀ (s' b) ![mfderiv IB (IB.prod IG) s' b v] = a' b ![v] := by
  have hs'b : MDifferentiableAt IB (IB.prod IG) s' b :=
    (hs'.contMDiffAt (hU'.mem_nhds hbU')).mdifferentiableAt (by simp)
  have hrel : ContMDiffAt (IB.prod IG) IG ∞ (relCoord s b₀) (s' b) :=
    contMDiffAt_relCoord hU hs hsec (by rwa [hsec' b hbU']) (by rwa [hsec' b hbU'])
  have hg : MDifferentiableAt IB IG (relCoord s b₀ ∘ s') b :=
    (hrel.mdifferentiableAt (by simp)).comp b hs'b
  have hπ : MDifferentiableAt (IB.prod IG) IB
      (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj)
      (s' b) :=
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG _).mdifferentiableAt one_ne_zero
  -- Near `b`, `s'` is `s` translated by the relative fibre coordinate of `s'`.
  have heq : ∀ᶠ y in 𝓝 b, s' y = op ((relCoord s b₀ ∘ s') y) • s y := by
    filter_upwards [hU.mem_nhds hbU, hU'.mem_nhds hbU',
      (trivializationAt G P b₀).open_baseSet.mem_nhds hb] with y hyU hyU' hy
    have hsy : ((ManifoldTotalSpace.homeomorph G P).symm (s y)).proj ∈
        (trivializationAt G P b₀).baseSet := by rwa [hsec y hyU]
    refine eq_of_fiberCoord_eq (by rwa [hsec' y hyU']) ?_ ?_
    · simp [hsec y hyU, hsec' y hyU']
    · rw [Function.comp_apply, fiberCoord_op_smul hsy, relCoord, hsec' y hyU',
        mul_inv_cancel_left]
  have hsec'' : (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj)
      ∘ s' =ᶠ[𝓝 b] id :=
    Filter.eventually_of_mem (hU'.mem_nhds hbU') hsec'
  have h := localConnectionForm_apply_sub (s := s) (b₀ := b₀) a (s' b)
    (mfderiv IB (IB.prod IG) s' b v)
  rw [eq_add_of_sub_eq h, eq_add_of_sub_eq (htrans _ hg heq v), ← mpullback_apply_one s',
    ← mpullback_comp_at hs'b hπ, hsec''.mpullback_eq,
    mpullback_id, ← mpullback_apply_one s', ← mpullback_comp_at hs'b (hrel.mdifferentiableAt
      (by simp))]
  rfl

section Glued

variable {ι : Type*} {U : ι → Set B} {s : ι → B → ManifoldTotalSpace G P}
  {a : ι → RoughForm IB B EG 1} {ρ : SmoothPartitionOfUnity (ι × B) IB B}

variable (IG) in
/-- The local connection forms with potentials `a i` along `s i`, over the sets `U i` and the base
sets of the trivializations of the atlas, glued by a partition of unity `ρ` on the base indexed by
pairs `(i, b₀)`. -/
private def gluedForm (ρ : SmoothPartitionOfUnity (ι × B) IB B)
    (s : ι → B → ManifoldTotalSpace G P) (a : ι → RoughForm IB B EG 1) :
    RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 := fun x ↦
  ∑ k ∈ ρ.finsupport ((ManifoldTotalSpace.homeomorph G P).symm x).proj,
    ρ k ((ManifoldTotalSpace.homeomorph G P).symm x).proj •
      localConnectionForm IG (s k.1) (a k.1) k.2 x

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B] in
/-- The indices whose weight does not vanish at `b` have `b` in their set. -/
private theorem mem_of_mem_finsupport
    (hρ : ρ.IsSubordinate fun k ↦ U k.1 ∩ (trivializationAt G P k.2).baseSet) {b : B}
    {k : ι × B} (hk : k ∈ ρ.finsupport b) : b ∈ U k.1 ∩ (trivializationAt G P k.2).baseSet :=
  hρ k (subset_tsupport _ ((ρ.mem_finsupport b).1 hk))

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The glued form is smooth. -/
private theorem isSmoothForm_gluedForm (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn IB (IB.prod IG) ∞ (s i) (U i))
    (hsec : ∀ i, ∀ b ∈ U i, ((ManifoldTotalSpace.homeomorph G P).symm (s i b)).proj = b)
    (ha : ∀ i, ContMDiffOn IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b (a i b)) (U i))
    (hρ : ρ.IsSubordinate fun k ↦ U k.1 ∩ (trivializationAt G P k.2).baseSet) :
    IsSmoothForm (IB.prod IG) ∞ (gluedForm IG ρ s a) := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  rw [isSmoothForm_def]
  have hsum (x : ManifoldTotalSpace G P) : gluedForm IG ρ s a x =
      ∑ᶠ k, ρ k ((ManifoldTotalSpace.homeomorph G P).symm x).proj •
        localConnectionForm IG (s k.1) (a k.1) k.2 x :=
    ρ.sum_finsupport_smul_eq_finsum (x₀ := ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
      (φ := fun k _ ↦ localConnectionForm IG (s k.1) (a k.1) k.2 x)
  simp_rw [hsum]
  refine ContMDiff.finsum_section_of_locallyFinite (t := fun k x ↦
    ρ k ((ManifoldTotalSpace.homeomorph G P).symm x).proj •
      localConnectionForm IG (s k.1) (a k.1) k.2 x) ?_ fun k ↦ ?_
  · refine (ρ.locallyFinite.preimage_continuous hπ.continuous).subset fun k x hx ↦ ?_
    exact left_ne_zero_of_smul hx
  · refine ContMDiffOn.smul_section_of_tsupport
      (u := _ ⁻¹' (U k.1 ∩ (trivializationAt G P k.2).baseSet))
      ((ρ k).contMDiff.comp hπ).contMDiffOn
      (((hU k.1).inter (trivializationAt G P k.2).open_baseSet).preimage hπ.continuous)
      ((tsupport_comp_subset_preimage _ hπ.continuous).trans (preimage_mono (hρ k)))
      fun x hx ↦ ?_
    exact (contMDiffAt_localConnectionForm (hU k.1) (hs k.1) (hsec k.1) (ha k.1) hx.1
      hx.2).contMDiffWithinAt

/-- The glued form is a connection form, given smooth sections `s i` over the open sets `U i`. -/
private theorem isConnectionForm_gluedForm (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn IB (IB.prod IG) ∞ (s i) (U i))
    (hsec : ∀ i, ∀ b ∈ U i, ((ManifoldTotalSpace.homeomorph G P).symm (s i b)).proj = b)
    (hρ : ρ.IsSubordinate fun k ↦ U k.1 ∩ (trivializationAt G P k.2).baseSet)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : A.val = gluedForm IG ρ s a) : IsConnectionForm A := by
  have hrel {k : ι × B} {x : ManifoldTotalSpace G P}
      (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈
        U k.1 ∩ (trivializationAt G P k.2).baseSet) :
      MDifferentiableAt (IB.prod IG) IG (relCoord (s k.1) k.2) x :=
    (contMDiffAt_relCoord (hU k.1) (hs k.1) (hsec k.1) hx.1 hx.2).mdifferentiableAt (by simp)
  have hsum (b : B) (c : EG) : ∑ k ∈ ρ.finsupport b, ρ k b • c = c := by
    rw [← Finset.sum_smul, ρ.sum_finsupport _ (mem_univ _), one_smul]
  refine ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩
  · rw [hA, gluedForm, ContinuousAlternatingMap.sum_apply]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (hsum _ ξ)
    have hk' := mem_of_mem_finsupport hρ hk
    rw [ContinuousAlternatingMap.smul_apply,
      localConnectionForm_apply_rightFundamentalVectorField _ (hrel hk') hk'.2]
  · have hproj : ((ManifoldTotalSpace.homeomorph G P).symm (op g • x)).proj =
        ((ManifoldTotalSpace.homeomorph G P).symm x).proj := by simp
    rw [hA, gluedForm, gluedForm, hproj, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.sum_apply]
    -- The adjoint action is read as a linear map of the model space, where the sum lives.
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (map_sum (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm
    have hk' := mem_of_mem_finsupport hρ hk
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
    refine (congrArg (ρ k ((ManifoldTotalSpace.homeomorph G P).symm x).proj • ·) ?_).trans
      ((Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG).map_smul _ _).symm
    exact localConnectionForm_apply_mfderiv_op_smul _ hk'.2 g (hrel hk') (hrel (hproj ▸ hk')) v

omit [IsManifold IB ∞ B] in
/-- The local potentials of the glued form are the prescribed ones. -/
private theorem mpullback_gluedForm (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, ContMDiffOn IB (IB.prod IG) ∞ (s i) (U i))
    (hsec : ∀ i, ∀ b ∈ U i, ((ManifoldTotalSpace.homeomorph G P).symm (s i b)).proj = b)
    (htrans : ∀ i j (g : B → G) (b : B), b ∈ U i → b ∈ U j → MDifferentiableAt IB IG g b →
      (∀ᶠ y in 𝓝 b, s j y = op (g y) • s i y) → ∀ v : TangentSpace IB b,
        a j b ![v] - mpullback (F := EG) IB IG g (leftMaurerCartanForm IG G).val b ![v] =
          Lie.adjointContinuousLinearMap (I := IG) (g b)⁻¹ (a i b ![v]))
    (hρ : ρ.IsSubordinate fun k ↦ U k.1 ∩ (trivializationAt G P k.2).baseSet)
    {j : ι} {b : B} (hb : b ∈ U j) (v : TangentSpace IB b) :
    mpullback (F := EG) IB (IB.prod IG) (s j) (gluedForm IG ρ s a) b ![v] = a j b ![v] := by
  have hsum (c : EG) : ∑ k ∈ ρ.finsupport b, ρ k b • c = c := by
    rw [← Finset.sum_smul, ρ.sum_finsupport _ (mem_univ _), one_smul]
  rw [mpullback_apply_one, gluedForm, hsec j b hb, ContinuousAlternatingMap.sum_apply]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (hsum _)
  have hk' := mem_of_mem_finsupport hρ hk
  rw [ContinuousAlternatingMap.smul_apply]
  exact congrArg (ρ k b • ·) (localConnectionForm_apply_mfderiv_of_sub_eq (hU k.1) (hs k.1)
    (hsec k.1) (hU j) (hs j) (hsec j) hk'.1 hb hk'.2
    (fun g hg hgs ↦ htrans k.1 j g b hk'.1 hb hg hgs) v)

end Glued

/-- **Gluing local potentials.** Let `s i` be smooth local sections of a smooth principal bundle
over open sets `U i` covering the base, and `a i` one-forms on the base with values in the Lie
algebra, smooth over `U i`, which transform like local potentials: wherever `s j = s i · g` near a
point `b` of `U i ∩ U j`,

`a j - g^* θ = Ad(g⁻¹) (a i)`

at `b`, with `θ` the left Maurer–Cartan form. Then there is exactly one connection form `A` whose
local potential along each `s i` is `a i` over `U i`. The local potentials of every connection form
transform in this way
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_sub_mpullback_apply_of_eventuallyEq`),
so connection forms are the same as compatible families of local potentials.

The base is assumed Hausdorff, σ-compact and finite-dimensional, as for the existence of connection
forms (`TauCeti.PrincipalBundle.exists_isConnectionForm`): the connection form is glued with a
smooth partition of unity. -/
theorem existsUnique_isConnectionForm_mpullback_eq [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] {ι : Type*} {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ b, ∃ i, b ∈ U i) {s : ι → B → ManifoldTotalSpace G P}
    (hs : ∀ i, ContMDiffOn IB (IB.prod IG) ∞ (s i) (U i))
    (hsec : ∀ i, ∀ b ∈ U i, ((ManifoldTotalSpace.homeomorph G P).symm (s i b)).proj = b)
    {a : ι → RoughForm IB B EG 1}
    (ha : ∀ i, ContMDiffOn IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b (a i b)) (U i))
    (htrans : ∀ i j (g : B → G) (b : B), b ∈ U i → b ∈ U j → MDifferentiableAt IB IG g b →
      (∀ᶠ y in 𝓝 b, s j y = op (g y) • s i y) → ∀ v : TangentSpace IB b,
        a j b ![v] - mpullback (F := EG) IB IG g (leftMaurerCartanForm IG G).val b ![v] =
          Lie.adjointContinuousLinearMap (I := IG) (g b)⁻¹ (a i b ![v])) :
    ∃! A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A ∧
      ∀ i, ∀ b ∈ U i, ∀ v : TangentSpace IB b,
        mpullback (F := EG) IB (IB.prod IG) (s i) A.val b ![v] = a i b ![v] := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ
    (fun k : ι × B ↦ U k.1 ∩ (trivializationAt G P k.2).baseSet)
    (fun k ↦ (hU k.1).inter (trivializationAt G P k.2).open_baseSet) fun b _ ↦ by
      obtain ⟨i, hi⟩ := hcov b
      exact mem_iUnion.2 ⟨(i, b), hi, mem_baseSet_trivializationAt G P b⟩
  let A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
    ⟨_, (isSmoothForm_gluedForm hU hs hsec ha hρ).mem_smoothBundleForms⟩
  have hpull (j : ι) (b : B) (hb : b ∈ U j) (v : TangentSpace IB b) :
      mpullback (F := EG) IB (IB.prod IG) (s j) A.val b ![v] = a j b ![v] :=
    mpullback_gluedForm hU hs hsec htrans hρ hb v
  refine ⟨A, ⟨isConnectionForm_gluedForm hU hs hsec hρ rfl, hpull⟩, fun A' ⟨hA', hpull'⟩ ↦ ?_⟩
  -- Over each point the two connection forms have the same local potential along some `s i`.
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  obtain ⟨i, hi⟩ := hcov ((ManifoldTotalSpace.homeomorph G P).symm x).proj
  rw [hA'.apply_eq_of_mpullback_apply_eq (isConnectionForm_gluedForm hU hs hsec hρ rfl)
    (((hs i).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp))
    (Filter.eventually_of_mem ((hU i).mem_nhds hi) (hsec i))
    (fun v ↦ (hpull' i _ hi v).trans (hpull i _ hi v).symm) rfl]

end Gluing

end TauCeti.PrincipalBundle
