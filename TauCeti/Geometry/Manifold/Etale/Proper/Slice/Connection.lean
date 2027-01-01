/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.LeftAction
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import TauCeti.Geometry.Manifold.Etale.Proper.Slice.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology

/-!
# The connection of a slice presentation

Let a Lie group `G` act smoothly on the left on `M`, and let `σ : X → M` be a smooth map, a family
of slices. The arrows `h : x ⟶ y` of the pullback of the action groupoid `G ⋉ M` along `σ`, the
elements with `h • σ x = σ y`, act on the trivial principal bundle `P = X × G` by
`(x, t) ↦ (y, h t)`, and the map `π(x, t) = t⁻¹ • σ x` from `P` to `M`
(`TauCeti.sliceBundleMap`) is invariant under the arrows and turns the right action
`(x, t) · k = (x, t k)` into `z ↦ k⁻¹ • z`. This file transports connections from `M` to `P`.

Let `A` be a `𝔤`-valued one-form on `M` with `A(ξ_M) = -ξ` and `(a • ·)^* A = Ad(a) ∘ A`, such as
the connection form of a `G`-invariant metric for a locally free action
(`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`). Its pullback
`π^* A` (`TauCeti.sliceConnectionForm`) is

* a **principal connection** on `P`: read on the charted total space of the trivial bundle
  `Bundle.Trivial X G`, it is a connection form
  (`TauCeti.isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`), since `π` reverses
  the action (`TauCeti.PrincipalBundle.isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul`);
* **invariant under the arrows**. A local section of the arrows near `x` is a pair of maps
  `τ : X → X` and `b : X → G` with `b x' • σ x' = σ (τ x')` near `x`; it acts near `(x, t)` by
  `ψ(x', t') = (τ x', b x' t')`, with `π ∘ ψ = π`, so `π^* A` is invariant under `ψ`
  (`TauCeti.sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq`). When the slice map
  `(h, y) ↦ h • σ y` is a local diffeomorphism, every arrow `h : x ⟶ y` lies on such a local
  section, with `τ` and `b` smooth at `x`
  (`exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul` in the namespace
  `CategoryTheory.InducedCategory`), whose action sends `(x, t)` to the image `(y, h t)` of
  `(x, t)` under the arrow and preserves `π^* A` there
  (`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`). More generally `π^* A` is invariant
  under every map `ψ` with `π ∘ ψ = π` near a point
  (`TauCeti.sliceConnectionForm_apply_mfderiv_of_eventuallyEq`).

On the unit section `x ↦ (x, 1)` it restricts to the pullback `σ^* A`
(`TauCeti.mpullback_prodMk_one_sliceConnectionForm`).

When a compact Lie group acts locally freely on a σ-compact manifold, such a form `A` exists, the
connection form of an invariant metric, so the bundle of every smooth family of slices carries a
principal connection
(`TauCeti.exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`), which is
invariant under the arrows when the slice map `(h, y) ↦ h • σ y` is a local diffeomorphism
(`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`). This applies to
a torus acting on a locally free level of a moment map, where `A` is supplied by
`exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg` in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap` and is moreover invariant, since the adjoint action of a torus
is trivial.

## Main definitions

* `TauCeti.sliceConnectionForm`: the pullback `π^* A` of a `𝔤`-valued one-form on `M` along
  `π(x, t) = t⁻¹ • σ x`.

## Main results

* `TauCeti.isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`: `π^* A` is a principal
  connection on the trivial bundle `X × G`.
* `TauCeti.sliceConnectionForm_comp`: composing the slices with a smooth equivariant map `e` turns
  the slice connection of `B` into that of `e^* B`.
* `TauCeti.sliceConnectionForm_apply_mfderiv_of_eventuallyEq`: `π^* A` is invariant under every
  map commuting with `π` near a point.
* `TauCeti.sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq`: `π^* A` is invariant under
  the action of local sections of the arrows that are differentiable at a point.
* `TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`: when the slice map is a local
  diffeomorphism, every arrow acts through a local section of the arrows preserving `π^* A`.
* `TauCeti.mapCoeff_mextDerivₗ_sliceConnectionForm`: the pairing of `d (π^* A)` with a
  coadjoint-fixed covector is pulled back from the objects `X`.
* `TauCeti.curvaturePairing_sliceConnectionForm_eq`: the central curvature form of the slice
  connection for an `Ad`-invariant linear map `L` is `⟨L, d (σ^* A)⟩`.
* `TauCeti.exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`: for a locally
  free action of a compact Lie group, the bundle of every family of slices carries a principal
  connection `π^* A`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4
  (étale groupoids of locally free actions and their bisections).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman
  theorem).
-/

public section

noncomputable section

open Bundle Filter MulOpposite TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]
  {σ : X → M}

variable (I G σ) in
/-- The **connection of a slice presentation**: for a smooth family of slices `σ : X → M` and a
`𝔤`-valued one-form `A` on `M`, the pullback `π^* A` to the principal bundle `X × G` along
`π(x, t) = t⁻¹ • σ x` (`TauCeti.sliceBundleMap`). When `A(ξ_M) = -ξ` and
`(a • ·)^* A = Ad(a) ∘ A`, it is a principal connection
(`TauCeti.isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`). Independently of these
conditions on `A`, it is invariant under the arrows when the slice map `(h, y) ↦ h • σ y` is a
local diffeomorphism (`TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`). -/
def sliceConnectionForm (hσ : ContMDiff J I' ∞ σ) (A : SmoothForm I' M E 1) :
    SmoothForm (J.prod I) (X × G) E 1 :=
  SmoothForm.mpullback (sliceBundleMap σ) (contMDiff_sliceBundleMap hσ) A

variable (hσ : ContMDiff J I' ∞ σ) (A : SmoothForm I' M E 1)

/-- The slice connection is the pullback of `A` along `π(x, t) = t⁻¹ • σ x`. -/
theorem sliceConnectionForm_def :
    sliceConnectionForm I G σ hσ A =
      SmoothForm.mpullback (sliceBundleMap σ) (contMDiff_sliceBundleMap hσ) A :=
  (rfl)

/-- The slice connection evaluates `A` on the image of a tangent vector under `π`. -/
theorem sliceConnectionForm_apply (q : X × G) (v : TangentSpace (J.prod I) q) :
    (sliceConnectionForm I G σ hσ A).val q ![v] =
      A.val (sliceBundleMap σ q) ![mfderiv (J.prod I) I' (sliceBundleMap σ) q v] :=
  SmoothForm.mpullback_apply_one _ _ A q v

/-- **The unit section.** Along `x ↦ (x, 1)`, the slice connection pulls back to `σ^* A`. -/
theorem mpullback_prodMk_one_sliceConnectionForm :
    SmoothForm.mpullback (fun x : X ↦ (x, (1 : G))) (contMDiff_id.prodMk contMDiff_const)
        (sliceConnectionForm I G σ hσ A) = SmoothForm.mpullback σ hσ A := by
  rw [sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ sliceBundleMap_mk_one x) A

/-- **Transport along an equivariant map.** If `e : M → N` is smooth and commutes with the actions,
the slice connection of the slices `e ∘ σ` built from a form `B` on `N` is the slice connection of
the slices `σ` built from `e^* B`, on the same bundle `X × G`. -/
theorem sliceConnectionForm_comp {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H'' N] [IsManifold I'' ∞ N] [MulAction G N] [ContMDiffSMul I I'' ∞ G N]
    {e : M → N} (he : ContMDiff I' I'' ∞ e) (heG : ∀ (g : G) (y : M), e (g • y) = g • e y)
    (B : SmoothForm I'' N E 1) :
    sliceConnectionForm I G (e ∘ σ) (he.comp hσ) B =
      sliceConnectionForm I G σ hσ (SmoothForm.mpullback e he B) := by
  rw [sliceConnectionForm_def, sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (sliceBundleMap_comp heG) B

/-! ### Invariance under the arrows -/

/-- **Invariance under maps commuting with `π`.** If `ψ` is differentiable at `q` and
`π ∘ ψ = π` near `q`, then the slice connection at `ψ q`, evaluated on the image of `v` under
`dψ`, is its value at `q` on `v`. This is
`TauCeti.SmoothForm.mpullback_apply_mfderiv_of_eventuallyEq` for the pullback along `π`. -/
theorem sliceConnectionForm_apply_mfderiv_of_eventuallyEq {ψ : X × G → X × G} {q : X × G}
    (hψ : MDifferentiableAt (J.prod I) (J.prod I) ψ q)
    (hψπ : sliceBundleMap σ ∘ ψ =ᶠ[𝓝 q] sliceBundleMap σ) (v : TangentSpace (J.prod I) q) :
    (sliceConnectionForm I G σ hσ A).val (ψ q) ![mfderiv (J.prod I) (J.prod I) ψ q v] =
      (sliceConnectionForm I G σ hσ A).val q ![v] := by
  rw [sliceConnectionForm_def, ← SmoothForm.mpullback_apply_mfderiv_of_eventuallyEq _
    (contMDiff_sliceBundleMap hσ) A hψ hψπ ![v], Matrix.vec_single_eq_const,
    Matrix.vec_single_eq_const]

/-- **Invariance under local sections of the arrows.** Let `τ : X → X` and `b : X → G` be
differentiable at `x` with `b x' • σ x' = σ (τ x')` near `x`, so that the arrows of the slice
presentation labelled `b x'` from `x'` to `τ x'` are defined near `x`. Their action
`ψ(x', t') = (τ x', b x' t')` on `X × G` preserves the slice connection at `(x, t)`. -/
theorem sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq {τ : X → X} {b : X → G} {x : X}
    (hτ : MDifferentiableAt J J τ x) (hb : MDifferentiableAt J I b x)
    (hbσ : ∀ᶠ x' in 𝓝 x, b x' • σ x' = σ (τ x')) (t : G) (v : TangentSpace (J.prod I) (x, t)) :
    (sliceConnectionForm I G σ hσ A).val (τ x, b x * t)
        ![mfderiv (J.prod I) (J.prod I) (fun q : X × G ↦ (τ q.1, b q.1 * q.2)) (x, t) v] =
      (sliceConnectionForm I G σ hσ A).val (x, t) ![v] := by
  refine sliceConnectionForm_apply_mfderiv_of_eventuallyEq (ψ := fun q : X × G ↦
    (τ q.1, b q.1 * q.2)) hσ A ?_ ?_ v
  · exact (hτ.comp (x, t) mdifferentiableAt_fst).prodMk
      ((contMDiff_mul I ∞).mdifferentiableAt (by simp) |>.comp (x, t)
        ((hb.comp (x, t) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd))
  · -- `(b x' t')⁻¹ • σ (τ x') = t'⁻¹ • b x'⁻¹ • σ (τ x') = t'⁻¹ • σ x'` near `(x, t)`.
    filter_upwards [continuousAt_fst.preimage_mem_nhds hbσ] with q hq
    rw [Function.comp_apply, sliceBundleMap_mk, sliceBundleMap_apply, ← hq, mul_inv_rev,
      mul_smul, inv_smul_smul]

/-- **The arrows preserve the slice connection.** If the slice map `(h, y) ↦ h • σ y` is a smooth
local diffeomorphism `G × X → M`, every arrow `a : x ⟶ y` extends to maps `τ : X → X` and
`b : X → G` smooth at `x` with `b x' • σ x' = σ (τ x')` near `x`. Their action
`ψ(x', t') = (τ x', b x' t')` sends each `(x, t)` to the image of `(x, t)` under `a`, and the slice
connection at that image, evaluated on the image of `v` under `dψ`, is its value at `(x, t)` on
`v`. -/
theorem exists_sliceConnectionForm_act_apply_mfderiv
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (a : Quiver.Total (CategoryTheory.InducedCategory (CategoryTheory.ActionCategory G M)
      fun x : X ↦ CategoryTheory.ActionCategory.objEquiv G M (σ x))) :
    ∃ (τ : X → X) (b : X → G), ContMDiffAt J J ∞ τ a.left ∧ ContMDiffAt J I ∞ b a.left ∧
      (∀ᶠ x' in 𝓝 a.left, b x' • σ x' = σ (τ x')) ∧
      ∀ (q : X × G) (h : a.left = q.1),
        (τ q.1, b q.1 * q.2) = GroupoidAction.act (p := sliceBundleProj G σ) a q h ∧
        ∀ v : TangentSpace (J.prod I) q,
          (sliceConnectionForm I G σ hσ A).val (GroupoidAction.act (p := sliceBundleProj G σ) a q h)
              ![mfderiv (J.prod I) (J.prod I) (fun q : X × G ↦ (τ q.1, b q.1 * q.2)) q v] =
            (sliceConnectionForm I G σ hσ A).val q ![v] := by
  obtain ⟨τ, b, hτ, hb, hbσ, hτa, hba⟩ :=
    CategoryTheory.InducedCategory.exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul hΦ a
  refine ⟨τ, b, hτ, hb, hbσ, fun ⟨x, t⟩ h ↦ ?_⟩
  obtain rfl : a.left = x := h
  have hact : (τ a.left, b a.left * t) =
      GroupoidAction.act (p := sliceBundleProj G σ) a (a.left, t) rfl := by
    rw [GroupoidAction.act_inducedActionCategoryProd, hτa, hba]
  refine ⟨hact, fun v ↦ ?_⟩
  rw [← hact]
  exact sliceConnectionForm_apply_mfderiv_of_eventually_smul_eq hσ A
    (hτ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) hbσ t v

/-! ### The principal connection -/

/-- **The slice connection is a principal connection.** If `A(ξ_M) = -ξ` and
`(a • ·)^* A = Ad(a) ∘ A`, then the slice connection, read on the charted total space of the
trivial principal bundle `Bundle.Trivial X G` with `G` acting by right multiplication, is a
connection form. -/
theorem isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm
    (hAξ : ∀ (y : M) (ξ : GroupLieAlgebra I G), A.val y ![fundamentalVectorField I' ξ y] = -ξ)
    (hAg : ∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) :
    IsConnectionForm (SmoothForm.mpullback (ManifoldTotalSpace.diffeomorphProd ∞ X G J I)
      (ManifoldTotalSpace.diffeomorphProd ∞ X G J I).contMDiff
      (sliceConnectionForm I G σ hσ A)) := by
  set d := ManifoldTotalSpace.diffeomorphProd ∞ X G J I
  rw [sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  refine isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul hAξ hAg _ fun z g ↦ ?_
  -- The right action of `g` multiplies the fibre coordinate by `g` and fixes the base point.
  have hd : d (op g • z) = ((d z).1, (d z).2 * g) := by
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial X G)).surjective z
    rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.diffeomorphProd_homeomorph,
      ManifoldTotalSpace.diffeomorphProd_homeomorph]
    exact Prod.ext rfl (op_smul_eq_mul g p.snd)
  rw [Function.comp_apply, Function.comp_apply, hd, sliceBundleMap_mk_mul]

/-! ### Curvature -/

/-- **The curvature of the slice connection is pulled back from the objects.** Let `A` be a
`𝔤`-valued one-form on `M` with `(a • ·)^* A = Ad(a) ∘ A` and `A(ξ_M) = -ξ`, and let `ν ∈ 𝔤*` be
fixed by the coadjoint action. Then the pairing `⟨ν, d (π^* A)⟩` of the exterior derivative of the
slice connection on `X × G` with `ν` is the pullback along the first projection `X × G → X` of the
form `⟨ν, d (σ^* A)⟩` on the objects. For a torus, `d (π^* A)` is the curvature of the slice
connection, which is thus pulled back from the form `d (σ^* A)` on the objects of the
presentation. -/
theorem mapCoeff_mextDerivₗ_sliceConnectionForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [I'.Boundaryless] [T2Space M]
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ a : G, Lie.coadjointRepresentation ℝ I G a ν = ν)
    (hAg : ∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A)
    (hAξ : ∀ (y : M) (ξ : GroupLieAlgebra I G), A.val y ![fundamentalVectorField I' ξ y] = -ξ) :
    SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
        (mextDerivₗ (J.prod I) 1 (sliceConnectionForm I G σ hσ A)) =
      SmoothForm.mpullback Prod.fst contMDiff_fst
        (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν)
          (mextDerivₗ J 1 (SmoothForm.mpullback σ hσ A))) := by
  -- `⟨ν, dA⟩` is basic on `M`, so its pullbacks along `π` and along `σ ∘ fst` agree.
  have hbasic := mem_basicForms.1 (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hν hAg hAξ)
  rw [sliceConnectionForm_def, SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mpullback_mapCoeff,
    SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mpullback_mapCoeff]
  exact ((hσ.mpullback_fst_eq_mpullback_sliceBundleMap_iff (contMDiff_sliceBundleMap hσ)
    hbasic.1 hbasic.2).2 rfl).symm

/-- **The central curvature form of the slice connection.** Let `A` be a `𝔤`-valued one-form on `M`
with `(a • ·)^* A = Ad(a) ∘ A` and `A(ξ_M) = -ξ`, so that the slice connection is a connection form,
and let `L` be an `Ad`-invariant continuous linear map on `𝔤`. Then the central curvature form
`⟨L, F⟩` of the slice connection is the form `⟨L, d (σ^* A)⟩` on the objects. For a torus, `L` may
be the identity: the curvature of the slice connection descends to `d (σ^* A)` on `X`, that is, it
is the pullback of `d (σ^* A)` along the projection. -/
theorem curvaturePairing_sliceConnectionForm_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [J.Boundaryless] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {β : E →L[ℝ] E →L[ℝ] E} {hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆} {L : E →L[ℝ] W}
    {hL : ∀ (g : G) (ξ : E), L (Lie.adjointContinuousLinearMap (I := I) g ξ) = L ξ}
    (hAξ : ∀ (y : M) (ξ : GroupLieAlgebra I G), A.val y ![fundamentalVectorField I' ξ y] = -ξ)
    (hAg : ∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) :
    (isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm hσ A hAξ
      hAg).curvaturePairing hβ hL =
      SmoothForm.mapCoeff L (mextDerivₗ J 1 (SmoothForm.mpullback σ hσ A)) := by
  have hA := isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm hσ A hAξ hAg
  have hu := ManifoldTotalSpace.contMDiff_unitSection (n := ∞) (B := X) (F := G) (IB := J) (IF := I)
  -- On the total space the pairing of the curvature with `L` is `d` of the pairing of the
  -- connection with `L`. Pull this back along the unit section `x ↦ (x, 1)`.
  have h := congrArg (SmoothForm.mpullback _ hu)
    (hA.mpullback_proj_curvaturePairing_eq_mextDerivₗ (hβ := hβ) (hL := hL))
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hu _ contMDiff_id contMDiff_id
      (funext ManifoldTotalSpace.proj_unitSection),
    ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_mapCoeff,
    SmoothForm.mpullback_mpullback_of_comp_eq (g' := fun x : X ↦ (x, (1 : G))) hu _ contMDiff_id
      (contMDiff_id.prodMk contMDiff_const) (funext ManifoldTotalSpace.diffeomorphProd_unitSection),
    mpullback_prodMk_one_sliceConnectionForm, SmoothForm.mextDerivₗ_mapCoeff] at h
  simpa only [SmoothForm.mpullback_id, LinearMap.id_apply] using h

/-! ### Locally free actions -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Slice presentations of locally free actions carry principal connections.** If a compact Lie
group `G` acts smoothly on a σ-compact Hausdorff manifold `M` with trivial isotropy algebras, then
`M` carries a `𝔤`-valued one-form `A` with `(a • ·)^* A = Ad(a) ∘ A`, whose slice connection is a
principal connection on the trivial bundle `X × G` of every smooth family of slices `σ : X → M`.
When moreover the slice map `(h, y) ↦ h • σ y` is a local diffeomorphism, this connection is
invariant under the arrows by `TauCeti.exists_sliceConnectionForm_act_apply_mfderiv`. -/
theorem exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace G] [T2Space M]
    [SigmaCompactSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ A : SmoothForm I' M E 1,
      (∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
          (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) ∧
      ∀ hσ : ContMDiff J I' ∞ σ,
        IsConnectionForm (SmoothForm.mpullback (ManifoldTotalSpace.diffeomorphProd ∞ X G J I)
          (ManifoldTotalSpace.diffeomorphProd ∞ X G J I).contMDiff
          (sliceConnectionForm I G σ hσ A)) := by
  obtain ⟨A, hAg, hAξ⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg h
  exact ⟨A, hAg, fun hσ ↦
    isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm hσ A hAξ hAg⟩

end TauCeti
