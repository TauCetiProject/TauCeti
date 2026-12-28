/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Connection
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Connections are the smooth splittings of the Atiyah sequence

Let `π : P → B` be a smooth principal bundle whose structure group `G` is a real Lie group with Lie
algebra `𝔤`, with Atiyah sequence `0 → ad(P) → TP ⧸ G → TB → 0`, injection `j` and anchor
`TauCeti.AtiyahBundle.anchor`. Every connection form `A` gives a smooth splitting of the anchor,
its horizontal splitting `TauCeti.AtiyahBundle.horizontalSplitting`. This file proves the converse:
**every smooth splitting `τ : TB → TP ⧸ G` of the anchor is the horizontal splitting of a unique
connection form** (`TauCeti.AtiyahBundle.connectionFormSplittingEquiv`).

The connection form of `τ` (`TauCeti.AtiyahBundle.connectionFormOfSplitting`) is read off the
vertical part of a class. For a vector `w` of `TP ⧸ G` the difference `τ (anchor w) - w` lies in
the kernel of the anchor, so it is `j ξ` for a unique `ξ` in `ad(P)`. For a tangent vector `v` at
`x` this `ξ`, for `w = [v]`, is a class `[x, X]`, and the connection form takes the value `X` on
`v`. It reproduces the generators of fundamental vector fields since `[ξ♯(x)] = -j [x, ξ]` is
vertical, and it is equivariant since `[v]` does not change under the right action while
`[x · g, Ad(g⁻¹) X] = [x, X]`. It is smooth because `τ`, the anchor and the quotient map to
`TP ⧸ G` are, and its horizontal splitting is `τ`.

## Main definitions

* `TauCeti.AtiyahBundle.connectionFormOfSplitting`: the connection form of a smooth splitting of
  the anchor.
* `TauCeti.AtiyahBundle.connectionFormSplittingEquiv`: the bijection between connection forms and
  smooth splittings of the anchor.

## Main results

* `TauCeti.AtiyahBundle.isConnectionForm_connectionFormOfSplitting`: it is a connection form.
* `TauCeti.AtiyahBundle.horizontalSplitting_connectionFormOfSplitting`: its horizontal splitting
  is the given splitting.
* `TauCeti.AtiyahBundle.eq_connectionFormOfSplitting_iff`: it is the only connection form with
  that horizontal splitting.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.1, pp. 99–100 (principal connections as splittings of the Atiyah sequence).
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Mathematical
  Society Lecture Note Series 213, Cambridge University Press, 2005, §5.2 (connections in
  transitive Lie algebroids as splittings of the Atiyah sequence).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj fiberCoord)
open TauCeti.PrincipalBundle

namespace TauCeti.AtiyahBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  {τ : ∀ b, TangentSpace IB b →L[ℝ] AtiyahBundle IB IG G P b}

/-! ### The connection map of a splitting -/

/-- The connection map `κ_τ : TP ⧸ G → ad(P)` of a splitting `τ` of the anchor, characterized by
`j (κ_τ w) = τ (anchor w) - w` (`adjointInclusion_splittingConnectionMap`). It is defined by its
expression in the charts at the base point, where `j` is `X ↦ (0, -X)`. -/
private def splittingConnectionMap (τ : ∀ b, TangentSpace IB b →L[ℝ] AtiyahBundle IB IG G P b)
    (b : B) : AtiyahBundle IB IG G P b →L[ℝ] AdjointBundle IG G P b :=
  -(((trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b).symmL ℝ b).comp
    ((ContinuousLinearMap.snd ℝ EB (AdjointModule IG G)).comp
      ((Trivialization.continuousLinearMapAt ℝ
          (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b) b).comp
        ((τ b).comp (anchor b) - ContinuousLinearMap.id ℝ _))))

/-- A vector of the Atiyah bundle is determined by its coordinates in a chart whose base set
contains its base point. -/
private theorem eq_of_trivializationAt_snd_eq {a b : B}
    (hb : b ∈ (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a).baseSet)
    {w w' : AtiyahBundle IB IG G P b}
    (h : (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a ⟨b, w⟩).2 =
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a ⟨b, w'⟩).2) :
    w = w' := by
  rw [← Trivialization.symm_apply_apply_mk _ hb w, h, Trivialization.symm_apply_apply_mk _ hb]

section Splitting

variable (hτ : ∀ b u, anchor b (τ b u) = u)
include hτ

/-- **The connection map of a splitting** measures the failure of `w` to be horizontal:
`j (κ_τ w) = τ (anchor w) - w`. -/
private theorem adjointInclusion_splittingConnectionMap (b : B) (w : AtiyahBundle IB IG G P b) :
    adjointInclusion b (splittingConnectionMap τ b w) = τ b (anchor b w) - w := by
  set eA := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  set ead := trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b
  have hbP := mem_baseSet_trivializationAt G P b
  have hbA : b ∈ eA.baseSet := mem_baseSet_trivializationAt _ _ b
  have hbad : b ∈ ead.baseSet := mem_baseSet_trivializationAt _ _ b
  set d := τ b (anchor b w) - w
  -- The vector `d` lies in the kernel of the anchor, so its first coordinate vanishes.
  have hd : anchor b d = 0 := by rw [map_sub, hτ, sub_self]
  have hd₁ : (eA ⟨b, d⟩).2.1 = 0 := by
    rw [← trivializationAt_anchor_snd hbP (mem_chart_source HB b), hd,
      ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
        (mem_baseSet_trivializationAt EB (TangentSpace IB) b), map_zero]
  refine eq_of_trivializationAt_snd_eq hbA ?_
  rw [trivializationAt_adjointInclusion_snd hbP, splittingConnectionMap]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_snd']
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbad, map_neg,
    Trivialization.continuousLinearMapAt_symmL _ hbad, neg_neg,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbA]
  exact Prod.ext hd₁.symm rfl

/-- In the preferred charts at `a`, the connection map of a splitting reads off minus the second
coordinate of `τ (anchor w) - w`. -/
private theorem trivializationAt_splittingConnectionMap_snd {a b : B}
    (hb : b ∈ (trivializationAt G P a).baseSet) (w : AtiyahBundle IB IG G P b) :
    (trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) a
        ⟨b, splittingConnectionMap τ b w⟩).2 =
      -(trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
        ⟨b, τ b (anchor b w) - w⟩).2.2 := by
  rw [← adjointInclusion_splittingConnectionMap hτ, trivializationAt_adjointInclusion_snd hb,
    neg_neg]

/-- The connection map of a splitting vanishes on its image. -/
private theorem splittingConnectionMap_apply (b : B) (u : TangentSpace IB b) :
    splittingConnectionMap τ b (τ b u) = 0 := by
  refine adjointInclusion_injective (IB := IB) b ?_
  rw [adjointInclusion_splittingConnectionMap hτ, hτ, sub_self, map_zero]

/-- The connection map of a splitting inverts the inclusion of the adjoint bundle up to sign. -/
private theorem splittingConnectionMap_adjointInclusion (b : B) (ξ : AdjointBundle IG G P b) :
    splittingConnectionMap τ b (adjointInclusion b ξ) = -ξ := by
  refine adjointInclusion_injective (IB := IB) b ?_
  rw [adjointInclusion_splittingConnectionMap hτ, anchor_adjointInclusion, map_zero, zero_sub,
    map_neg]

end Splitting

/-! ### The connection form of a splitting -/

/-- The value at `x` of the connection form of a splitting: the vector `X` of `𝔤` with
`[x, X] = κ_τ [v]`. -/
private def splittingFormAt (τ : ∀ b, TangentSpace IB b →L[ℝ] AtiyahBundle IB IG G P b)
    (x : ManifoldTotalSpace G P) : TangentSpace (IB.prod IG) x →L[ℝ] EG :=
  (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap.comp
    ((AssociatedBundle.mkContinuousLinearEquiv ℝ G
      ((ManifoldTotalSpace.homeomorph G P).symm x).snd).symm.toContinuousLinearMap.comp
        ((splittingConnectionMap τ (proj G P x)).comp (mk IB IG x).toContinuousLinearMap))

private theorem splittingFormAt_apply (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    splittingFormAt τ x v = AdjointModule.of.symm ((AssociatedBundle.mkContinuousLinearEquiv ℝ G
      ((ManifoldTotalSpace.homeomorph G P).symm x).snd).symm
        (splittingConnectionMap τ (proj G P x) (mk IB IG x v))) :=
  rfl

/-- The class `[x, X]` of the value `X` of `splittingFormAt` on `v` is `κ_τ [v]`. -/
private theorem mk_splittingFormAt (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd
        (AdjointModule.of (splittingFormAt τ x v)) =
      splittingConnectionMap τ (proj G P x) (mk IB IG x v) := by
  rw [splittingFormAt_apply, ContinuousLinearEquiv.apply_symm_apply,
    ← AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ),
    ContinuousLinearEquiv.apply_symm_apply]

/-- Near a point `v₀` of the tangent bundle, with `a` the base point of `v₀`, the value of
`splittingFormAt` is computed in the charts at `a` from the fibre coordinate of the base point and
the coordinates of `[v]` and of `τ (dπ v)`. -/
private theorem splittingFormAt_eq_of_mem (hτ : ∀ b u, anchor b (τ b u) = u) {a : B}
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ (trivializationAt G P a).baseSet)
    (hx' : proj G P x ∈ (chartAt HB a).source) (v : TangentSpace (IB.prod IG) x) :
    splittingFormAt τ x v = AdjointModule.of.symm ((fiberCoord G P a x)⁻¹ •
      ((trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
          ⟨proj G P x, mk IB IG x v⟩).2.2 -
        (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
          ⟨proj G P x, τ (proj G P x) (anchor (proj G P x) (mk IB IG x v))⟩).2.2)) := by
  have hxA : proj G P x ∈
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a).baseSet := by
    rw [baseSet_trivializationAt]
    exact ⟨hx, hx'⟩
  rw [splittingFormAt_apply, AssociatedBundle.mkContinuousLinearEquiv_symm_apply_eq_inv_smul hx,
    trivializationAt_splittingConnectionMap_snd hτ hx, TotalSpace.eta,
    ← ManifoldTotalSpace.fiberCoord_homeomorph, Homeomorph.apply_symm_apply,
    ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxA, map_sub,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxA,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxA, Prod.snd_sub, neg_sub]

variable (hτ : ∀ b u, anchor b (τ b u) = u)
  (hτs : ContMDiff (IB.prod 𝓘(ℝ, EB)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
    (fun u : TangentBundle IB B ↦
      TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G P) u.proj
        (τ u.proj u.snd)))

include hτ hτs in
/-- The values of the connection form of a smooth splitting form a smooth section of the bundle of
linear maps from the tangent bundle of the total space to `𝔤`. -/
private theorem contMDiff_splittingFormAt :
    ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EB × EG →L[ℝ] EG)) ∞
      (fun x ↦ TotalSpace.mk' (EB × EG →L[ℝ] EG)
        (E := fun x : ManifoldTotalSpace G P ↦
          TangentSpace (IB.prod IG) x →L[ℝ] Trivial (ManifoldTotalSpace G P) EG x) x
        (splittingFormAt τ x)) := by
  let : ContMDiffVectorBundle ∞ (EB × EG)
      (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _) (IB.prod IG) :=
    TangentBundle.contMDiffVectorBundle
  refine (contMDiff_hom_bundle_iff (fun x ↦ splittingFormAt τ x)).2
    (Trivial.contMDiff_mk_iff.2 ⟨contMDiff_proj _, fun v₀ ↦ ?_⟩)
  set a := proj G P v₀.proj
  have hproj : ContMDiff (IB.prod IG).tangent IB ∞
      (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ proj G P v.proj) :=
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).comp (contMDiff_proj _)
  -- The coordinates at `a` of `[v]` and of `τ (dπ v)`, and the fibre coordinate at `a` of the base
  -- point of `v`, are smooth near `v₀`.
  have h₁ := (contMDiffAt_totalSpace_iff.1 (contMDiff_quotientMk IB IG G P v₀)).2
  have h₂ := (contMDiffAt_totalSpace_iff.1
    ((hτs.comp (contMDiff_anchor IB IG G P)).comp (contMDiff_quotientMk IB IG G P) v₀)).2
  have hg : ContMDiffAt (IB.prod IG).tangent IG ∞ (fun v ↦ fiberCoord G P a v.proj) v₀ :=
    (ManifoldTotalSpace.contMDiffAt_fiberCoord (mem_baseSet_trivializationAt G P a)).comp v₀
      (contMDiffAt_proj _)
  -- The Lie algebra is the model space `EG` by definition.
  refine ((show AdjointModule IG G →L[ℝ] EG from
    (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap).contMDiff.contMDiffAt.comp
      v₀ (hg.inv.smul
        (((ContinuousLinearMap.snd ℝ EB (AdjointModule IG G)).contMDiff.contMDiffAt.comp v₀ h₁).sub
          ((ContinuousLinearMap.snd ℝ EB (AdjointModule IG G)).contMDiff.contMDiffAt.comp v₀
            h₂)))).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuous.continuousAt.preimage_mem_nhds
    (((trivializationAt G P a).open_baseSet.inter (chartAt HB a).open_source).mem_nhds
      ⟨mem_baseSet_trivializationAt G P a, mem_chart_source HB a⟩)] with v hv
  rw [splittingFormAt_eq_of_mem hτ hv.1 hv.2 v.snd]
  obtain ⟨x, w⟩ := v
  simp only [Function.comp_apply, proj_quotientMk, Pi.smul_apply', ContinuousLinearMap.coe_snd']
  rw [quotientMk_mk]
  rfl

variable (τ) in
/-- The **connection form of a smooth splitting** `τ : TB → TP ⧸ G` of the anchor: its value on a
tangent vector `v` at `x` is the vector `X` of `𝔤` with `j [x, X] = τ (dπ v) - [v]`. It is a
connection form (`TauCeti.AtiyahBundle.isConnectionForm_connectionFormOfSplitting`) whose horizontal
splitting is `τ` (`TauCeti.AtiyahBundle.horizontalSplitting_connectionFormOfSplitting`). -/
def connectionFormOfSplitting : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨splittingFormAt τ, contMDiff_splittingFormAt hτ hτs⟩

private theorem connectionFormOfSplitting_apply (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    (connectionFormOfSplitting τ hτ hτs).val x ![v] = splittingFormAt τ x v := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, connectionFormOfSplitting,
    LinearEquiv.apply_symm_apply, ContMDiffSection.coeFn_mk]

/-- **The connection form of a splitting on classes**: `j [x, A_τ v] = τ (dπ v) - [v]`. -/
theorem adjointInclusion_mk_connectionFormOfSplitting (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    adjointInclusion (proj G P x) (AssociatedBundle.mk G
        ((ManifoldTotalSpace.homeomorph G P).symm x).snd
        (AdjointModule.of ((connectionFormOfSplitting τ hτ hτs).val x ![v]))) =
      τ (proj G P x) (mfderiv (IB.prod IG) IB (proj G P) x v) - mk IB IG x v := by
  rw [connectionFormOfSplitting_apply, mk_splittingFormAt,
    adjointInclusion_splittingConnectionMap hτ, anchor_mk]

/-- The class `[x, A_τ v]` is the value of the connection map of `τ` on `[v]`. -/
private theorem mk_connectionFormOfSplitting (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd
        (AdjointModule.of ((connectionFormOfSplitting τ hτ hτs).val x ![v])) =
      splittingConnectionMap τ (proj G P x) (mk IB IG x v) := by
  rw [connectionFormOfSplitting_apply, mk_splittingFormAt]

/-- **The connection form of a smooth splitting is a connection form.** -/
theorem isConnectionForm_connectionFormOfSplitting :
    IsConnectionForm (connectionFormOfSplitting τ hτ hτs) where
  apply_rightFundamentalVectorField x ξ := by
    -- The class of `ξ♯(x)` is `-j [x, ξ]`, on which the connection map of `τ` is `[x, ξ]`.
    refine AdjointModule.of.injective ((AssociatedBundle.mk_bijective (G := G)
      ((ManifoldTotalSpace.homeomorph G P).symm x).snd).1 ?_)
    have hξ : mk IB IG x (rightFundamentalVectorField (IB.prod IG) ξ x) =
        -adjointInclusion (proj G P x) (AssociatedBundle.mk G
          ((ManifoldTotalSpace.homeomorph G P).symm x).snd (AdjointModule.of ξ)) := by
      rw [adjointInclusion_mk, neg_neg]
    rw [mk_connectionFormOfSplitting, hξ, map_neg, splittingConnectionMap_adjointInclusion hτ,
      neg_neg]
  apply_mfderiv_op_smul g x v := by
    -- The class of `d(R_g) v` is that of `v`, and `[x · g, Ad(g⁻¹) X] = [x, X]`.
    obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    set X := (connectionFormOfSplitting τ hτ hτs).val
      (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) ![v]
    set X' := (connectionFormOfSplitting τ hτ hτs).val
      (op g • ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)
      ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y)
        (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) v]
    have hq := quotientMk_smul (IB := IB) (IG := IG) (op g)
      ⟨ManifoldTotalSpace.homeomorph G P ⟨b, p⟩, v⟩
    rw [TangentBundle.smul_mk, quotientMk_mk, quotientMk_mk] at hq
    have h := congrArg (fun w : TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) ↦
      TotalSpace.mk' (AdjointModule IG G) (E := AdjointBundle IG G P) w.proj
        (splittingConnectionMap τ w.proj w.snd)) hq
    rw [← mk_connectionFormOfSplitting hτ hτs, ← mk_connectionFormOfSplitting hτ hτs] at h
    obtain ⟨k, hk⟩ := (AssociatedBundle.totalSpaceMk_mk_eq_iff
      (x := ((ManifoldTotalSpace.homeomorph G P).symm
        (op g • ManifoldTotalSpace.homeomorph G P ⟨b, p⟩), AdjointModule.of X'))
      (y := ((ManifoldTotalSpace.homeomorph G P).symm (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩),
        AdjointModule.of X))).1 h
    have hS : (ManifoldTotalSpace.homeomorph G P).symm
        (op g • ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) = ⟨b, op g • p⟩ := by
      rw [ManifoldTotalSpace.homeomorph_symm_smul_eq, Homeomorph.symm_apply_apply,
        TotalSpace.smul_mk]
    rw [hS, Homeomorph.symm_apply_apply] at hk
    simp only [Prod.mk.injEq, TotalSpace.mk.injEq, heq_eq_eq, true_and] at hk
    -- The first component gives `p = p · (g k)`, so `k = g⁻¹` since the action is free.
    have hgk : g * k = 1 := by
      rw [← PrincipalBundle.division_self (G := G) p, eq_comm, PrincipalBundle.division_eq_iff,
        op_mul, mul_smul]
      exact hk.1.symm
    rw [eq_inv_of_mul_eq_one_right hgk, inv_inv] at hk
    rw [AdjointModule.of.injective (hk.2.trans (AdjointModule.smul_of g X'))]
    exact (Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap _ _).symm

/-- The connection map of the connection form of a splitting is the connection map of the
splitting. -/
private theorem connectionMap_connectionFormOfSplitting (b : B) (w : AtiyahBundle IB IG G P b) :
    connectionMap IB (connectionFormOfSplitting τ hτ hτs) b w = splittingConnectionMap τ b w := by
  induction w using induction_on with | h x v => ?_
  rw [connectionMap_mk (isConnectionForm_connectionFormOfSplitting hτ hτs).apply_mfderiv_op_smul,
    mk_connectionFormOfSplitting]

/-- **The horizontal splitting of the connection form of a smooth splitting `τ` is `τ`.** -/
@[simp]
theorem horizontalSplitting_connectionFormOfSplitting (b : B) :
    horizontalSplitting IB (connectionFormOfSplitting τ hτ hτs) b = τ b := by
  refine ((eq_horizontalSplitting_iff (isConnectionForm_connectionFormOfSplitting hτ
    hτs).apply_rightFundamentalVectorField b (τ b)).2 ⟨ContinuousLinearMap.ext (hτ b),
      ContinuousLinearMap.ext fun u ↦ ?_⟩).symm
  rw [ContinuousLinearMap.comp_apply, connectionMap_connectionFormOfSplitting,
    splittingConnectionMap_apply hτ, zero_apply]

/-- **The connection form of a smooth splitting `τ` is the only connection form whose horizontal
splitting is `τ`.** -/
theorem eq_connectionFormOfSplitting_iff
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A) :
    A = connectionFormOfSplitting τ hτ hτs ↔ ∀ b, horizontalSplitting IB A b = τ b := by
  refine ⟨fun h b ↦ ?_, fun h ↦ eq_of_horizontalSplitting_eq hA
    (isConnectionForm_connectionFormOfSplitting hτ hτs) fun b ↦ ?_⟩
  · rw [h, horizontalSplitting_connectionFormOfSplitting]
  · rw [h, horizontalSplitting_connectionFormOfSplitting]

/-! ### Connections and splittings -/

variable (IB IG G P) in
/-- **Connections are the smooth splittings of the Atiyah sequence.** A connection form `A`
corresponds to its horizontal splitting `TB → TP ⧸ G`, a smooth right inverse of the anchor, and
every smooth right inverse of the anchor arises from exactly one connection form. -/
def connectionFormSplittingEquiv :
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 // IsConnectionForm A} ≃
      {τ : ∀ b, TangentSpace IB b →L[ℝ] AtiyahBundle IB IG G P b //
        (∀ b u, anchor b (τ b u) = u) ∧
          ContMDiff (IB.prod 𝓘(ℝ, EB)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
            (fun u : TangentBundle IB B ↦
              TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G P) u.proj
                (τ u.proj u.snd))} where
  toFun A := ⟨horizontalSplitting IB A.val, anchor_horizontalSplitting,
    contMDiff_horizontalSplitting IB A.property⟩
  invFun τ := ⟨connectionFormOfSplitting τ.val τ.property.left τ.property.right,
    isConnectionForm_connectionFormOfSplitting τ.property.left τ.property.right⟩
  left_inv A := Subtype.ext ((eq_connectionFormOfSplitting_iff anchor_horizontalSplitting
    (contMDiff_horizontalSplitting IB A.property) A.property).2 fun _ ↦ rfl).symm
  right_inv τ := Subtype.ext
    (funext (horizontalSplitting_connectionFormOfSplitting τ.property.left τ.property.right))

/-- The splitting of a connection form is its horizontal splitting. -/
@[simp]
theorem coe_connectionFormSplittingEquiv_apply
    (A : {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 // IsConnectionForm A}) :
    (connectionFormSplittingEquiv IB IG G P A : ∀ b, TangentSpace IB b →L[ℝ] _) =
      horizontalSplitting IB A.val := by
  unfold connectionFormSplittingEquiv
  rfl

/-- The connection form of a smooth splitting is `connectionFormOfSplitting`. -/
@[simp]
theorem coe_connectionFormSplittingEquiv_symm_apply (τ) :
    ((connectionFormSplittingEquiv IB IG G P).symm τ :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
      connectionFormOfSplitting τ.val τ.property.left τ.property.right := by
  unfold connectionFormSplittingEquiv
  rfl

end TauCeti.AtiyahBundle
