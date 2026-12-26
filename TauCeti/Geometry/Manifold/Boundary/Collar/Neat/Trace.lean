/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Neat.Isotopy
public import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The collared trace of a neat isotopy

Keeping time as a target coordinate turns the stabilized neat isotopy into a map of
cylinders. We run the rotation during the middle half of the interval so that both ends
are genuine products. The side has one collar width valid for all times, even when the
source is noncompact.

For compact sources the trace is a closed embedding. Its differential is injective at
positive differentiability order, including at the corners. On the end collars, projection
away from time identifies the quotient by its tangent image with the normal space of
the stabilized slice. This gives the fibre identification needed to restrict normal data
of the cylinder to either end.
-/

public section

noncomputable section

open Function Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {k : WithTop ℕ∞} (c : SmoothCollar n k M) (Φ₀ Φ₁ : M → V × ℝ)

local notation "IM" => 𝓡∂ (n + 1)
local notation "JV" => 𝓘(ℝ, (V × V) × ℝ)
local notation "T" => 𝓡∂ 1

/-- The time-preserving trace of the stabilized isotopy, stationary in space on the first
and last quarters of the interval. -/
def neatIsotopyTrace (p : unitInterval × M) : unitInterval × (V × V) × ℝ :=
  (p.1, c.neatIsotopy Φ₀ Φ₁ (2 * (p.1 : ℝ) - 1 / 2) p.2)

/-- The trace runs the neat isotopy at twice the speed, starting at time one quarter. -/
theorem neatIsotopyTrace_apply (p : unitInterval × M) :
    c.neatIsotopyTrace Φ₀ Φ₁ p =
      (p.1, c.neatIsotopy Φ₀ Φ₁ (2 * (p.1 : ℝ) - 1 / 2) p.2) := (rfl)

@[simp] theorem neatIsotopyTrace_fst (p : unitInterval × M) :
    (c.neatIsotopyTrace Φ₀ Φ₁ p).1 = p.1 := (rfl)

@[simp] theorem neatIsotopyTrace_snd (p : unitInterval × M) :
    (c.neatIsotopyTrace Φ₀ Φ₁ p).2 = c.neatIsotopy Φ₀ Φ₁ (2 * (p.1 : ℝ) - 1 / 2) p.2 := (rfl)

theorem neatIsotopyTrace_snd_snd (p : unitInterval × M) :
    (c.neatIsotopyTrace Φ₀ Φ₁ p).2.2 = c.globalDepth p.2 := by
  simp

/-- On the incoming collar the trace pairs the stabilized tangential coordinates of
`Φ₀` with the global depth and preserves time. -/
theorem neatIsotopyTrace_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 4) (x : M) :
    c.neatIsotopyTrace Φ₀ Φ₁ (t, x) = (t, ((Φ₀ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopyTrace_apply, neatIsotopy_of_nonpos _ _ _ (by dsimp; linarith)]

/-- On the outgoing collar the trace pairs the stabilized tangential coordinates of
`Φ₁` with the global depth and preserves time. -/
theorem neatIsotopyTrace_of_ge {t : unitInterval} (ht : 3 / 4 ≤ (t : ℝ)) (x : M) :
    c.neatIsotopyTrace Φ₀ Φ₁ (t, x) = (t, ((Φ₁ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopyTrace_apply, neatIsotopy_of_one_le _ _ _ (by dsimp; linarith)]

@[simp] theorem neatIsotopyTrace_zero (x : M) :
    c.neatIsotopyTrace Φ₀ Φ₁ (0, x) = (0, ((Φ₀ x).1, 0), c.globalDepth x) :=
  c.neatIsotopyTrace_of_le Φ₀ Φ₁ (by norm_num) x

@[simp] theorem neatIsotopyTrace_one (x : M) :
    c.neatIsotopyTrace Φ₀ Φ₁ (1, x) = (1, ((Φ₁ x).1, 0), c.globalDepth x) :=
  c.neatIsotopyTrace_of_ge Φ₀ Φ₁ (by norm_num) x

variable {c Φ₀ Φ₁}

/-- Wherever the tangential coordinates agree, the trace is a product for all time. -/
@[simp] theorem neatIsotopyTrace_of_fst_eq (c : SmoothCollar n k M) {x : M}
    (h : (Φ₀ x).1 = (Φ₁ x).1) (t : unitInterval) :
    c.neatIsotopyTrace Φ₀ Φ₁ (t, x) = (t, ((Φ₀ x).1, 0), c.globalDepth x) := by
  simp only [neatIsotopyTrace_apply, neatIsotopy_of_fst_eq _ h]

namespace IsNeatEmbedding

variable (h₀ : c.IsNeatEmbedding Φ₀) (h₁ : c.IsNeatEmbedding Φ₁)

include h₀ h₁

/-- The trace is jointly `C^l` up to all faces of the cylinder for `l ≤ k` and `l ≤ ∞`. -/
theorem contMDiff_neatIsotopyTrace {l : WithTop ℕ∞} (hl : l ≤ k) (hl_top : l ≤ ∞) :
    ContMDiff ((T).prod IM) ((T).prod JV) l (c.neatIsotopyTrace Φ₀ Φ₁) := by
  have ht : ContMDiff ((T).prod IM) 𝓘(ℝ) l
      (fun p : unitInterval × M ↦ 2 * (p.1 : ℝ) - 1 / 2) :=
    ((by fun_prop : ContDiff ℝ l fun t : ℝ ↦ 2 * t - 1 / 2).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst))
  have h := c.contMDiff_neatIsotopy hl_top (h₀.contMDiff.of_le hl) (h₁.contMDiff.of_le hl)
    (h₀.contMDiff_globalDepth.of_le hl)
  exact contMDiff_fst.prodMk (h.comp (ht.prodMk contMDiff_snd))

/-- The trace of two neat embeddings of a compact manifold is a closed embedding. -/
theorem isClosedEmbedding_neatIsotopyTrace [CompactSpace M] :
    IsClosedEmbedding (c.neatIsotopyTrace Φ₀ Φ₁) := by
  have hc := (h₀.contMDiff_neatIsotopyTrace h₁ (l := 0) bot_le bot_le).continuous
  exact hc.snd.isClosedEmbedding_fst_prod fun t ↦
    (h₀.neatIsotopy h₁ (2 * (t : ℝ) - 1 / 2)).isClosedEmbedding.injective

/-- The differential of the trace is injective, including at the corners. -/
theorem mfderiv_neatIsotopyTrace_injective (hk : 1 ≤ k)
    (p : unitInterval × M) :
    Injective (mfderiv ((T).prod IM) ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁) p) := by
  have hd := (h₀.contMDiff_neatIsotopyTrace h₁ hk (by simp)).snd.mdifferentiableAt
    one_ne_zero (x := p)
  -- The second projection of the trace at fixed time reduces to the reparametrized slice.
  exact hd.injective_mfderiv_fst_prod_iff.mpr
    ((h₀.neatIsotopy h₁ (2 * (p.1 : ℝ) - 1 / 2)).mfderiv_injective p.2)

/-- The side collar is a product in the depth variable with a single width for all times. -/
theorem exists_neatIsotopyTrace_apply_collar_eq :
    ∃ ε > 0, ∀ (t : unitInterval)
      (p : ↥(ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) M) × normalIioOpens 1),
      (p.2 : EuclideanHalfSpace 1).val 0 < ε →
      c.neatIsotopyTrace Φ₀ Φ₁ (t, c p) =
        (t, (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2) p.1).1,
          (p.2 : EuclideanHalfSpace 1).val 0) := by
  obtain ⟨ε, hε, hc⟩ := h₀.exists_neatIsotopy_apply_collar_eq h₁
  exact ⟨ε, hε, fun t p hp ↦ Prod.ext rfl (hc (2 * (t : ℝ) - 1 / 2) p hp)⟩

/-- On either open end collar the trace differential is the product of the identity in time
and the differential of the stabilized slice. -/
theorem mfderiv_neatIsotopyTrace_of_lt_or_gt (hk : 1 ≤ k) {t : unitInterval}
    (ht : (t : ℝ) < 1 / 4 ∨ 3 / 4 < (t : ℝ)) (x : M) :
    mfderiv ((T).prod IM) ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁) (t, x) =
      (ContinuousLinearMap.id ℝ (TangentSpace T t)).prodMap
        (mfderiv IM JV (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2)) x) := by
  let e := c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2)
  have hc : ContinuousAt (fun p : unitInterval × M ↦ (p.1 : ℝ)) (t, x) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
  have he : c.neatIsotopyTrace Φ₀ Φ₁ =ᶠ[𝓝 (t, x)] Prod.map id e := by
    rcases ht with ht | ht
    · filter_upwards [hc.eventually (gt_mem_nhds ht)] with p hp
      exact (c.neatIsotopyTrace_of_le Φ₀ Φ₁ (t := p.1) hp.le p.2).trans
        (Prod.ext rfl (c.neatIsotopy_of_nonpos Φ₀ Φ₁
          (t := 2 * (t : ℝ) - 1 / 2) (by linarith) p.2).symm)
    · filter_upwards [hc.eventually (lt_mem_nhds ht)] with p hp
      exact (c.neatIsotopyTrace_of_ge Φ₀ Φ₁ (t := p.1) hp.le p.2).trans
        (Prod.ext rfl (c.neatIsotopy_of_one_le Φ₀ Φ₁
          (t := 2 * (t : ℝ) - 1 / 2) (by linarith) p.2).symm)
  have hd : MDifferentiableAt IM JV e x :=
    ((h₀.neatIsotopy h₁ _).contMDiff.of_le hk).mdifferentiableAt one_ne_zero
  rw [he.mfderiv_eq, mfderiv_prodMap mdifferentiableAt_id hd, mfderiv_id]
  -- The tangent-space cast is the identity on the common product model.
  rfl

variable (hk : 1 ≤ k) {t : unitInterval} (ht : (t : ℝ) < 1 / 4 ∨ 3 / 4 < (t : ℝ)) (x : M)

/-- On either end collar, forgetting the time coordinate identifies the normal fibre of
the trace with the normal fibre of its stabilized slice. Both are taken as tangent quotients. -/
def neatIsotopyTraceNormalEquiv :
    (TangentSpace ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁ (t, x)) ⧸
      (mfderiv ((T).prod IM) ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁) (t, x)).range) ≃ₗ[ℝ]
    TangentSpace JV (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2) x) ⧸
      (mfderiv IM JV (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2)) x).range :=
  let g := (mfderiv IM JV (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2)) x).toLinearMap
  let f := LinearMap.id (R := ℝ) (M := TangentSpace T t)
  let y := (t, c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2) x)
  let e := ((tangentSpaceCast ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁ (t, x)) y).trans
    (Manifold.tangentSpaceProdEquiv (I := T) (J := JV) y)).toLinearEquiv
  have hr : (mfderiv ((T).prod IM) ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁) (t, x)).range.map
      e.toLinearMap = LinearMap.range (f.prodMap g) := by
    rw [← LinearMap.range_comp, h₀.mfderiv_neatIsotopyTrace_of_lt_or_gt h₁ hk ht x]
    -- The product tangent equivalence and the product derivative act on the same model vectors.
    ext v
    simp only [LinearMap.mem_range, LinearMap.comp_apply, e, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
      Manifold.tangentSpaceProdEquiv_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw⟩⟩
  (Submodule.Quotient.equiv _ _ e hr).trans
    (LinearMap.cokerProdMapEquivOfSurjective g (f := f) surjective_id)

/-- The normal identification projects a representative onto its spatial coordinate. -/
@[simp] theorem neatIsotopyTraceNormalEquiv_mk
    (v : TangentSpace ((T).prod JV) (c.neatIsotopyTrace Φ₀ Φ₁ (t, x))) :
    h₀.neatIsotopyTraceNormalEquiv h₁ hk ht x (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := (mfderiv IM JV
        (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2)) x).range)
        ((tangentSpaceCastModel JV _).symm
          (tangentSpaceCastModel ((T).prod JV) _ v).2) := by
  unfold neatIsotopyTraceNormalEquiv
  rw [LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearMap.cokerProdMapEquivOfSurjective_mk]
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.trans_apply]
  rw [Manifold.tangentSpaceProdEquiv_apply]
  -- Both casts use the identity on the common model coordinates.
  rfl

/-- A slice normal class lifts to the trace with zero time component. -/
@[simp] theorem neatIsotopyTraceNormalEquiv_symm_mk
    (v : TangentSpace JV (c.neatIsotopy Φ₀ Φ₁ (2 * (t : ℝ) - 1 / 2) x)) :
    (h₀.neatIsotopyTraceNormalEquiv h₁ hk ht x).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := (mfderiv ((T).prod IM) ((T).prod JV)
        (c.neatIsotopyTrace Φ₀ Φ₁) (t, x)).range)
        ((tangentSpaceCastModel ((T).prod JV) _).symm (0, tangentSpaceCastModel JV _ v)) := by
  rw [LinearEquiv.symm_apply_eq, neatIsotopyTraceNormalEquiv_mk]
  simp

end IsNeatEmbedding

end TauCeti.SmoothCollar
