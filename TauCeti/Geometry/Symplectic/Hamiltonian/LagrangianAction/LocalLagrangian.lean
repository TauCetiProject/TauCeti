/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# A Lagrangian in local coordinates

For a time-dependent Lagrangian on the tangent bundle, `φ.localLagrangian L` reads
position and velocity in the chart `φ`. Pullback uses the tangent map of the inverse
chart. A chart of positive order recovers the original value on every vector over
its source. Taking the tangent map costs one order of differentiability.
-/

public section

noncomputable section

open Function Filter
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {t : ℝ} {n : WithTop ℕ∞}

/-- Pull a time-dependent Lagrangian back along the tangent map of the inverse chart. -/
def localLagrangian (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F n)
    (L : ℝ → TangentBundle I Q → ℝ) (r : ℝ) (z : F × F) : ℝ :=
  L r (tangentMap 𝓘(ℝ, F) I φ.symm ⟨z.1, z.2⟩)

variable {L : ℝ → TangentBundle I Q → ℝ}

/-- Evaluate the local Lagrangian at an arbitrary pair of model coordinates. -/
theorem localLagrangian_apply (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F n)
    (L : ℝ → TangentBundle I Q → ℝ) (r : ℝ) (z : F × F) :
    φ.localLagrangian L r z = L r (tangentMap 𝓘(ℝ, F) I φ.symm ⟨z.1, z.2⟩) :=
  (rfl)

/-- In chart coordinates the local Lagrangian has its original value on every velocity. -/
@[simp]
theorem localLagrangian_apply_mfderiv (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F n) (hn : n ≠ 0)
    (L : ℝ → TangentBundle I Q → ℝ) (t : ℝ) {x : Q} (hφ : x ∈ φ.source)
    (v : TangentSpace I x) :
    φ.localLagrangian L t (φ x, mfderiv I 𝓘(ℝ, F) φ x v) = L t ⟨x, v⟩ :=
  congrArg (L t) (φ.tangentMap_symm_apply hn ⟨x, v⟩ hφ)

variable [IsManifold I 1 Q]

/-- Joint regularity of the Lagrangian in chart coordinates. -/
theorem contDiffAt_localLagrangian (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F n)
    {m : WithTop ℕ∞} (hm : m + 1 ≤ n)
    {x : Q} {v : TangentSpace I x}
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) m (uncurry L)
      (t, (⟨x, v⟩ : TangentBundle I Q)))
    (hφ : x ∈ φ.source) :
    ContDiffAt ℝ m (uncurry (φ.localLagrangian L))
      (t, φ x, mfderiv I 𝓘(ℝ, F) φ x v) := by
  have hn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hm)
  let y := φ x
  let u : F := mfderiv I 𝓘(ℝ, F) φ x v
  have hu : tangentMap 𝓘(ℝ, F) I φ.symm ⟨y, u⟩ = (⟨x, v⟩ : TangentBundle I Q) :=
    φ.tangentMap_symm_apply hn ⟨x, v⟩ hφ
  have htangent : ContMDiffAt 𝓘(ℝ, F).tangent I.tangent m
      (tangentMap 𝓘(ℝ, F) I φ.symm) (⟨y, u⟩ : TangentBundle 𝓘(ℝ, F) F) :=
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds
      (φ.map_source hφ))).contMDiffAt_tangentMap hm
  have hmk : ContMDiff 𝓘(ℝ, ℝ × F × F) 𝓘(ℝ, F).tangent m
      (fun z : ℝ × F × F ↦ (⟨z.2.1, z.2.2⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    contMDiff_tangentBundle_mk_modelSpace contDiff_snd.fst.contMDiff contDiff_snd.snd.contMDiff
  have hp : ContMDiffAt 𝓘(ℝ, ℝ × F × F) (𝓘(ℝ, ℝ).prod I.tangent) m
      (fun z : ℝ × F × F ↦ (z.1, tangentMap 𝓘(ℝ, F) I φ.symm ⟨z.2.1, z.2.2⟩)) (t, y, u) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (htangent.comp (t, y, u) hmk.contMDiffAt)
  rw [← hu] at hL
  exact (hL.comp (t, y, u) hp).contDiffAt

/-- Near an interior chart centre, the Lagrangian in the preferred tangent chart
agrees with the tangent pullback of the local Lagrangian by the chart transition. -/
theorem eventually_localLagrangian_comp_extChartAt_symm
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F n) (hn : n ≠ 0)
    (L : ℝ → TangentBundle I Q → ℝ) {x : Q} (hφ : x ∈ φ.source) :
    ∀ᶠ y in 𝓝 (extChartAt I x x), ∀ (t : ℝ) (u : E),
      L t ((extChartAt I.tangent (⟨x, 0⟩ : TangentBundle I Q)).symm (y, u)) =
        φ.localLagrangian L t ((φ ∘ (extChartAt I x).symm) y,
          fderiv ℝ (φ ∘ (extChartAt I x).symm) y u) := by
  have hx := φ.isInteriorPoint_of_mem_source hn hφ
  let e := extChartAt I x
  have hr : ∀ᶠ y in 𝓝 (e x), Set.range I ∈ 𝓝 y :=
    eventually_mem_nhds_iff.mpr (mem_interior_iff_mem_nhds.mp hx)
  have he : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hx)
  have hc : ContinuousAt e.symm (e x) :=
    continuousAt_extChartAt_symm (I := I) x
  have hev : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ φ.source :=
    (show ∀ᶠ z in 𝓝 (e x), z ∈ e.target from he).and (by
      apply hc.preimage_mem_nhds
      rw [e.left_inv (mem_extChartAt_source (I := I) x)]
      exact φ.open_source.mem_nhds hφ)
  filter_upwards [hev, hr] with y hy hry
  intro t u
  let S := 𝓘(ℝ, E)
  have hd : MDifferentiableAt S I e.symm y :=
    (mdifferentiableWithinAt_extChartAt_symm hy.1).mdifferentiableAt hry
  rw [TangentBundle.extChartAt_symm_eq_tangentMap _ hy.1 hry, localLagrangian_apply]
  have hcomp := tangentMap_comp_at (⟨y, u⟩ : TangentBundle S E)
    (φ.mdifferentiableAt hn hy.2) hd
  have hcancel := φ.tangentMap_symm_apply hn (tangentMap S I e.symm ⟨y, u⟩) hy.2
  have hmodel : tangentMap S 𝓘(ℝ, F) (φ ∘ e.symm) ⟨y, u⟩ =
      ⟨(φ ∘ e.symm) y, fderiv ℝ (φ ∘ e.symm) y u⟩ := by
    simp only [tangentMap]
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply (I := S) (φ ∘ e.symm) y u,
      TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (φ ∘ e.symm) y u,
      NormedSpace.fromTangentSpace_symm_apply]
  rw [← hcomp, hmodel] at hcancel
  exact congrArg (L t) hcancel.symm

end PartialDiffeomorph
