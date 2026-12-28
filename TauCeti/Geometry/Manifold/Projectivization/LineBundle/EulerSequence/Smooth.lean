/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.EulerSequence.Splitting
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Smooth Euler splitting on the total spaces

The Hermitian splitting and its inverse are smooth on the underlying real manifolds of the
native bundles. Writing the trivial-line coordinate separately identifies the target total space
with the product of the scalar field and the native tangent bundle.
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

namespace Projectivization

variable {n : ℕ}

private theorem tangentTrivialization_eulerChart
    {x₀ x : ℙ ℂ (Fin (n + 1) → ℂ)} (h : x ∈ affineOpen ((eulerMiddle n).indexAt x₀))
    (t : TangentSpace 𝓘(ℂ, Fin n → ℂ) x) :
    (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x₀ ⟨x, t⟩).2 =
      mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (affineChart ((eulerMiddle n).indexAt x₀)) x t := by
  let j := (eulerMiddle n).indexAt x₀
  have hchart : chartAt (Fin n → ℂ) x₀ = affineOpenPartialHomeomorph j := by
    rw [show j = (exists_mem_affineOpen x₀).choose from twistSumCore_indexAt _ _]
    rfl
  have hx : x ∈ (chartAt (Fin n → ℂ) x₀).source := by
    rw [hchart]
    change x ∈ (affineOpenPartialHomeomorph j).toPartialEquiv.source
    rwa [affineOpenPartialHomeomorph_toPartialEquiv, affineChart_source]
  have htriv : x ∈ (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x₀).baseSet := hx
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ htriv,
    TangentBundle.continuousLinearMapAt_trivializationAt hx]
  have heq : (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀ : ℙ ℂ (Fin (n + 1) → ℂ) → Fin n → ℂ) =
      (affineChart j) := by
    simp only [extChartAt, hchart]
    exact funext (affineOpenPartialHomeomorph_extend_apply j)
  rw [heq]
  rfl

/-- The Hermitian splitting gives a smooth map on the native total spaces. -/
theorem contMDiff_eulerSplitting :
    ContMDiff (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ))
      (𝓘(ℝ, ℂ).prod (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ))) ∞
      (fun p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
        ((eulerSplitting p.proj p.snd).1,
          TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) p.proj
            (eulerSplitting p.proj p.snd).2)) := by
  intro p
  let j := (eulerMiddle n).indexAt p.proj
  have hU := (isOpen_affineOpen j).mem_nhds (mem_affineOpen_twistSumCore_indexAt _ p.proj)
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ∞) (IB := 𝓘(ℂ, Fin n → ℂ))
    (IM := 𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
    (f := fun q : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦ q)
    (x₀ := p)).1 contMDiffAt_id
  have hchart := ((contMDiffOn_affineChart j ∞).contMDiffAt hU).comp p hid.1
  have hcoordC := hchart.prodMk_space hid.2
  have hcoord := hcoordC.restrictScalars ℝ
  simp only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] at hcoord
  have hfunc : ContDiff ℝ ∞ (fun v : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      radialScalar (j.insertNth (α := fun _ ↦ ℂ) 1 v.1) v.2) :=
    contDiff_fst.comp (contDiff_eulerSplittingCoordinates j)
  have hscalar := hfunc.contDiffAt.contMDiffAt.comp p hcoord
  have hscalar' : ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
        (eulerSplitting q.proj q.snd).1) p := by
    refine hscalar.congr_of_eventuallyEq ?_
    filter_upwards [hid.1.continuousAt.preimage_mem_nhds hU] with q hq
    rcases q with ⟨x, a⟩
    change (eulerSplitting x a).1 =
      radialScalar (j.insertNth 1 (affineChart j x)) (((eulerMiddle n).localTriv j ⟨x, a⟩).2)
    exact (eulerSplitting_fst x a).trans (eulerRadialCoefficient_localTriv hq a)
  have htangent := (contMDiff_eulerQuotient (n := n)).of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have htangentR : ContMDiff (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ))
      (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) ∞
      (fun q : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
        TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) q.proj
          (eulerQuotient q.proj q.snd)) := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      htangent.restrictScalars ℝ
  simpa only [eulerSplitting_snd] using hscalar'.prodMk (htangentR p)

/-- The inverse Hermitian splitting is smooth on the native total spaces. -/
theorem contMDiff_eulerSplittingInverse :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)))
      (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) ∞
      (fun p : ℂ × TangentBundle 𝓘(ℂ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) ↦
        TotalSpace.mk' (Fin (n + 1) → ℂ) (E := (eulerMiddle n).Fiber) p.2.proj
          ((eulerSplitting p.2.proj).symm (p.1, p.2.snd))) := by
  intro p
  let j := (eulerMiddle n).indexAt p.2.proj
  have hU := (isOpen_affineOpen j).mem_nhds (mem_affineOpen_twistSumCore_indexAt _ p.2.proj)
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ∞) (IB := 𝓘(ℂ, Fin n → ℂ))
    (IM := 𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
    (f := fun q : TangentBundle 𝓘(ℂ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) ↦ q)
    (x₀ := p.2)).1 contMDiffAt_id
  let I := 𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin n → ℂ)
  have hsnd : ContMDiffAt (𝓘(ℂ, ℂ).prod I) I ∞ Prod.snd p := contMDiffAt_snd
  have hfst : ContMDiffAt (𝓘(ℂ, ℂ).prod I) 𝓘(ℂ, ℂ) ∞ Prod.fst p := contMDiffAt_fst
  have hbaseC := hid.1.comp p hsnd
  have hbase : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)))
      𝓘(ℝ, Fin n → ℂ) ∞ (fun q : ℂ × TangentBundle 𝓘(ℂ, Fin n → ℂ)
        (ℙ ℂ (Fin (n + 1) → ℂ)) ↦ q.2.proj) p := by
    have h := hbaseC.restrictScalars ℝ
    simp only [I, ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] at h
    exact h
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hbase, ?_⟩
  have hbaseChart := ((contMDiffOn_affineChart j ∞).contMDiffAt hU).comp p hbaseC
  have htan := hid.2.comp p hsnd
  have hcoordC := hbaseChart.prodMk_space (hfst.prodMk_space htan)
  have hcoord := hcoordC.restrictScalars ℝ
  simp only [I, ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars]
    at hcoord
  have hnorm :=
    (contDiff_eulerSplittingInverseCoordinates (r := ∞) j).contDiffAt.contMDiffAt.comp p hcoord
  refine hnorm.congr_of_eventuallyEq ?_
  filter_upwards [hbase.continuousAt.preimage_mem_nhds hU] with q hq
  rcases q with ⟨c, x, t⟩
  have hxt := tangentTrivialization_eulerChart hq t
  have hEq := congrArg (fun u : Fin n → ℂ ↦ c • j.insertNth 1 (affineChart j x) +
    orthogonalPart (j.insertNth 1 (affineChart j x)) (j.insertNth 0 u)) hxt.symm
  exact (eulerSplittingInverse_localTriv hq c t).trans hEq

/-- The Euler middle bundle is smoothly isomorphic over the identity to the sum of the
trivial line and the native tangent bundle. The fibre equivalences are complex linear. -/
def eulerSplittingDiffeomorph (n : ℕ) :
    TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ≃ₘ^∞⟮
      𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (n + 1) → ℂ),
      𝓘(ℝ, ℂ).prod (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ))⟯
      (ℂ × TangentBundle 𝓘(ℂ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))) where
  toFun p := ((eulerSplitting p.proj p.snd).1,
    TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) p.proj
      (eulerSplitting p.proj p.snd).2)
  invFun p := TotalSpace.mk' (Fin (n + 1) → ℂ) (E := (eulerMiddle n).Fiber) p.2.proj
    ((eulerSplitting p.2.proj).symm (p.1, p.2.snd))
  left_inv := fun ⟨x, a⟩ ↦ congrArg (TotalSpace.mk' _ (E := (eulerMiddle n).Fiber) x)
    ((eulerSplitting x).symm_apply_apply a)
  right_inv := fun ⟨c, x, t⟩ ↦
    congrArg (fun z : ℂ × TangentSpace 𝓘(ℂ, Fin n → ℂ) x ↦
      (z.1, TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) x z.2))
      ((eulerSplitting x).apply_symm_apply (c, t))
  contMDiff_toFun := contMDiff_eulerSplitting
  contMDiff_invFun := contMDiff_eulerSplittingInverse

/-- The bundle splitting covers the identity on projective space. -/
theorem eulerSplittingDiffeomorph_proj (p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber) :
    ((eulerSplittingDiffeomorph n) p).2.proj = p.proj := by
  rfl

end Projectivization
