/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# Complex-source graph charts from real-parametric charts

A real-parametric adapted chart can be used over a complex source by taking `Re z` as the
parameter and retaining `Im z`. The graph chart and its inverse inherit the `C^m` regularity of
the real chart inverse and of the real chart, in both real source variables and the fiber
coordinate. Convergence is transferred pointwise, in each direction separately: if the real chart
inverses are eventually `C^n` on an open window and converge in `C^n` at the real reading
`(re z, y)` of a point `(z, y)`, then the graph charts converge in `C^n` at that point; likewise,
if the real charts are eventually `C^n` on an open window and converge at the real reading of a
point, then the inverse graph charts converge at that point.
-/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff

namespace OpenPartialHomeomorph

section Conversion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend a real-parametric chart to a graph chart over the complex plane. The chart acts on
the real part of the parameter and the target reading, and carries the imaginary part along
unchanged. Its direction is from the original target to the flattened coordinates. -/
def complexGraphFromRealParametricChart
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) :
    OpenPartialHomeomorph (ℂ × E) (ℂ × (F × F)) :=
  (imReProdEquiv E).toHomeomorph.toOpenPartialHomeomorph.trans <|
    ((OpenPartialHomeomorph.refl ℝ).prod (c.symm.trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ F F).toHomeomorph.toOpenPartialHomeomorph)).trans
      (imReProdEquiv (F × F)).symm.toHomeomorph.toOpenPartialHomeomorph

/-- The graph chart reads the real chart inverse and retains the source imaginary part. -/
@[simp]
theorem complexGraphFromRealParametricChart_apply
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) (z : ℂ) (v : E) :
    complexGraphFromRealParametricChart c (z, v) =
      (⟨(c.symm (z.re, v)).1.1, z.im⟩, ((c.symm (z.re, v)).1.2, (c.symm (z.re, v)).2)) := by
  simp [complexGraphFromRealParametricChart]

/-- The inverse graph chart reads the real chart forward and retains the source imaginary part. -/
@[simp]
theorem complexGraphFromRealParametricChart_symm_apply
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) (z : ℂ) (v : F × F) :
    (complexGraphFromRealParametricChart c).symm (z, v) =
      (⟨(c ((z.re, v.1), v.2)).1, z.im⟩, (c ((z.re, v.1), v.2)).2) := by
  obtain ⟨v₁, v₂⟩ := v
  simp [complexGraphFromRealParametricChart]

/-- The source is the preimage of the real chart target under the real-parameter reading. -/
@[simp]
theorem mem_complexGraphFromRealParametricChart_source
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) (z : ℂ) (v : E) :
    (z, v) ∈ (complexGraphFromRealParametricChart c).source ↔ (z.re, v) ∈ c.target := by
  simp [complexGraphFromRealParametricChart]

/-- The target is the preimage of the real chart source under the real-parameter reading. -/
@[simp]
theorem mem_complexGraphFromRealParametricChart_target
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) (z : ℂ) (v : F × F) :
    (z, v) ∈ (complexGraphFromRealParametricChart c).target ↔ ((z.re, v.1), v.2) ∈ c.source := by
  obtain ⟨v₁, v₂⟩ := v
  simp [complexGraphFromRealParametricChart]

/-- A real chart that preserves its parameter gives a graph chart preserving the
complex parameter. -/
theorem fst_complexGraphFromRealParametricChart
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E))
    (h : ∀ q ∈ c.source, (c q).1 = q.1.1)
    (q : ℂ × E) (hq : q ∈ (complexGraphFromRealParametricChart c).source) :
    (complexGraphFromRealParametricChart c q).1 = q.1 := by
  obtain ⟨z, v⟩ := q
  let y := c.symm (z.re, v)
  have hq' := (mem_complexGraphFromRealParametricChart_source c z v).1 hq
  have hc : c y = (z.re, v) := c.right_inv hq'
  have hy : y.1.1 = z.re :=
    (h y (c.map_target hq')).symm.trans (congrArg Prod.fst hc)
  rw [complexGraphFromRealParametricChart_apply]
  exact Complex.ext hy rfl

/-- At a fixed complex parameter the graph chart reads the real chart inverse at its real part. -/
theorem complexGraphFromRealParametricChart_slice_apply
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E))
    (h : ∀ q ∈ c.source, (c q).1 = q.1.1) (z : ℂ) (v : E) :
    ((complexGraphFromRealParametricChart c).slice
      (fst_complexGraphFromRealParametricChart c h) z) v =
      ((c.symm (z.re, v)).1.2, (c.symm (z.re, v)).2) := by
  rw [slice_apply, complexGraphFromRealParametricChart_apply]

/-- The inverse slice reads the real chart forward at the real part of the parameter. -/
theorem complexGraphFromRealParametricChart_slice_symm_apply
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E))
    (h : ∀ q ∈ c.source, (c q).1 = q.1.1) (z : ℂ) (v : F × F) :
    ((complexGraphFromRealParametricChart c).slice
      (fst_complexGraphFromRealParametricChart c h) z).symm v =
      (c ((z.re, v.1), v.2)).2 := by
  rw [slice_symm_apply, complexGraphFromRealParametricChart_symm_apply]

private def realParameter (q : ℂ × E) : ℝ × E := (q.1.re, q.2)

private def normalParameter (q : ℂ × (F × F)) : (ℝ × F) × F := ((q.1.re, q.2.1), q.2.2)

private def forwardCoordinates (q : (ℂ × E) × ((ℝ × F) × F)) : ℂ × (F × F) :=
  (imReProdEquiv (F × F)).symm (q.1.1.im, (q.2.1.1, (q.2.1.2, q.2.2)))

private def inverseCoordinates (q : (ℂ × (F × F)) × (ℝ × E)) : ℂ × E :=
  (imReProdEquiv E).symm (q.1.1.im, q.2)

private theorem contDiff_realParameter {n : ℕ∞ω} : ContDiff ℝ n (realParameter (E := E)) :=
  (reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd

private theorem contDiff_normalParameter {n : ℕ∞ω} : ContDiff ℝ n (normalParameter (F := F)) :=
  ((reCLM.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)

private theorem contDiff_forwardCoordinates {n : ℕ∞ω} :
    ContDiff ℝ n (forwardCoordinates (E := E) (F := F)) := by
  have him : ContDiff ℝ n (fun q : (ℂ × E) × ((ℝ × F) × F) ↦ q.1.1.im) :=
    imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hre : ContDiff ℝ n (fun q : (ℂ × E) × ((ℝ × F) × F) ↦ q.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  exact (imReProdEquiv (F × F)).symm.contDiff.comp (him.prodMk (hre.prodMk
    ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))))

private theorem contDiff_inverseCoordinates {n : ℕ∞ω} :
    ContDiff ℝ n (inverseCoordinates (E := E) (F := F)) := by
  have him : ContDiff ℝ n (fun q : (ℂ × (F × F)) × (ℝ × E) ↦ q.1.1.im) :=
    imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  exact (imReProdEquiv E).symm.contDiff.comp (him.prodMk contDiff_snd)

private theorem graph_coe (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) :
    ⇑(complexGraphFromRealParametricChart c) =
      fun q ↦ forwardCoordinates (q, c.symm (realParameter q)) := by
  funext q
  obtain ⟨z, v⟩ := q
  simp [forwardCoordinates, realParameter]

private theorem graph_symm_coe (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) :
    ⇑(complexGraphFromRealParametricChart c).symm =
      fun q ↦ inverseCoordinates (q, c (normalParameter q)) := by
  funext q
  obtain ⟨z, v⟩ := q
  simp [inverseCoordinates, normalParameter]

/-- The graph chart inherits the regularity of the inverse of the real chart. -/
theorem contDiffOn_complexGraphFromRealParametricChart
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) {m : ℕ∞ω}
    (hcs : ContDiffOn ℝ m c.symm c.target) :
    ContDiffOn ℝ m (complexGraphFromRealParametricChart c)
      (complexGraphFromRealParametricChart c).source := by
  have hf := hcs.comp contDiff_realParameter.contDiffOn
    (fun q hq ↦ (mem_complexGraphFromRealParametricChart_source c q.1 q.2).1 hq)
  rw [graph_coe]
  exact contDiff_forwardCoordinates.comp_contDiffOn (contDiffOn_id.prodMk hf)

/-- The inverse graph chart inherits the regularity of the real chart. -/
theorem contDiffOn_complexGraphFromRealParametricChart_symm
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) {m : ℕ∞ω}
    (hc : ContDiffOn ℝ m c c.source) :
    ContDiffOn ℝ m (complexGraphFromRealParametricChart c).symm
      (complexGraphFromRealParametricChart c).target := by
  have hr := hc.comp contDiff_normalParameter.contDiffOn
    (fun q hq ↦ (mem_complexGraphFromRealParametricChart_target c q.1 q.2).1 hq)
  rw [graph_symm_coe]
  exact contDiff_inverseCoordinates.comp_contDiffOn (contDiffOn_id.prodMk hr)

/-- Real charts with the same source give graph charts with the same target. -/
theorem complexGraphFromRealParametricChart_target_eq
    {c c' : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)} (h : c.source = c'.source) :
    (complexGraphFromRealParametricChart c).target =
      (complexGraphFromRealParametricChart c').target := by
  ext ⟨z, w⟩
  simp only [mem_complexGraphFromRealParametricChart_target, h]

end Conversion

section ComplexGraphs

variable {A E F : Type*} {l : Filter A} {n : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let the inverses `(c i).symm` of real-parametric charts be eventually `C^n` on an open
set `T`, on which `c₀.symm` is `C^n`, and converge to `c₀.symm` in every derivative through order
`n` at the real reading `(re q.1, q.2)` of a point `q`, which lies in `T`. Then the complex graph
charts converge to the graph chart of `c₀` in the same sense at `q`. -/
theorem tendstoContDiffAt_complexGraphFromRealParametricChart
    {c : A → OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)}
    {c₀ : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)} {T : Set (ℝ × E)}
    (hT : IsOpen T) (hI₀ : ContDiffOn ℝ n c₀.symm T)
    (hC : ∀ᶠ i in l, ContDiffOn ℝ n (c i).symm T) {q : ℂ × E}
    (hI : TendstoContDiffAt ℝ n (fun i ↦ ⇑(c i).symm) c₀.symm l (q.1.re, q.2))
    (hq : (q.1.re, q.2) ∈ T) :
    TendstoContDiffAt ℝ n (fun i ↦ ⇑(complexGraphFromRealParametricChart (c i)))
      (complexGraphFromRealParametricChart c₀) l q := by
  have hQ : ContDiff ℝ n (realParameter (E := E)) := contDiff_realParameter
  simp only [graph_coe]
  exact TendstoContDiffAt.comp_prodMk_of_contDiffOn (r := realParameter) hI
    (hT.preimage hQ.continuous) hT hq hQ.contDiffOn
    contDiff_forwardCoordinates (fun _ h ↦ h) hI₀ hC

/-- Let real-parametric charts `c i` be eventually `C^n` on an open set `S`, on which `c₀` is
`C^n`, and converge to `c₀` in every derivative through order `n` at the real reading
`((re q.1, q.2.1), q.2.2)` of a point `q`, which lies in `S`. Then the inverse complex graph
charts converge to the inverse graph chart of `c₀` in the same sense at `q`. -/
theorem tendstoContDiffAt_complexGraphFromRealParametricChart_symm
    {c : A → OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)}
    {c₀ : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)} {S : Set ((ℝ × F) × F)}
    (hS : IsOpen S) (hF₀ : ContDiffOn ℝ n c₀ S)
    (hC : ∀ᶠ i in l, ContDiffOn ℝ n (c i) S) {q : ℂ × (F × F)}
    (hF : TendstoContDiffAt ℝ n (fun i ↦ ⇑(c i)) c₀ l ((q.1.re, q.2.1), q.2.2))
    (hq : ((q.1.re, q.2.1), q.2.2) ∈ S) :
    TendstoContDiffAt ℝ n (fun i ↦ ⇑(complexGraphFromRealParametricChart (c i)).symm)
      (complexGraphFromRealParametricChart c₀).symm l q := by
  have hR : ContDiff ℝ n (normalParameter (F := F)) := contDiff_normalParameter
  simp only [graph_symm_coe]
  exact TendstoContDiffAt.comp_prodMk_of_contDiffOn (r := normalParameter) hF
    (hS.preimage hR.continuous) hS hq hR.contDiffOn
    contDiff_inverseCoordinates (fun _ h ↦ h) hF₀ hC

end ComplexGraphs

end OpenPartialHomeomorph
