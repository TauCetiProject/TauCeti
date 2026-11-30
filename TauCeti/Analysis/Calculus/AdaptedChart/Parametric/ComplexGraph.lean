/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Complex-source graph charts from real-parametric charts

A real-parametric adapted chart can be used over a complex source by taking `Re z` as the
parameter and retaining `Im z`. The resulting graph chart and inverse have continuous
derivatives in both source variables and in the target coordinate. A common target window
for a converging real family gives a common complex graph source window, with convergence
of the forward and inverse derivatives throughout their common domains.
-/

public noncomputable section

open Complex Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

private def complexProduct : ℂ ≃L[ℝ] ℝ × ℝ :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

private def splitComplexParameter (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (ℂ × V) ≃L[ℝ] (ℝ × (ℝ × V)) :=
  (complexProduct.prodCongr (ContinuousLinearEquiv.refl ℝ V)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ V)

section Conversion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend a real-parametric chart to a graph chart over the complex plane. The chart acts on
the real part of the parameter and the target reading, and carries the imaginary part along
unchanged. Its direction is from the original target to the flattened coordinates. -/
def complexGraphFromRealParametricChart
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) :
    OpenPartialHomeomorph (ℂ × E) (ℂ × (F × F)) :=
  (splitComplexParameter E).toHomeomorph.toOpenPartialHomeomorph.trans <|
    ((OpenPartialHomeomorph.refl ℝ).prod (c.symm.trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ F F).toHomeomorph.toOpenPartialHomeomorph)).trans
      (splitComplexParameter (F × F)).symm.toHomeomorph.toOpenPartialHomeomorph

/-- The source is the preimage of the real chart target under the real-parameter reading. -/
theorem mem_complexGraphFromRealParametricChart_source
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) (z : ℂ) (v : E) :
    (z, v) ∈ (complexGraphFromRealParametricChart c).source ↔ (z.re, v) ∈ c.target := by
  simp [complexGraphFromRealParametricChart, splitComplexParameter, complexProduct]

/-- The target is the preimage of the real chart source under the real-parameter reading. -/
theorem mem_complexGraphFromRealParametricChart_target
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) (z : ℂ) (v : F × F) :
    (z, v) ∈ (complexGraphFromRealParametricChart c).target ↔ ((z.re, v.1), v.2) ∈ c.source := by
  simp [complexGraphFromRealParametricChart, splitComplexParameter, complexProduct]
  rfl

/-- A real chart that preserves its parameter gives a graph chart preserving the
complex parameter. -/
theorem complexGraphFromRealParametricChart_preserves_fst
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E))
    (h : ∀ q ∈ c.source, (c q).1 = q.1.1)
    (q : ℂ × E) (hq : q ∈ (complexGraphFromRealParametricChart c).source) :
    (complexGraphFromRealParametricChart c q).1 = q.1 := by
  let y := c.symm (q.1.re, q.2)
  have hq' := (mem_complexGraphFromRealParametricChart_source c q.1 q.2).1 hq
  have hy : y.1.1 = q.1.re := by
    have h' := h y (c.map_target hq')
    rwa [show c y = (q.1.re, q.2) from c.right_inv hq', eq_comm] at h'
  change complexProduct.symm (q.1.im, y.1.1) = q.1
  rw [hy]
  exact complexProduct.symm_apply_apply _

/-- At a fixed complex parameter the graph chart reads the real chart inverse at its real part. -/
theorem complexGraphFromRealParametricChart_slice_apply
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E))
    (h : ∀ q ∈ c.source, (c q).1 = q.1.1) (z : ℂ) (v : E) :
    ((complexGraphFromRealParametricChart c).slice
      (complexGraphFromRealParametricChart_preserves_fst c h) z) v =
      ((c.symm (z.re, v)).1.2, (c.symm (z.re, v)).2) := by
  rw [OpenPartialHomeomorph.slice_apply]
  rfl

/-- The inverse slice reads the real chart forward at the real part of the parameter. -/
theorem complexGraphFromRealParametricChart_slice_symm_apply
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E))
    (h : ∀ q ∈ c.source, (c q).1 = q.1.1) (z : ℂ) (v : F × F) :
    ((complexGraphFromRealParametricChart c).slice
      (complexGraphFromRealParametricChart_preserves_fst c h) z).symm v =
      (c ((z.re, v.1), v.2)).2 := by
  rw [OpenPartialHomeomorph.slice_symm_apply]
  rfl

private def realParameter (q : ℂ × E) : ℝ × E := (q.1.re, q.2)

private def normalParameter (q : ℂ × (F × F)) : (ℝ × F) × F := ((q.1.re, q.2.1), q.2.2)

private def forwardCoordinates (q : (ℂ × E) × ((ℝ × F) × F)) : ℂ × (F × F) :=
  (complexProduct.symm (q.1.1.im, q.2.1.1), (q.2.1.2, q.2.2))

private def inverseCoordinates (q : (ℂ × (F × F)) × (ℝ × E)) : ℂ × E :=
  (complexProduct.symm (q.1.1.im, q.2.1), q.2.2)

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
  exact (complexProduct.symm.contDiff.comp (him.prodMk hre)).prodMk
    ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))

private theorem contDiff_inverseCoordinates {n : ℕ∞ω} :
    ContDiff ℝ n (inverseCoordinates (E := E) (F := F)) := by
  have him : ContDiff ℝ n (fun q : (ℂ × (F × F)) × (ℝ × E) ↦ q.1.1.im) :=
    imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hre : ContDiff ℝ n (fun q : (ℂ × (F × F)) × (ℝ × E) ↦ q.2.1) :=
    contDiff_fst.comp contDiff_snd
  exact (complexProduct.symm.contDiff.comp (him.prodMk hre)).prodMk
    (contDiff_snd.comp contDiff_snd)

private theorem graph_coe (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) :
    ⇑(complexGraphFromRealParametricChart c) =
      fun q ↦ forwardCoordinates (q, c.symm (realParameter q)) := rfl

private theorem graph_symm_coe (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) :
    ⇑(complexGraphFromRealParametricChart c).symm =
      fun q ↦ inverseCoordinates (q, c (normalParameter q)) := rfl

/-- The graph chart and its inverse inherit the regularity of the two real chart directions. -/
theorem complexGraphFromRealParametricChart_contDiffOn
    (c : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)) {m : ℕ∞ω}
    (hc : ContDiffOn ℝ m c c.source) (hcs : ContDiffOn ℝ m c.symm c.target) :
    let e := complexGraphFromRealParametricChart c
    ContDiffOn ℝ m e e.source ∧ ContDiffOn ℝ m e.symm e.target := by
  dsimp only
  have hf := hcs.comp contDiff_realParameter.contDiffOn
    (fun q hq ↦ (mem_complexGraphFromRealParametricChart_source c q.1 q.2).1 hq)
  have hr := hc.comp contDiff_normalParameter.contDiffOn
    (fun q hq ↦ (mem_complexGraphFromRealParametricChart_target c q.1 q.2).1 hq)
  refine ⟨?_, ?_⟩
  · rw [graph_coe]
    exact contDiff_forwardCoordinates.comp_contDiffOn (contDiffOn_id.prodMk hf)
  · rw [graph_symm_coe]
    exact contDiff_inverseCoordinates.comp_contDiffOn (contDiffOn_id.prodMk hr)

end Conversion

private theorem tendsto_repack
    {A X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter A} {n : ℕ∞}
    {f : A → Y → Z} {f₀ : Y → Z} {S : Set X} {T : Set Y} {x : X}
    (hS : IsOpen S) (hT : IsOpen T) (hx : x ∈ S)
    {r : X → Y} {g : X × Z → W}
    (hr : ContDiff ℝ n r) (hg : ContDiff ℝ n g) (hrT : MapsTo r S T)
    (h₀ : ContDiffOn ℝ n f₀ T) (hf : ∀ᶠ i in l, ContDiffOn ℝ n (f i) T)
    (h : TendstoContDiffAt ℝ n f f₀ l (r x)) :
    TendstoContDiffAt ℝ n (fun i y ↦ g (y, f i (r y))) (fun y ↦ g (y, f₀ (r y))) l x := by
  have hSx : ∀ᶠ q : A × X in l ×ˢ 𝓝 x, q.2 ∈ S := tendsto_snd.eventually (hS.mem_nhds hx)
  have hfd : ∀ᶠ q : A × X in l ×ˢ 𝓝 x, ContDiffAt ℝ n (f q.1) (r q.2) := by
    filter_upwards [tendsto_fst.eventually hf, hSx] with q hq hy
    exact hq.contDiffAt (hT.mem_nhds (hrT hy))
  have h₀x := h₀.contDiffAt (hT.mem_nhds (hrT hx))
  have hfx : TendstoContDiffAt ℝ n (fun i ↦ f i ∘ r) (f₀ ∘ r) l x :=
    TendstoContDiffAt.comp (f := fun _ ↦ r) (f₀ := r) (x₀ := x) h
      hr.contDiffAt.tendstoContDiffAt_const hfd (Eventually.of_forall fun _ ↦ hr.contDiffAt)
      h₀x hr.contDiffAt
  have hcomp : ∀ᶠ q : A × X in l ×ˢ 𝓝 x, ContDiffAt ℝ n (f q.1 ∘ r) q.2 :=
    hfd.mono fun q hq ↦ hq.comp q.2 hr.contDiffAt
  have hPair := (contDiffAt_id (𝕜 := ℝ) (n := n) (x := x)).tendstoContDiffAt_const.prodMk
    hfx
    (Eventually.of_forall fun _ ↦ contDiffAt_id) hcomp contDiffAt_id (h₀x.comp x hr.contDiffAt)
  exact hg.contDiffAt.tendstoContDiffAt_const.comp hPair
    (Eventually.of_forall fun _ ↦ hg.contDiffAt)
    (hcomp.mono fun _ hq ↦ contDiffAt_id.prodMk hq) hg.contDiffAt
    (contDiffAt_id.prodMk (h₀x.comp x hr.contDiffAt))

section ComplexGraphs

variable {A E F : Type*} {l : Filter A} {n : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real-parametric charts with a common source and a common open subset of their targets
give complex graph charts with a common open source window and a common target. The two
directions converge jointly to the corresponding limit chart in every derivative through
order `n`. -/
theorem complexGraphFromRealParametricChart_jet_convergence
    {c : A → OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)}
    {c₀ : OpenPartialHomeomorph ((ℝ × F) × F) (ℝ × E)} {T : Set (ℝ × E)}
    (hT : IsOpen T) (hT₀ : T ⊆ c₀.target)
    (hF₀ : ContDiffOn ℝ n c₀ c₀.source) (hI₀ : ContDiffOn ℝ n c₀.symm c₀.target)
    (hC : ∀ᶠ i in l, (c i).source = c₀.source ∧ T ⊆ (c i).target ∧
      ContDiffOn ℝ n (c i) (c i).source ∧ ContDiffOn ℝ n (c i).symm (c i).target)
    (hF : ∀ q ∈ c₀.source, TendstoContDiffAt ℝ n (fun i ↦ ⇑(c i)) c₀ l q)
    (hI : ∀ q ∈ T, TendstoContDiffAt ℝ n (fun i ↦ ⇑(c i).symm) c₀.symm l q) :
    let e₀ := complexGraphFromRealParametricChart c₀
    let e := fun i ↦ complexGraphFromRealParametricChart (c i)
    let U := {q : ℂ × E | (q.1.re, q.2) ∈ T}
    IsOpen U ∧ U ⊆ e₀.source ∧
    (∀ᶠ i in l, U ⊆ (e i).source ∧ (e i).target = e₀.target ∧
      ContDiffOn ℝ n (e i) (e i).source ∧ ContDiffOn ℝ n (e i).symm (e i).target) ∧
    (∀ q ∈ U, TendstoContDiffAt ℝ n (fun i ↦ ⇑(e i)) e₀ l q) ∧
    ∀ q ∈ e₀.target, TendstoContDiffAt ℝ n (fun i ↦ ⇑(e i).symm) e₀.symm l q := by
  intro e₀ e U
  have hQ : ContDiff ℝ n (realParameter (E := E)) := contDiff_realParameter
  have hR : ContDiff ℝ n (normalParameter (F := F)) := contDiff_normalParameter
  have hU : IsOpen U := hT.preimage hQ.continuous
  refine ⟨hU, fun q hq ↦ (mem_complexGraphFromRealParametricChart_source c₀ q.1 q.2).2
    (hT₀ hq), ?_, ?_, ?_⟩
  · filter_upwards [hC] with i hi
    refine ⟨fun q hq ↦ (mem_complexGraphFromRealParametricChart_source (c i) q.1 q.2).2
      (hi.2.1 hq), ?_, complexGraphFromRealParametricChart_contDiffOn (c i) hi.2.2.1 hi.2.2.2⟩
    ext ⟨z, w⟩
    simp only [e, e₀, mem_complexGraphFromRealParametricChart_target, hi.1]
  · intro q hq
    simp only [e, e₀, graph_coe]
    exact tendsto_repack hU hT hq hQ contDiff_forwardCoordinates (fun _ h ↦ h) (hI₀.mono hT₀)
      (hC.mono fun _ hi ↦ hi.2.2.2.mono hi.2.1) (hI (realParameter q) hq)
  · intro q hq
    have hRT : MapsTo (normalParameter (F := F)) e₀.target c₀.source :=
      fun x hx ↦ (mem_complexGraphFromRealParametricChart_target c₀ x.1 x.2).1 hx
    simp only [e, e₀, graph_symm_coe]
    exact tendsto_repack e₀.open_target c₀.open_source hq hR contDiff_inverseCoordinates hRT hF₀
      (hC.mono fun _ hi ↦ hi.1 ▸ hi.2.2.1) (hF _ (hRT hq))

end ComplexGraphs

end TauCeti
