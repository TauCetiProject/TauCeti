/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Partial derivatives of maps with a manifold parameter

Let `Φ : E × G → F` be a `C^n` map on an open set, where `E` and `F` are normed spaces and `G` is
a manifold without boundary. For a fixed parameter `g`, the map `x ↦ Φ (x, g)` is a `C^n` map
between normed spaces, with ordinary iterated derivatives. This file proves that these partial
derivatives of every order `k ≤ n` are jointly continuous in `(x, g)`
(`ContMDiffOn.continuousOn_iteratedFDeriv_partial`). The proof reads the parameter in a chart of
`G`, where it becomes `ContDiffOn.continuousOn_iteratedFDeriv_partial` for a parameter in a normed
space.

Joint continuity of the partial derivatives is the hypothesis under which derivatives pass under
an integral over a compact parameter space
(`TauCeti.contDiffOn_integral_smul_of_continuousOn_iteratedFDeriv`), for instance an average over
a compact Lie group acting smoothly.

When `E = 𝕜` and `Φ` is smooth, the iterated partial derivatives are themselves smooth functions of
both variables (`ContMDiff.contMDiff_iteratedDeriv_prodMk`, stated with the scalar variable last).
-/

public section

open Set Function
open scoped Topology Manifold ContDiff

section PartialDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F EG HG G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup EG]
  [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
  {n : WithTop ℕ∞} [IsManifold IG n G]

/-- **Continuity of partial derivatives with a manifold parameter.** If `Φ : E × G → F` is `C^n`
on an open set `W`, where `G` is a manifold without boundary, then for every `k ≤ n` the `k`-th
derivative of `x ↦ Φ (x, p.2)` at `p.1` is continuous in `p` on `W`. -/
theorem ContMDiffOn.continuousOn_iteratedFDeriv_partial {Φ : E × G → F} {W : Set (E × G)}
    (hΦ : ContMDiffOn (𝓘(𝕜, E).prod IG) 𝓘(𝕜, F) n Φ W) (hW : IsOpen W) {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousOn (fun p : E × G ↦ iteratedFDeriv 𝕜 k (fun x ↦ Φ (x, p.2)) p.1) W := by
  intro p hp
  set ψ := extChartAt IG p.2
  -- Read the parameter in the chart `ψ` of `G` at `p.2`, where `Φ` becomes a `C^n` map on an
  -- open subset of the normed space `E × EG`.
  let j : E × EG → E × G := fun q ↦ (q.1, ψ.symm q.2)
  let O : Set (E × EG) := (univ ×ˢ ψ.target) ∩ j ⁻¹' W
  have hj : ContMDiffOn (𝓘(𝕜, E).prod 𝓘(𝕜, EG)) (𝓘(𝕜, E).prod IG) n j (univ ×ˢ ψ.target) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm p.2).comp contMDiffOn_snd
      fun q hq ↦ hq.2)
  have hO : IsOpen O :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target p.2)) hW
  have hΦj : ContDiffOn 𝕜 n (Φ ∘ j) O := by
    rw [← contMDiffOn_iff_contDiffOn, ← contMDiffOn_prod_modelWithCornersSelf_iff]
    exact hΦ.comp (hj.mono inter_subset_left) fun q hq ↦ hq.2
  have hmem : (p.1, ψ p.2) ∈ O :=
    ⟨⟨mem_univ _, mem_extChartAt_target p.2⟩, by simpa [j, ψ, extChartAt_to_inv] using hp⟩
  have hc : ContinuousAt (fun q : E × G ↦ (q.1, ψ q.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
  have h := ((hΦj.continuousOn_iteratedFDeriv_partial hO hk).continuousAt
    (hO.mem_nhds hmem)).comp (x := p) hc
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IG) p.2)]
    with q hq
  simp only [comp_apply, j, ψ, (extChartAt IG p.2).left_inv hq]

end PartialDerivatives

section Scalar

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- **The iterated derivatives along `𝕜` of a smooth function on `M × 𝕜` are smooth**, as functions
on `M × 𝕜`, for a boundaryless manifold `M`. -/
theorem ContMDiff.contMDiff_iteratedDeriv_prodMk {f : M × 𝕜 → F}
    (hf : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) ∞ f) (k : ℕ) :
    ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) ∞
      fun z : M × 𝕜 ↦ iteratedDeriv k (fun s ↦ f (z.1, s)) z.2 := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.contMDiff_deriv_prodMk (n := ∞)

end Scalar
