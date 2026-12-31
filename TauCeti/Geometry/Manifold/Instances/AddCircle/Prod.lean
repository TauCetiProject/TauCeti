/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# Maps on `AddCircle p × M` read on `ℝ × M`

A family over the circle `AddCircle p` and a manifold `M`, such as a family of frames depending on
a periodic time and a point, is read on `ℝ × M` through the quotient map `ℝ → AddCircle p`. As this
map is smooth, a map `f` which is `Cⁿ` on `W × F` for an open set `W` of `AddCircle p × M` gives the
map `(t, y) ↦ f((t mod p, y), g t)`, for a `Cⁿ` map `g : ℝ → F`, which is `Cⁿ` at every point
`(t, y)` over `W` (`ContMDiffOn.contMDiffAt_comp_addCircle_coe_prod`).
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {p : ℝ} [Fact (0 < p)] {n : WithTop ℕ∞}

/-- **A map on the circle times `M`, read on `ℝ × M`.** If `f` is `Cⁿ` on `W × F` for an open set
`W` of `AddCircle p × M`, and `g : ℝ → F` is `Cⁿ`, then `(t, y) ↦ f((t mod p, y), g t)` is `Cⁿ` at
every point `(t, y)` with `(t mod p, y) ∈ W`. -/
theorem ContMDiffOn.contMDiffAt_comp_addCircle_coe_prod {W : Set (AddCircle p × M)}
    (hW : IsOpen W) {f : (AddCircle p × M) × F → N}
    (hf : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I' n f (W ×ˢ univ)) {g : ℝ → F}
    (hg : ContDiff ℝ n g) {t : ℝ} {y : M} (h : ((t : AddCircle p), y) ∈ W) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' n (fun q : ℝ × M ↦ f (((q.1 : AddCircle p), q.2), g q.1))
      (t, y) :=
  (hf.contMDiffAt (prod_mem_nhds (hW.mem_nhds h) univ_mem)).comp (t, y)
    ((((AddCircle.contMDiff_coe p n).comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (hg.contMDiff.comp contMDiff_fst)).contMDiffAt
