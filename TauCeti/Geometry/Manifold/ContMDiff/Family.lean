/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
-- Private: used only inside proofs.
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.ContMDiff.Atlas

/-!
# Families of maps read in a chart

A family of maps on a manifold `M`, depending on a parameter in a normed space `P`, is a map
`f : P × M → F`. When it is `C^n` for the product model, reading the manifold variable in a chart
`e` of the `C^n` maximal atlas gives a map `(q, y) ↦ f (q, e⁻¹ y)` on `P × E`, which is then `C^n`
in the ordinary sense near the image of the base point. This is how statements about families of
functions on normed spaces, such as genericity statements proved in coordinates, are applied to
families on a manifold one chart at a time, with the parameter left untouched.

## Main results

* `ContMDiffAt.contDiffAt_comp_prodMap_extend_symm`: a `C^n` family of maps on `P × M`, read in a
  chart of the maximal atlas, is `C^n`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {P F : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {n : ℕ∞ω} {e : OpenPartialHomeomorph M H} {f : P × M → F} {p : P} {x : M}

/-- **A family of maps read in a chart.** On a manifold with a boundaryless model, let
`f : P × M → F` be `C^n` at `(p, x)` and `e` a chart of the `C^n` maximal atlas whose source
contains `x`. Then the family `(q, y) ↦ f (q, e⁻¹ y)`, read in the extended chart `e`, is `C^n` at
`(p, e x)`. -/
theorem ContMDiffAt.contDiffAt_comp_prodMap_extend_symm
    (hf : ContMDiffAt (𝓘(𝕜, P).prod I) 𝓘(𝕜, F) n f (p, x))
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) :
    ContDiffAt 𝕜 n (fun q : P × E ↦ f (q.1, (e.extend I).symm q.2)) (p, e.extend I x) := by
  have hmem : e.extend I x ∈ (e.extend I).target :=
    (e.extend I).map_source (by rwa [e.extend_source])
  have hinv : ContMDiffAt 𝓘(𝕜, E) I n (e.extend I).symm (e.extend I x) :=
    e.contMDiffAt_extend_symm he (e.isOpen_extend_target.mem_nhds hmem)
  have hcomp := hf.comp_of_eq (contDiffAt_fst.contMDiffAt.prodMk
    (hinv.comp (p, e.extend I x) contDiffAt_snd.contMDiffAt)) (by simp [e.left_inv hx])
  exact contMDiffAt_iff_contDiffAt.mp hcomp
