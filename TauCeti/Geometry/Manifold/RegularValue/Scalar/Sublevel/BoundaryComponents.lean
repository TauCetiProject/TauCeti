/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Geometry.Manifold.ContMDiffMap
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Boundary components of compact regular sublevels

Let `M` be a smooth manifold without boundary of dimension `n + 1` and let `f : M → ℝ` be smooth.
If `a` is a regular value of `f` and the sublevel `D = {f ≤ a}` is compact, then the manifold
boundary of `D`, for the sublevel atlas `TauCeti.scalarRegularSublevelChartedSpace`, is a compact
smooth `n`-manifold without boundary, and it has finitely many connected components. The boundary
is homeomorphic to the regular level `f⁻¹(a)`.

In dimension two (`n = 1`) this says that the boundary of a compact regular domain in a smooth
surface is a compact smooth one-manifold with finitely many components. The result applies to the
stages of a compact exhaustion by zero sublevels at regular values; see
`TauCeti.finite_connectedComponents_boundary_scalarRegularSublevel_of_compactExhaustion`.
The existence of such an exhaustion is not constructed here.

Classifying each boundary component as a circle is outside this file: TauCeti currently has no
classification of compact connected one-manifolds without boundary. (The file
`TauCeti.Geometry.Manifold.Boundary.OneDimensional` deliberately counts ends instead of proving
that classification.)

## Main results

* `TauCeti.scalarRegularSublevelBoundaryHomeomorph`: the boundary of a regular sublevel is
  homeomorphic to the regular level.
* `TauCeti.isManifold_boundary_scalarRegularSublevel`: the boundary is a smooth manifold of one
  lower dimension, without boundary.
* `TauCeti.finite_connectedComponents_boundary_scalarRegularSublevel`: the boundary of a compact
  regular sublevel has finitely many connected components.
* `TauCeti.finite_connectedComponents_level_scalarRegularSublevel`: the regular level itself has
  finitely many connected components.
* `TauCeti.boundary_scalarRegularSublevel_surface`: in a smooth surface, the boundary of a compact
  regular sublevel is a compact smooth one-manifold with finitely many components.
* `TauCeti.nonempty_boundary_scalarRegularSublevel`: a nonempty proper regular sublevel of a
  connected manifold has nonempty boundary.
* `TauCeti.finite_connectedComponents_boundary_scalarRegularSublevel_of_compactExhaustion`:
  every stage of a compact exhaustion by regular zero sublevels in a smooth surface has boundary
  with finitely many connected components.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Proposition 5.47
  and Theorem 9.25 (regular domains and collars).
-/

public section

open Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {a : ℝ}

/-- The manifold boundary of a regular sublevel of a `C^m` function, `m ≥ 1`, with its sublevel
atlas, is homeomorphic to the regular level `f⁻¹(a)`. The homeomorphism is the identity on
underlying points. -/
noncomputable def scalarRegularSublevelBoundaryHomeomorph {n : ℕ} {m : ℕ∞ω}
    [IsManifold I m M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) ≃ₜ {x : M // f x = a} := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  refine
    { toFun := fun p => ⟨p.val.val, by
        have hb := boundary_scalarRegularSublevel (m := m) hreg hn hm hf
        have hp : (p.val : {x | f x ≤ a}) ∈
            (𝓡∂ (n + 1)).boundary {x | f x ≤ a} := p.property
        have hp' : (p.val : {x | f x ≤ a}) ∈ {x : {x | f x ≤ a} | f x = a} := by
          rw [← hb]
          exact hp
        exact hp'⟩
      invFun := fun q => ⟨⟨q.val, le_of_eq q.property⟩, by
        have hb := boundary_scalarRegularSublevel (m := m) hreg hn hm hf
        rw [hb]
        exact q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- **The boundary of a regular sublevel is a smooth manifold.** If `f` is `C^m`, `m ≥ 1`, `a` is
a regular value and `n + 1 = dim E`, then the manifold boundary of `{f ≤ a}` with the sublevel
atlas is a `C^m` `n`-manifold modelled on `EuclideanSpace ℝ (Fin n)`. -/
theorem isManifold_boundary_scalarRegularSublevel {n : ℕ} {m : ℕ∞ω}
    [IsManifold I m M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  have : IsManifold (𝓡∂ (n + 1)) m {x | f x ≤ a} :=
    isManifold_scalarRegularSublevel (m := m) hreg hn hm hf
  exact isManifold_boundary (n := n) (k := m) (M := {x | f x ≤ a})

/-- **Finite boundary components.** The boundary of a compact regular sublevel of a `C¹` function
has finitely many connected components. This is a consequence of compactness of the boundary and
the fact that the boundary atlas makes it locally connected. -/
theorem finite_connectedComponents_boundary_scalarRegularSublevel {n : ℕ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hcompact : IsCompact {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace hf hreg hn
    Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary {x | f x ≤ a})) := by
  let := scalarRegularSublevelChartedSpace hf hreg hn
  have : CompactSpace {x | f x ≤ a} := isCompact_iff_compactSpace.mp hcompact
  have : CompactSpace ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) := inferInstance
  have : LocallyConnectedSpace ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  infer_instance

/-- **Finite components of the regular level.** If `a` is a regular value of a `C^m` function,
`m ≥ 1`, with compact sublevel `{f ≤ a}`, then the level `f⁻¹(a)` has finitely many connected
components. This is the same statement as
`finite_connectedComponents_boundary_scalarRegularSublevel`, transported through
`scalarRegularSublevelBoundaryHomeomorph`. -/
theorem finite_connectedComponents_level_scalarRegularSublevel {n : ℕ} {m : ℕ∞ω}
    [IsManifold I m M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) m f) (hcompact : IsCompact {x | f x ≤ a}) :
    Finite (ConnectedComponents {x : M // f x = a}) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  have hcompact_level : IsCompact {x | f x = a} :=
    hcompact.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
      (fun x hx => le_of_eq hx)
  have : CompactSpace {x : M // f x = a} := isCompact_iff_compactSpace.mp hcompact_level
  have : LocallyConnectedSpace ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  let e := scalarRegularSublevelBoundaryHomeomorph (m := m) hm hreg hn hf
  have : LocallyConnectedSpace {x : M // f x = a} :=
    e.symm.isOpenEmbedding.locallyConnectedSpace
  infer_instance

/-- **The boundary of a compact regular sublevel in a smooth surface.** Let `M` be a smooth
manifold without boundary of dimension two, `f : M → ℝ` smooth, `a` a regular value with compact
sublevel `{f ≤ a}`. Then the boundary of the sublevel, for the sublevel atlas, is a compact smooth
one-manifold with finitely many connected components. Its model is `ℝ` (in the form
`EuclideanSpace ℝ (Fin 1)`), which is boundaryless. -/
theorem boundary_scalarRegularSublevel_surface
    [IsManifold I ∞ M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = 2)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hcompact : IsCompact {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg
      (show finrank ℝ E = 1 + 1 by omega)
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ ((𝓡∂ 2).boundary {x | f x ≤ a}) ∧
      CompactSpace ((𝓡∂ 2).boundary {x | f x ≤ a}) ∧
      Finite (ConnectedComponents ((𝓡∂ 2).boundary {x | f x ≤ a})) := by
  have hn' : finrank ℝ E = 1 + 1 := by omega
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn'
  have : CompactSpace {x | f x ≤ a} := isCompact_iff_compactSpace.mp hcompact
  refine ⟨isManifold_boundary_scalarRegularSublevel (n := 1) (m := ∞) (by simp) hreg hn' hf,
    ?_, ?_⟩
  · infer_instance
  · exact finite_connectedComponents_boundary_scalarRegularSublevel (n := 1) hreg hn'
      (hf.of_le (by simp)) hcompact

/-- **A nonempty proper regular sublevel has nonempty boundary.** On a preconnected manifold, if
`{f ≤ a}` is nonempty and not everything, then its manifold boundary is nonempty. Regularity of
`a` makes the strict sublevel the ambient interior of `{f ≤ a}`, so an empty boundary would make
the sublevel open as well as closed. -/
theorem nonempty_boundary_scalarRegularSublevel {n : ℕ} {m : ℕ∞ω}
    [IsManifold I m M] [PreconnectedSpace M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) m f)
    (hne : ({x | f x ≤ a} : Set M).Nonempty) (hproper : {x | f x ≤ a} ≠ univ) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}).Nonempty := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  by_contra hempty
  have hbempty : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} = ∅ :=
    not_nonempty_iff_eq_empty.mp hempty
  have heq : {x | f x ≤ a} = {x | f x < a} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (mem_ofPred.1 hx).le⟩
    have hxa : f x ≠ a := by
      intro hxa
      have hxbd : (⟨x, hx⟩ : {x | f x ≤ a}) ∈ (𝓡∂ (n + 1)).boundary {x | f x ≤ a} := by
        rw [boundary_scalarRegularSublevel (m := m) hreg hn hm hf]
        exact hxa
      rw [hbempty] at hxbd
      exact hxbd
    exact lt_of_le_of_ne hx hxa
  have hopen : IsOpen {x | f x ≤ a} := by
    rw [heq]
    exact isOpen_lt hf.continuous continuous_const
  have hclosed : IsClosed {x | f x ≤ a} := isClosed_le hf.continuous continuous_const
  have hclopen : IsClopen {x | f x ≤ a} := ⟨hclosed, hopen⟩
  exact hproper (hclopen.eq_univ hne)

/-- **Boundaries of the stages of a regular compact exhaustion.** Let `K` be a compact exhaustion
of a smooth surface and suppose each `K n` is the zero sublevel of a smooth function `g n` at a
regular value. Then the boundary of every stage has finitely many connected components. Compact
exhaustions by such regular zero sublevels are supplied by the connected regular exhaustion
construction; this theorem only analyzes their boundaries. -/
theorem finite_connectedComponents_boundary_scalarRegularSublevel_of_compactExhaustion
    (K : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (hn : finrank ℝ E = 2)
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0)
    (hK : ∀ n, K n = {x | g n x ≤ 0}) (n : ℕ) :
    letI := scalarRegularSublevelChartedSpace ((g n).contMDiff.of_le (by simp)) (hreg n)
      (show finrank ℝ E = 1 + 1 by omega)
    Finite (ConnectedComponents ((𝓡∂ 2).boundary {x | g n x ≤ 0})) := by
  have hn' : finrank ℝ E = 1 + 1 := by omega
  have hcompact : IsCompact {x | g n x ≤ 0} := by
    rw [← hK n]
    exact K.isCompact n
  exact finite_connectedComponents_boundary_scalarRegularSublevel (n := 1) (hreg n) hn'
    ((g n).contMDiff.of_le (by simp)) hcompact

end TauCeti
