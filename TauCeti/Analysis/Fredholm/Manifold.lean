/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The manifold of Fredholm operators

The Fredholm operators between a Banach space `E` and a normed space `F` over a complete field form
an open subset of the space of all continuous linear operators
(`ContinuousLinearMap.isOpen_setOfPred_isFredholm`). This
file records this open set as `TauCeti.fredholmOpens 𝕜 E F` and gives the subtype
`{T : E →L[𝕜] F // T.IsFredholm}`, whose points are by definition those of this open set, the
structure of an open submanifold of `E →L[𝕜] F`. It is an analytic manifold, hence `C^n` for every
`n`. This is the base over which the determinant lines of Fredholm operators form an analytic line
bundle. The charts are those of an open subset (`TopologicalSpace.Opens.instChartedSpace`) rather
than the single chart of an open embedding used for the units of a complete normed ring
(`Topology.IsOpenEmbedding.singletonChartedSpace`), which needs a nonempty space: there may be no
Fredholm operators at all, for instance when `E` is infinite-dimensional and `F` is trivial.

A map into the Fredholm operators is `C^n` exactly when it is `C^n` as a family of operators
(`TauCeti.contMDiff_subtypeMk_isFredholm_iff`). A `C^n` family of Fredholm operators is therefore
a `C^n` map into this manifold (`TauCeti.fredholmContMDiffMap`), along which `C^n` bundles over the
Fredholm operators pull back to `C^n` bundles (`ContMDiffVectorBundle.pullback`).

## Main definitions

* `TauCeti.fredholmOpens 𝕜 E F`: the Fredholm operators, as an open subset of `E →L[𝕜] F`.
* `TauCeti.fredholmContMDiffMap`: a `C^n` family of Fredholm operators, as a `C^n` map into the
  manifold of Fredholm operators.

## Main results

* `TauCeti.contMDiff_subtypeVal_isFredholm`: the inclusion of the Fredholm operators into all
  operators is `C^n` for every `n`.
* `TauCeti.contMDiffAt_subtypeMk_isFredholm_iff`, `TauCeti.contMDiff_subtypeMk_isFredholm_iff`: a
  map into the Fredholm operators is `C^n` (at a point, or globally) exactly when it is as a family
  of operators.
-/

public section

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

variable (𝕜 E F) in
/-- The Fredholm operators from `E` to `F`, as an open subset of the space of all continuous linear
operators. Its points are, by definition, the elements of `{T : E →L[𝕜] F // T.IsFredholm}`, the
base of the determinant line bundle, which inherits the charts of this open subset. -/
@[expose] def fredholmOpens : Opens (E →L[𝕜] F) :=
  ⟨{T | T.IsFredholm}, ContinuousLinearMap.isOpen_setOfPred_isFredholm⟩

@[simp]
theorem mem_fredholmOpens {T : E →L[𝕜] F} : T ∈ fredholmOpens 𝕜 E F ↔ T.IsFredholm :=
  (Iff.rfl)

/-- The Fredholm operators are modelled on the space of all continuous linear operators, with the
charts of the open subset `TauCeti.fredholmOpens 𝕜 E F`. -/
instance chartedSpaceIsFredholm : ChartedSpace (E →L[𝕜] F) {T : E →L[𝕜] F // T.IsFredholm} :=
  (fredholmOpens 𝕜 E F).instChartedSpace

/-- **The manifold of Fredholm operators.** As an open subset of the space of all continuous linear
operators, the Fredholm operators form a `C^n` manifold for every `n`, including `n = ω`. -/
instance isManifoldIsFredholm {n : ℕ∞ω} :
    IsManifold 𝓘(𝕜, E →L[𝕜] F) n {T : E →L[𝕜] F // T.IsFredholm} :=
  inferInstanceAs (IsManifold 𝓘(𝕜, E →L[𝕜] F) n (fredholmOpens 𝕜 E F))

variable {n : ℕ∞ω}

/-- The inclusion of the Fredholm operators into all operators is `C^n`, for every `n`. -/
theorem contMDiff_subtypeVal_isFredholm :
    ContMDiff 𝓘(𝕜, E →L[𝕜] F) 𝓘(𝕜, E →L[𝕜] F) n
      (Subtype.val : {T : E →L[𝕜] F // T.IsFredholm} → E →L[𝕜] F) :=
  contMDiff_subtypeVal (U := fredholmOpens 𝕜 E F)

variable {H M : Type*} [TopologicalSpace H] {EM : Type*} [NormedAddCommGroup EM]
  [NormedSpace 𝕜 EM] {I : ModelWithCorners 𝕜 EM H} [TopologicalSpace M] [ChartedSpace H M]
  {T : M → E →L[𝕜] F}

/-- A map into the Fredholm operators is `C^n` at a point exactly when it is `C^n` there as a family
of operators. -/
theorem contMDiffAt_subtypeMk_isFredholm_iff (hT : ∀ x, (T x).IsFredholm) {x : M} :
    ContMDiffAt I 𝓘(𝕜, E →L[𝕜] F) n
        (fun x ↦ (⟨T x, hT x⟩ : {T : E →L[𝕜] F // T.IsFredholm})) x ↔
      ContMDiffAt I 𝓘(𝕜, E →L[𝕜] F) n T x :=
  (TauCeti.ContMDiffAt.subtypeVal_comp_iff (fredholmOpens 𝕜 E F) (fun x ↦ ⟨T x, hT x⟩) x).symm

/-- A map into the Fredholm operators is `C^n` exactly when it is `C^n` as a family of
operators. -/
theorem contMDiff_subtypeMk_isFredholm_iff (hT : ∀ x, (T x).IsFredholm) :
    ContMDiff I 𝓘(𝕜, E →L[𝕜] F) n
        (fun x ↦ (⟨T x, hT x⟩ : {T : E →L[𝕜] F // T.IsFredholm})) ↔
      ContMDiff I 𝓘(𝕜, E →L[𝕜] F) n T :=
  forall_congr' fun _ ↦ contMDiffAt_subtypeMk_isFredholm_iff hT

/-- A `C^n` family of Fredholm operators, as a `C^n` map into the manifold of Fredholm operators.
`C^n` bundles over the Fredholm operators, such as their determinant line bundle, pull back along
it to `C^n` bundles over `M` (`ContMDiffVectorBundle.pullback`). -/
def fredholmContMDiffMap (hT : ∀ x, (T x).IsFredholm) (hTn : ContMDiff I 𝓘(𝕜, E →L[𝕜] F) n T) :
    C^n⟮I, M; 𝓘(𝕜, E →L[𝕜] F), {T : E →L[𝕜] F // T.IsFredholm}⟯ :=
  ⟨fun x ↦ ⟨T x, hT x⟩, (contMDiff_subtypeMk_isFredholm_iff hT).2 hTn⟩

@[simp]
theorem coe_fredholmContMDiffMap_apply (hT : ∀ x, (T x).IsFredholm)
    (hTn : ContMDiff I 𝓘(𝕜, E →L[𝕜] F) n T) (x : M) :
    (fredholmContMDiffMap hT hTn x : E →L[𝕜] F) = T x :=
  (rfl)

end TauCeti
