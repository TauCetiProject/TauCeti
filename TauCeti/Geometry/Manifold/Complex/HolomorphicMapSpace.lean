/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Compact-open topology on holomorphic maps

Holomorphic maps from a boundaryless complex manifold to a complex normed space form a
submodule of the continuous maps, with the compact-open uniformity. For a locally compact
model and a Banach target this submodule is closed and complete, by the theorem on locally
uniform limits of holomorphic maps applied in each source chart. For a sigma-compact source it
is a Fréchet space and hence a Baire space. The Baire property allows countably many dense open
conditions on a holomorphic map to be imposed simultaneously.

The closedness proof uses `TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`.
The uniformity and the countable basis from a compact exhaustion come from Mathlib's
`ContinuousMap.compactConvergenceUniformSpace`.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

section Limits

variable [I.Boundaryless] [IsManifold I 1 M]

/-- A locally uniform limit of holomorphic maps from a boundaryless complex manifold with
locally compact model to a complex Banach space is holomorphic. -/
theorem TendstoLocallyUniformly.mdifferentiable [LocallyCompactSpace E] [CompleteSpace F]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → M → F} {g : M → F}
    (h : TendstoLocallyUniformly f g l) (hf : ∀ᶠ i in l, MDifferentiable I 𝓘(ℂ, F) (f i)) :
    MDifferentiable I 𝓘(ℂ, F) g := by
  intro x
  let e := extChartAt I x
  have hchart : TendstoLocallyUniformlyOn (fun i ↦ f i ∘ e.symm) (g ∘ e.symm) l e.target :=
    h.tendstoLocallyUniformlyOn.comp e.symm (mapsTo_univ _ _) (continuousOn_extChartAt_symm x)
  have hdiff : ∀ᶠ i in l, DifferentiableOn ℂ (f i ∘ e.symm) e.target :=
    hf.mono fun _ hi ↦ mdifferentiableOn_iff_differentiableOn.mp
      (hi.comp_mdifferentiableOn mdifferentiableOn_extChartAt_symm)
  have hd := hchart.differentiableOn_of_locallyCompactSpace hdiff (isOpen_extChartAt_target x)
  exact TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
    (hd.differentiableAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))

end Limits

namespace TauCeti

/-- Holomorphic maps into a complex normed space, as a submodule of continuous maps with the
uniformity of uniform convergence on compact sets. -/
def holomorphicMapSubmodule (I : ModelWithCorners ℂ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Submodule ℂ C(M, F) where
  carrier := {f | MDifferentiable I 𝓘(ℂ, F) f}
  zero_mem' := mdifferentiable_const
  add_mem' hf hg := MDifferentiable.add hf hg
  smul_mem' c _ hf := MDifferentiable.const_smul c hf

/-- Membership in the submodule is holomorphy of the underlying continuous map. -/
@[simp]
theorem mem_holomorphicMapSubmodule_iff {f : C(M, F)} :
    f ∈ holomorphicMapSubmodule I M F ↔ MDifferentiable I 𝓘(ℂ, F) f := Iff.rfl

namespace holomorphicMapSubmodule

/-- Elements of the holomorphic submodule act by evaluation of the underlying continuous maps. -/
instance : FunLike (holomorphicMapSubmodule I M F) M F where
  coe f := f.val
  coe_injective := by
    intro f g h
    exact Subtype.ext (DFunLike.coe_injective h)

/-- Holomorphic maps in the compact-open space are determined by their values. -/
@[ext]
theorem ext {f g : holomorphicMapSubmodule I M F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation agrees with evaluation of the underlying continuous map. -/
@[simp]
theorem coe_apply (f : holomorphicMapSubmodule I M F) (x : M) :
    (f : C(M, F)) x = f x := (rfl)

/-- The zero holomorphic map is pointwise zero. -/
@[simp]
theorem zero_apply (x : M) : (0 : holomorphicMapSubmodule I M F) x = 0 := (rfl)

/-- Addition in the holomorphic mapping space is pointwise. -/
@[simp]
theorem add_apply (f g : holomorphicMapSubmodule I M F) (x : M) :
    (f + g) x = f x + g x := (rfl)

/-- Scalar multiplication in the holomorphic mapping space is pointwise. -/
@[simp]
theorem smul_apply (c : ℂ) (f : holomorphicMapSubmodule I M F) (x : M) :
    (c • f) x = c • f x := (rfl)

/-- Construct a map in the compact-open holomorphic mapping space from a holomorphic function. -/
def ofMDifferentiable (f : M → F) (hf : MDifferentiable I 𝓘(ℂ, F) f) :
    holomorphicMapSubmodule I M F :=
  ⟨⟨f, hf.continuous⟩, mem_holomorphicMapSubmodule_iff.mpr hf⟩

/-- The constructor preserves the values of the underlying function. -/
@[simp]
theorem ofMDifferentiable_apply (f : M → F) (hf : MDifferentiable I 𝓘(ℂ, F) f) (x : M) :
    ofMDifferentiable f hf x = f x := (rfl)

/-- Every element of the compact-open holomorphic mapping space is holomorphic. -/
theorem mdifferentiable (f : holomorphicMapSubmodule I M F) : MDifferentiable I 𝓘(ℂ, F) f :=
  mem_holomorphicMapSubmodule_iff.mp f.property

/-- A family of holomorphic maps converges in the compact-open topology exactly when it converges
locally uniformly. -/
theorem tendsto_iff_tendstoLocallyUniformly [WeaklyLocallyCompactSpace M]
    {ι : Type*} {l : Filter ι} {f : ι → holomorphicMapSubmodule I M F}
    {g : holomorphicMapSubmodule I M F} :
    Tendsto f l (𝓝 g) ↔ TendstoLocallyUniformly (fun i x ↦ f i x) g l :=
  tendsto_subtype_rng.trans ContinuousMap.tendsto_iff_tendstoLocallyUniformly

/-- The compact-open holomorphic mapping space is locally convex over the real scalars. -/
instance : LocallyConvexSpace ℝ (holomorphicMapSubmodule I M F) :=
  IsInducing.locallyConvexSpace
    (f := (holomorphicMapSubmodule I M F).subtype.restrictScalars ℝ) .subtypeVal

variable [I.Boundaryless] [IsManifold I 1 M] [LocallyCompactSpace E] [CompleteSpace F]

/-- Holomorphic maps into a complex Banach space are closed in the compact-open topology. -/
theorem isClosed : IsClosed (holomorphicMapSubmodule I M F : Set C(M, F)) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  refine isClosed_iff_forall_filter.mpr fun f l hl hmem hlim ↦ ?_
  let : l.NeBot := hl
  have hevent : ∀ᶠ g in l, g ∈ holomorphicMapSubmodule I M F := le_principal_iff.mp hmem
  exact mem_holomorphicMapSubmodule_iff.mpr
    ((ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim).mdifferentiable
      (hevent.mono fun _ hg ↦ mem_holomorphicMapSubmodule_iff.mp hg))

/-- The compact-open uniformity on holomorphic maps into a complex Banach space is complete. -/
instance : CompleteSpace (holomorphicMapSubmodule I M F) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact (isClosed (I := I) (M := M) (F := F)).completeSpace_coe

/-- On a sigma-compact source, the compact-open topology on holomorphic maps into a complex
Banach space is completely metrizable. -/
instance [SigmaCompactSpace M] :
    TopologicalSpace.IsCompletelyMetrizableSpace (holomorphicMapSubmodule I M F) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : (𝓤 C(M, F)).IsCountablyGenerated := inferInstance
  have : (𝓤 (holomorphicMapSubmodule I M F : Set C(M, F))).IsCountablyGenerated := inferInstance
  exact TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable

end holomorphicMapSubmodule

end TauCeti
