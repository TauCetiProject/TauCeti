/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Topology.VectorBundle.CompactlySupportedSection

/-!
# Compactly supported `C^n` sections as compactly supported continuous sections

Let `E` be a real vector bundle with normed fibres over a manifold. A `C^n` section of compact
support, an element of `ContMDiffSection.compactlySupported I F n E`, is a compactly supported
continuous section (`ContMDiffSection.coe_mem_compactlySupportedSections`): its closed support is
that of its fibre norm (`ContMDiffSection.tsupport_eq_tsupport_norm`). The inclusion in
`TauCeti.compactlySupportedSections F E` is the linear map
`ContMDiffSection.toCompactlySupportedSectionsₗ`.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : WithTop ℕ∞}

/-- A compactly supported `C^n` section is a compactly supported continuous section. -/
theorem coe_mem_compactlySupportedSections {s : Cₛ^n⟮I; F, E⟯}
    (hs : s ∈ compactlySupported I F n E) : ⇑s ∈ compactlySupportedSections F E :=
  mem_compactlySupportedSections_iff.2 ⟨s.contMDiff.continuous, by
    rw [HasCompactSupport, ← s.tsupport_eq_tsupport_norm]
    exact mem_compactlySupported.1 hs⟩

/-- The inclusion of the compactly supported `C^n` sections in the compactly supported continuous
sections, as a linear map. -/
def toCompactlySupportedSectionsₗ :
    compactlySupported I F n E →ₗ[ℝ] compactlySupportedSections F E where
  toFun X := ⟨X, coe_mem_compactlySupportedSections X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_toCompactlySupportedSectionsₗ (X : compactlySupported I F n E) :
    (toCompactlySupportedSectionsₗ X : ∀ x, E x) = X :=
  (rfl)

end ContMDiffSection
