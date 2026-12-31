/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.MeasureTheory.Integral.Pettis.Basic

/-!
# Inner products and the Pettis integral
-/

public section

open InnerProductSpace MeasureTheory

namespace TauCeti

/-- Pairing a Pettis integral with a fixed vector integrates the corresponding inner product. -/
theorem PettisIntegrable.inner_pettisIntegral {𝕜 S V : Type*} [RCLike 𝕜]
    [MeasurableSpace S] {μ : Measure S} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {f : S → V} (hf : PettisIntegrable 𝕜 f μ) (u : V) :
    ⟪u, pettisIntegral 𝕜 μ f⟫_𝕜 = ∫ s, ⟪u, f s⟫_𝕜 ∂μ :=
  hf.strongDual_apply_pettisIntegral (innerSL 𝕜 u)

end TauCeti
