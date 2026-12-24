/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Analytic.Inverse

-- Mathlib defines the finite-dimensional implicit function by currying the inverse
-- chart, but does not export the equation connecting those two maps.
import all Mathlib.Analysis.Calculus.Implicit

/-!
# Analytic coordinates for regular level sets

For an analytic map with surjective derivative and finite-dimensional target, Mathlib's
implicit function is jointly analytic in the level and the kernel coordinate. Its
restriction to the central level parametrizes that level injectively near the origin,
with derivative the kernel inclusion (`HasStrictFDerivAt.to_implicitFunction`).
-/

public section

open Set Function Filter
open scoped Topology

namespace HasStrictFDerivAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {f : E → F} {D : E →L[𝕜] F} {a : E}

/-- The implicit function of an analytic submersion to a finite-dimensional space
is analytic jointly in the value of the map and the kernel coordinate. -/
theorem analyticAt_implicitFunction (hd : HasStrictFDerivAt f D a)
    (hr : D.range = ⊤) (hf : AnalyticAt 𝕜 f a) :
    AnalyticAt 𝕜 (uncurry (hd.implicitFunction f D hr)) (f a, 0) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  have hc := D.ker_closedComplemented_of_finiteDimensional_range
  let φ := hd.implicitFunctionDataOfComplemented f D hr hc
  have ha := φ.analyticAt_implicitFunction (by simpa [φ] using hf) (by
    simp only [φ, implicitFunctionDataOfComplemented]
    exact ((Classical.choose hc).analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hpt : φ.prodFun φ.pt = (f a, 0) := by
    simp [φ, ImplicitFunctionData.prodFun_apply]
  rw [hpt] at ha
  -- Both constructions curry the inverse of the same implicit function chart.
  unfold implicitFunction implicitToOpenPartialHomeomorph
    implicitToOpenPartialHomeomorphOfComplemented
  exact ha

/-- Near zero, the implicit function at the central level gives an injective
parametrization with values in the level set. -/
theorem exists_mem_nhds_injOn_implicitFunction (hd : HasStrictFDerivAt f D a)
    (hr : D.range = ⊤) :
    ∃ t ∈ 𝓝 (0 : D.ker), InjOn (hd.implicitFunction f D hr (f a)) t ∧
      ∀ y ∈ t, f (hd.implicitFunction f D hr (f a) y) = f a := by
  let e := hd.implicitToOpenPartialHomeomorph f D hr
  have ht := hd.mem_implicitToOpenPartialHomeomorph_target hr
  refine ⟨Prod.mk (f a) ⁻¹' e.target,
    (continuous_const.prodMk continuous_id).continuousAt (e.open_target.mem_nhds ht), ?_, ?_⟩
  · unfold implicitFunction
    exact e.symm.injOn.comp (fun _ _ _ _ h ↦ congrArg Prod.snd h) (mapsTo_preimage _ _)
  · intro y hy
    rw [← hd.implicitToOpenPartialHomeomorph_fst hr]
    exact congrArg Prod.fst (e.right_inv hy)

end HasStrictFDerivAt
