/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Germ.InductiveLimit
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded.CauchyKernel
import TauCeti.Analysis.Analytic.Constructions

/-!
# The germ of the Cauchy kernel along a set

For a set `K ⊆ ℂ` and a point `w` outside `K`, the Cauchy kernel `z ↦ (w - z)⁻¹` is holomorphic
near `K`, so it has a germ `TauCeti.HolomorphicGermSpace.cauchyKernel K w` in the space `A[K]` of
holomorphic germs along `K`. On every open neighbourhood `U` of `K` whose closure misses `w`, it is
the germ of the bounded Cauchy kernel `TauCeti.BoundedHolomorphicFunctions.cauchyKernel U w`
(`TauCeti.HolomorphicGermSpace.ofBounded_cauchyKernel`).

The value `T((w - ·)⁻¹)` of an analytic functional `T` on these germs, as a function of `w`, is
`2πi` times the Fantappiè transform of `T`; see `TauCeti/Analysis/Hyperfunction/GermDuality.lean`.
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace

namespace TauCeti.HolomorphicGermSpace

open holomorphicGerms (ofFun)

variable {K : Set ℂ} {w : ℂ}

open scoped Classical in
/-- The germ along `K ⊆ ℂ` of the **Cauchy kernel** `z ↦ (w - z)⁻¹`, for a point `w` outside `K`.
For `w ∈ K` it is `0` by convention. -/
def cauchyKernel (K : Set ℂ) (w : ℂ) : HolomorphicGermSpace K :=
  if hw : w ∈ K then 0 else
    equivHolomorphicGerms.symm (ofFun (fun z ↦ (w - z)⁻¹) (analyticOnNhd_sub_inv_iff.2 hw))

@[simp]
theorem toGerm_cauchyKernel (hw : w ∉ K) :
    toGerm (cauchyKernel K w) = ((fun z ↦ (w - z)⁻¹ : ℂ → ℂ) : Germ (𝓝ˢ K) ℂ) := by
  simp [cauchyKernel, hw]

theorem cauchyKernel_of_mem (hw : w ∈ K) : cauchyKernel K w = 0 := by
  simp [cauchyKernel, hw]

/-- The germ along `K` of the bounded Cauchy kernel on a neighbourhood `U` of `K` is the germ of
the Cauchy kernel. -/
@[simp]
theorem ofBounded_cauchyKernel {U : Opens ℂ} (h : K ⊆ U) (hw : w ∉ closure (U : Set ℂ)) :
    ofBounded h (BoundedHolomorphicFunctions.cauchyKernel U w) = cauchyKernel K w := by
  ext1
  rw [toGerm_ofBounded, toGerm_cauchyKernel fun hwK ↦ hw (subset_closure (h hwK)), Germ.coe_eq]
  exact eventuallyEq_of_mem (U.isOpen.mem_nhdsSet.2 h) fun z hz ↦
    BoundedHolomorphicFunctions.extend_cauchyKernel hw hz

end TauCeti.HolomorphicGermSpace
