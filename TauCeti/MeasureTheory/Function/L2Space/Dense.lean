/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A duality criterion for density in `L²`

A vector space `V` of square-integrable functions is dense in `L²(μ)` as soon as the only
square-integrable function orthogonal to all of `V` is zero almost everywhere
(`Submodule.dense_setOf_ae_eq_of_forall_integral_inner_eq_zero`). The criterion is stated for
functions, not for classes, so that `V` may be given by a formula, such as the range of a
differential operator on test functions.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Submodule

/-- **Density in `L²` by duality.** Let `V` be a vector space of square-integrable functions. If
every square-integrable function `g` with `∫ ⟪f, g⟫ = 0` for all `f ∈ V` vanishes almost
everywhere, then the classes of the functions in `V` are dense in `L²(μ)`. -/
theorem dense_setOf_ae_eq_of_forall_integral_inner_eq_zero {α 𝕜 E : Type*} [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (V : Submodule 𝕜 (α → E)) (hV : ∀ f ∈ V, MemLp f 2 μ)
    (h : ∀ g : α → E, MemLp g 2 μ → (∀ f ∈ V, ∫ x, ⟪f x, g x⟫_𝕜 ∂μ = 0) → g =ᵐ[μ] 0) :
    Dense {u : Lp E 2 μ | ∃ f ∈ V, u =ᵐ[μ] f} := by
  let W : Submodule 𝕜 (Lp E 2 μ) :=
    { carrier := {u | ∃ f ∈ V, u =ᵐ[μ] f}
      zero_mem' := ⟨0, V.zero_mem, Lp.coeFn_zero _ _ _⟩
      add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
        ⟨f + g, V.add_mem hf hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
      smul_mem' := fun c u ⟨f, hf, hu⟩ ↦
        ⟨c • f, V.smul_mem c hf, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩ }
  refine (Submodule.dense_iff_topologicalClosure_eq_top (s := W)).2
    (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun g hg ↦ ?_))
  refine Lp.ext ((h g (Lp.memLp g) fun f hf ↦ ?_).trans (Lp.coeFn_zero _ _ _).symm)
  rw [← (Submodule.mem_orthogonal W g).1 hg ((hV f hf).toLp f) ⟨f, hf, (hV f hf).coeFn_toLp⟩,
    L2.inner_def]
  exact integral_congr_ae ((hV f hf).coeFn_toLp.mono fun x hx ↦ by simp only [hx])

end Submodule
