/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A duality criterion for density in `L²`

A vector space `V` of square-integrable functions is dense in `L²(μ)` as soon as the only
square-integrable function orthogonal to all of `V` is zero almost everywhere
(`Submodule.dense_setOf_ae_eq_of_forall_integral_inner_eq_zero`). The criterion is stated for
functions, not for classes, so that `V` may be given by a formula.

In particular, an operator that is linear on compactly supported `C^n` functions, such as a
differential operator, has dense range in `L²(μ)` as soon as the only square-integrable function
orthogonal to its range is zero almost everywhere
(`TauCeti.dense_setOf_contDiff_hasCompactSupport_ae_eq_of_forall_integral_inner_eq_zero`).
-/

public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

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

namespace TauCeti

/-- **Density of the range of an operator on test functions, by duality.** Let `T` be linear on
compactly supported `C^n` functions, with values in `L²(μ)`. If every square-integrable function
orthogonal to all `T v`, with `v` of class `C^n` and compactly supported, vanishes almost
everywhere, then the classes of these functions `T v` are dense in `L²(μ)`. The functions `v` and
`T v` may live on different spaces. -/
theorem dense_setOf_contDiff_hasCompactSupport_ae_eq_of_forall_integral_inner_eq_zero
    {α 𝕜 G F E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {n : ℕ∞ω} {T : (G → F) → α → E}
    (hadd : ∀ u v : G → F, ContDiff ℝ n u → HasCompactSupport u → ContDiff ℝ n v →
      HasCompactSupport v → T (u + v) = T u + T v)
    (hsmul : ∀ (c : 𝕜) (v : G → F), ContDiff ℝ n v → HasCompactSupport v → T (c • v) = c • T v)
    (hT : ∀ v : G → F, ContDiff ℝ n v → HasCompactSupport v → MemLp (T v) 2 μ)
    (h : ∀ g : α → E, MemLp g 2 μ → (∀ v : G → F, ContDiff ℝ n v → HasCompactSupport v →
      ∫ x, ⟪T v x, g x⟫_𝕜 ∂μ = 0) → g =ᵐ[μ] 0) :
    Dense {u : Lp E 2 μ | ∃ v : G → F, ContDiff ℝ n v ∧ HasCompactSupport v ∧ u =ᵐ[μ] T v} := by
  -- Multiplication by a scalar of `𝕜` is additive and continuous, hence `ℝ`-linear.
  have : SMulCommClass ℝ 𝕜 F := ⟨fun r c x ↦
    (map_real_smul (DistribSMul.toAddMonoidHom F c) (continuous_const_smul c) r x).symm⟩
  let W : Submodule 𝕜 (α → E) :=
    { carrier := {f | ∃ v : G → F, ContDiff ℝ n v ∧ HasCompactSupport v ∧ f = T v}
      add_mem' := by
        rintro _ _ ⟨u, hu, huc, rfl⟩ ⟨v, hv, hvc, rfl⟩
        exact ⟨u + v, hu.add hv, huc.add hvc, (hadd u v hu huc hv hvc).symm⟩
      zero_mem' := ⟨0, contDiff_const, .zero, by simpa using (hsmul 0 0 contDiff_const .zero).symm⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, hvc, rfl⟩
        exact ⟨c • v, hv.const_smul c, hvc.smul_left (f := fun _ ↦ c), (hsmul c v hv hvc).symm⟩ }
  have hW := W.dense_setOf_ae_eq_of_forall_integral_inner_eq_zero (μ := μ)
    (by rintro _ ⟨v, hv, hvc, rfl⟩; exact hT v hv hvc)
    fun g hg h' ↦ h g hg fun v hv hvc ↦ h' _ ⟨v, hv, hvc, rfl⟩
  convert hW using 3 with u
  exact ⟨fun ⟨v, hv, hvc, hu⟩ ↦ ⟨_, ⟨v, hv, hvc, rfl⟩, hu⟩,
    fun ⟨_, ⟨v, hv, hvc, hf⟩, hu⟩ ↦ ⟨v, hv, hvc, hf ▸ hu⟩⟩

end TauCeti
