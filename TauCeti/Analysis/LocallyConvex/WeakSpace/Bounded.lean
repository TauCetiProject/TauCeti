/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bounded
public import TauCeti.Analysis.LocallyConvex.IsWeak
public import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Mackey's theorem on bounded sets

In a locally convex space `E` over `𝕜 = ℝ` or `ℂ`, a set `s` is von Neumann bounded if and only
if every continuous linear functional is bounded on it
(`TauCeti.isVonNBounded_iff_forall_strongDual`). Equivalently, `s` is bounded in `E` exactly when
its image is bounded in `WeakSpace 𝕜 E`, the space `E` with the weak topology `σ(E, E′)`
(`TauCeti.isVonNBounded_toWeakSpace_iff`). Consequently two locally convex topologies on the same
space with the same continuous linear functionals have the same bounded sets
(`TauCeti.isVonNBounded_iff_of_forall_continuous_iff`). No Hausdorff or completeness hypothesis
is needed.

Local convexity cannot be dropped: in `ℓ^(1/2)`, whose dual is `ℓ^∞`, the averages
`N⁻¹ (e₁ + ⋯ + e_N)` form a weakly bounded set that is not bounded.

The proof treats one continuous seminorm `p` at a time. Its seminorm form is
`Seminorm.bddAbove_image_iff_forall_dual`: `p` is bounded above on `s` if and only if every linear
functional dominated by a multiple of `p` is bounded on `s`. This is the uniform boundedness
principle for the seminormed space `(E, p)`, Tau Ceti's
`TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded`, and it needs no topology on `E`. A
functional dominated by a continuous seminorm is continuous, and the topology of a locally convex
space is given by its continuous seminorms (`PolynormableSpace.withSeminorms`).

## References

* G. W. Mackey, *On convex topological linear spaces*, Trans. Amer. Math. Soc. 60 (1946),
  519–537.
* H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999,
  Chapter IV, 3.2.
* N. Bourbaki, *Topological Vector Spaces*, Chapter IV, §1, no. 2.
-/

public section

open Bornology Set Topology

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

section Topology

variable [TopologicalSpace E] [PolynormableSpace 𝕜 E]

/-- **Mackey's theorem**: in a locally convex space, a set is von Neumann bounded if and only if
every continuous linear functional is bounded on it. -/
theorem isVonNBounded_iff_forall_strongDual {s : Set E} :
    IsVonNBounded 𝕜 s ↔ ∀ f : StrongDual 𝕜 E, BddAbove ((fun x ↦ ‖f x‖) '' s) := by
  refine ⟨fun hs f ↦ by simpa only [image_eq_range] using hs.bddAbove_range_norm_apply f,
    fun h ↦ ?_⟩
  rw [(PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bddAbove]
  rintro ⟨p, hp⟩
  refine p.bddAbove_image_iff_forall_dual.2 fun f ⟨C, hC⟩ ↦ ?_
  -- A functional dominated by a multiple of the continuous seminorm `p` is continuous.
  have hf : Continuous f := by
    refine (PolynormableSpace.withSeminorms 𝕜 E).continuous_normedSpace_rng 𝕜 f
      ⟨{⟨p, hp⟩}, C.toNNReal, fun x ↦ ?_⟩
    simpa [NNReal.smul_def, Real.coe_toNNReal'] using
      (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (apply_nonneg p x))
  simpa using h ⟨f, hf⟩

/-- A subset of a locally convex space `E` is bounded in `WeakSpace 𝕜 E`, for the weak topology
`σ(E, E′)`, if and only if it is bounded in `E`. -/
@[simp]
theorem isVonNBounded_toWeakSpace_iff {s : Set E} :
    IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' s) ↔ IsVonNBounded 𝕜 s := by
  simp [LinearMap.IsWeak.isVonNBounded_iff (WeakSpace.pairing 𝕜 E),
    isVonNBounded_iff_forall_strongDual, image_image]

end Topology

/-- Two locally convex topologies on `E` with the same continuous linear functionals have the
same von Neumann bounded sets. -/
theorem isVonNBounded_iff_of_forall_continuous_iff {t₁ t₂ : TopologicalSpace E}
    [@PolynormableSpace 𝕜 E _ _ _ t₁] [@PolynormableSpace 𝕜 E _ _ _ t₂]
    (h : ∀ f : E →ₗ[𝕜] 𝕜, Continuous[t₁, _] f ↔ Continuous[t₂, _] f) {s : Set E} :
    @IsVonNBounded 𝕜 E _ _ _ t₁ s ↔ @IsVonNBounded 𝕜 E _ _ _ t₂ s := by
  have key (t : TopologicalSpace E) [@PolynormableSpace 𝕜 E _ _ _ t] :
      @IsVonNBounded 𝕜 E _ _ _ t s ↔
        ∀ f : E →ₗ[𝕜] 𝕜, Continuous[t, _] f → BddAbove ((fun x ↦ ‖f x‖) '' s) :=
    isVonNBounded_iff_forall_strongDual.trans
      ⟨fun H f hf ↦ by simpa using H ⟨f, hf⟩, fun H f ↦ by simpa using H f f.continuous⟩
  rw [key t₁, key t₂]
  exact forall_congr' fun f ↦ imp_congr_left (h f)

end TauCeti
