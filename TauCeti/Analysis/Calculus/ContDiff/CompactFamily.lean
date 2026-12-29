/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Topology.Compactness.Normed

/-!
# Uniform bounds for families with compact support over a compact parameter set

Let `f z : E → F` be a family of maps, jointly of class `C²` in the parameter `z` and the point `y`.
If `z` runs over a compact set and the maps `f z` vanish off a common compact set, then the maps,
their derivatives and the Lipschitz constants of their derivatives are bounded uniformly in `z`.
These are the uniform bounds that a superposition operator `ξ ↦ (z ↦ f z (ξ z))` needs in order to
be strictly differentiable on a space of maps controlled in the supremum norm.

The bounds hold for all parameters `z` as soon as all the maps of the family occur for `z` in a
compact set. This covers families that are periodic in a real parameter, whose maps all occur over
one period, and families of maps on a cylinder that are periodic in one variable and constant near
the ends in the other.

## Main results

* `ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact`: the uniform bounds
  over a compact parameter set.
* `ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv`: the uniform bounds over all parameters,
  for a family whose maps all occur over a compact parameter set.
-/

public section

open Function Set Topology
open scoped NNReal

variable {𝕜 P E F : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Families with compact support over a compact parameter set are uniformly bounded in `C²`.**
Let `f z y` be jointly of class `C²`, and let `A` and `S` be compact sets such that `f z` vanishes
off `S` for every `z ∈ A`. Then the maps `f z` with `z ∈ A` are bounded, with bounded and Lipschitz
derivatives, by a constant independent of `z`. -/
theorem ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact {f : P → E → F}
    (hf : ContDiff 𝕜 2 (uncurry f)) {A : Set P} (hA : IsCompact A) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ z ∈ A, ∀ y ∉ S, f z y = 0) :
    ∃ C : ℝ≥0, ∀ z ∈ A, (∀ y, ‖f z y‖ ≤ C) ∧ (∀ y, ‖fderiv 𝕜 (f z) y‖ ≤ C) ∧
      LipschitzWith C (fderiv 𝕜 (f z)) := by
  have hf₁ : ContDiff 𝕜 1 (uncurry fun z ↦ fderiv 𝕜 (f z)) := contDiff_iff_contDiffAt.2 fun _ ↦
    hf.contDiffAt.fderiv_slice (F := uncurry f) (by norm_num)
  have hf₂ : ContDiff 𝕜 0 (uncurry fun z ↦ fderiv 𝕜 (fderiv 𝕜 (f z))) :=
    contDiff_iff_contDiffAt.2 fun _ ↦
      hf₁.contDiffAt.fderiv_slice (F := uncurry fun z ↦ fderiv 𝕜 (f z)) (by norm_num)
  -- The derivatives vanish off `S`, as `S` is closed.
  have h1 (z : P) (hz : z ∈ A) (y : E) (hy : y ∉ S) : fderiv 𝕜 (f z) y = 0 :=
    fderiv_of_notMem_tsupport 𝕜 fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h0 z hz)) hS.isClosed h)
  obtain ⟨C₀, hC₀⟩ := hf.continuous.continuousOn.exists_forall_norm_le_of_isCompact hA hS h0
  obtain ⟨C₁, hC₁⟩ := hf₁.continuous.continuousOn.exists_forall_norm_le_of_isCompact hA hS h1
  obtain ⟨C₂, hC₂⟩ := ContinuousOn.exists_forall_norm_le_of_isCompact
    (g := fun z ↦ fderiv 𝕜 (fderiv 𝕜 (f z))) hf₂.continuous.continuousOn hA hS fun z hz y hy ↦
      fderiv_of_notMem_tsupport 𝕜 fun h ↦
        hy (closure_minimal (support_subset_iff'.2 (h1 z hz)) hS.isClosed h)
  refine ⟨C₀ ⊔ (C₁ ⊔ C₂), fun z hz ↦ ⟨fun y ↦ (hC₀ z hz y).trans (mod_cast le_sup_left),
    fun y ↦ (hC₁ z hz y).trans (mod_cast le_sup_left.trans le_sup_right), ?_⟩⟩
  exact (lipschitzWith_of_nnNorm_fderiv_le (𝕜 := 𝕜) (C := C₂)
    ((hf₁.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero)
      fun y ↦ hC₂ z hz y).weaken (le_sup_right.trans le_sup_right)

/-- **Uniform `C²` bounds for families of compact support.** Let `f_p` be a family of maps `E → F`
that is `C²` jointly in `(p, y)` and zero off a compact set `S` independent of `p`, and suppose that
every map of the family is `f_p` for some `p` in a compact set `Q`. Then the maps `f_p` are bounded,
with bounded and Lipschitz derivatives, uniformly in `p`. -/
theorem ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv {f : P → E → F}
    (hf : ContDiff 𝕜 2 (uncurry f)) {Q : Set P} (hQ : IsCompact Q)
    (hfQ : ∀ p, ∃ p' ∈ Q, f p' = f p) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ p, ∀ y ∉ S, f p y = 0) :
    ∃ C : ℝ≥0, ∀ p, (∀ y, ‖f p y‖ ≤ C) ∧ (∀ y, ‖fderiv 𝕜 (f p) y‖ ≤ C) ∧
      LipschitzWith C (fderiv 𝕜 (f p)) := by
  obtain ⟨C, hC⟩ := hf.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact hQ hS
    fun p _ ↦ h0 p
  refine ⟨C, fun p ↦ ?_⟩
  -- Every map of the family occurs for a parameter in `Q`.
  obtain ⟨p', hp', h⟩ := hfQ p
  exact h ▸ hC p' hp'
