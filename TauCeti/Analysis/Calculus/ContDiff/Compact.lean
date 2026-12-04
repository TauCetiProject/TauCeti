/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Differentiability on compact sets

Local eventual `C^n` regularity admits a common eventual threshold on a compact set
(`IsCompact.eventually_forall_contDiffAt_of_eventually_contDiffOn`). A map that is `C^n`,
`1 ≤ n`, at every point of a compact set has bounded derivative on it
(`IsCompact.exists_norm_fderiv_le`). Composing with a map that is `C^m` near a compact set `K`
turns derivative bounds `‖Dʲ f x‖ ≤ Dʲ` at points with `f x ∈ K` into bounds `(A D)ʲ`, with one
constant `A` for all of `K` (`IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow`).

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞}

/-- A compact subset admits one eventual threshold for pointwise `C^n` regularity when each
point has an eventually `C^n` neighborhood. -/
theorem IsCompact.eventually_forall_contDiffAt_of_eventually_contDiffOn
    {K : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in l, ContDiffOn 𝕜 n (f k) V) :
    ∀ᶠ k in l, ∀ x ∈ K, ContDiffAt 𝕜 n (f k) x := by
  refine hK.induction_on (p := fun S ↦ ∀ᶠ k in l,
    ∀ x ∈ S, ContDiffAt 𝕜 n (f k) x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro S T hST hT
    exact hT.mono fun _ hk x hx ↦ hk x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT x hx
    exact hx.elim (hkS x) (hkT x)
  · intro x hx
    obtain ⟨V, hV, hxV, hVsmooth⟩ := hlocal x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
      hVsmooth.mono fun _ hk _ hy ↦ hk.contDiffAt (hV.mem_nhds hy)⟩

/-- The derivative of a map that is `C^n`, with `1 ≤ n`, at every point of a compact set `K` is
bounded on `K` by a single constant. -/
theorem IsCompact.exists_norm_fderiv_le {f : E → F} {K : Set E}
    (hK : IsCompact K) (hn : 1 ≤ n) (hf : ∀ x ∈ K, ContDiffAt 𝕜 n f x) :
    ∃ M : ℝ≥0, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    ((hf x hx).continuousAt_fderiv (zero_lt_one.trans_le hn).ne').continuousWithinAt
  exact ⟨M.toNNReal, fun x hx ↦ (hM x hx).trans (Real.le_coe_toNNReal M)⟩

/-- **Composition bounds over a compact window.** Let `g` be `C^m` on an open set `U` containing a
compact set `K`. Then there is `A ≥ 1` such that, for every map `f` that is `C^m` at a point `x`
with `f x ∈ K` and derivatives of orders `1, …, m` at `x` bounded by `Dʲ`, the derivatives of
`g ∘ f` at `x` of orders `1, …, m` are bounded by `(A D)ʲ`. So the normalization `‖Dʲ f‖ ≤ Dʲ`,
which is preserved by affine reparametrization, passes through `g` with one constant for the whole
of `K`. -/
theorem IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {g : F → G} {U K : Set F} {m : ℕ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hg : ContDiffOn 𝕜 m g U) :
    ∃ A, 1 ≤ A ∧ ∀ (f : E → F) (x : E), f x ∈ K → ContDiffAt 𝕜 m f x → ∀ D,
      (∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv 𝕜 j f x‖ ≤ D ^ j) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv 𝕜 j (g ∘ f) x‖ ≤ (A * D) ^ j := by
  obtain ⟨C, hC₀, hC⟩ := hg.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU
  refine ⟨max 1 (m.factorial * C), le_max_left _ _, fun f x hx hf D hfD j hj₁ hj ↦ ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans ((hfD 1 le_rfl (hj₁.trans hj)).trans_eq (pow_one D))
  have hA : (j.factorial : ℝ) * C ≤ max 1 (m.factorial * C) :=
    (by gcongr : (j.factorial : ℝ) * C ≤ m.factorial * C).trans (le_max_right _ _)
  calc ‖iteratedFDeriv 𝕜 j (g ∘ f) x‖ ≤ j.factorial * C * D ^ j :=
        TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
          ((hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hj))
          (hf.of_le (by exact_mod_cast hj)) (fun i hi ↦ hC i (hi.trans hj) (f x) hx)
          fun i hi₁ hi ↦ hfD i hi₁ (hi.trans hj)
    _ ≤ max 1 (m.factorial * C) ^ j * D ^ j := by
        gcongr
        exact hA.trans (le_self_pow₀ (le_max_left _ _) (by omega))
    _ = (max 1 (m.factorial * C) * D) ^ j := (mul_pow _ _ _).symm
