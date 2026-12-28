/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# From uniform approximation to uniform ratios on compact sets

If `u i k` is close to `g (x i k)`, uniformly in `k`, where `g` is continuous without zeros on a
compact set `K` and the points `x i k` lie in `K`, then the ratio `u i k / g (x i k)` is close to
`1`, uniformly in `k`: an additive error `o(1)` is a relative error `o(1)` where `‖g‖` is bounded
below by a positive constant. The range of `k` may depend on `i`. This is how a local limit theorem,
which compares probabilities with a density up to an additive error, gives asymptotic equivalents of
these probabilities that are uniform on compact windows where the density is continuous and
positive.

## Main results

* `IsCompact.eventually_forall_norm_div_sub_one_le`: the passage from differences to ratios.
-/

public section

open Filter

/-- Let `g` be continuous without zeros on a compact set `K`. Suppose that eventually in `i` all the
points `x i k` with `p i k` lie in `K`, and that `u i k - g (x i k) → 0` uniformly over these `k`.
Then `u i k / g (x i k) → 1` uniformly over these `k`. -/
theorem IsCompact.eventually_forall_norm_div_sub_one_le {ι κ X 𝕜 : Type*} [TopologicalSpace X]
    [NormedDivisionRing 𝕜] {K : Set X} (hK : IsCompact K) {l : Filter ι} {p : ι → κ → Prop}
    {u : ι → κ → 𝕜} {x : ι → κ → X} {g : X → 𝕜} (hg : ContinuousOn g K)
    (hg0 : ∀ y ∈ K, g y ≠ 0) (hx : ∀ᶠ i in l, ∀ k, p i k → x i k ∈ K)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ k, p i k → ‖u i k - g (x i k)‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ k, p i k → ‖u i k / g (x i k) - 1‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := hK.exists_forall_le' hg.norm fun y hy ↦ norm_pos_iff.2 (hg0 y hy)
  filter_upwards [hx, hu (ε * δ) (mul_pos hε hδ)] with i hxi hui k hk
  have hgx := hg0 _ (hxi k hk)
  rw [div_sub_one hgx, norm_div, div_le_iff₀ (norm_pos_iff.2 hgx)]
  exact (hui k hk).trans (by gcongr; exact hδg _ (hxi k hk))
