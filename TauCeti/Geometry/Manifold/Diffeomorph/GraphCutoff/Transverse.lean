/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.GraphCutoff
import TauCeti.Analysis.Calculus.Incidence.GraphTranslate

/-!
# Making a piece of a graph transverse to a linear subspace by a small diffeomorphism

Let `E` and `F` be finite-dimensional real normed spaces, `b : E → F` a map which is `C^n`,
`1 ≤ n`, on an open set `U`, `K ⊆ U` a compact set and `L` a linear subspace of `E × F`. This file
moves the graph of `b` over `K` by a `C^n` diffeomorphism of `E × F`, as small as wanted in `C¹`
and supported in a prescribed neighbourhood `W` of that graph, onto the graph over `K` of a smooth
map `b'` whose graph is transverse to `L`: at every `x` with `(x, b' x) ∈ L`,

`range (id × Db'(x)) ⊔ L = ⊤`

(`TauCeti.exists_contDiff_diffeomorph_image_graphOn_eq_range_id_prod_fderiv_sup_eq_top`).

The construction keeps the regularity `n` of `b` and needs no Morse–Sard threshold for it.

* **Smoothing the source and translating against `L`.** A smooth map `g` is `C¹`-close to `b` on
  a compact neighbourhood of `K`, and almost every vertical translate `g + v` has graph
  transverse to `L`. Since `g` is smooth, the Morse–Sard threshold holds whatever the dimensions,
  and a small such `v` exists. Then `b' = g + v` is smooth, transverse to `L`, and `C¹`-close to
  `b` near `K` (`ContDiffOn.exists_contDiff_norm_sub_lt_and_range_id_prod_fderiv_sup_eq_top`).
  Only the source map is smoothed; `L` is unchanged.
* **Extending the displacement.** The graph cutoff map
  `(x, y) ↦ (x, y + χ (x, y) • (b' x - b x))` of a cutoff `χ` equal to `1` on the graph of `b`
  over `K` (`TauCeti.graphCutoffMap`) carries that graph onto the graph of `b'` over `K`, and for
  `b'` close enough to `b` in `C¹` it is a `C^n` diffeomorphism whose displacement is `ε`-Lipschitz
  (`TauCeti.exists_cutoff_forall_graphCutoffMap`).

The diffeomorphism preserves the vertical fibres `{x} × F`, moves no point by more than `ε`, and
its displacement has compact support inside `W`. So applied in coordinates in which a level set of
a stable manifold of a gradient flow is the linear subspace `L` and the matching level set of an
unstable manifold is a graph, it makes a compact piece of the second transverse to the first by a
`C¹`-small ambient diffeomorphism. Transversality over `K` is `C¹`-open
(`IsCompact.exists_pos_forall_range_id_prod_fderiv_sup_eq_top`), so later perturbations which are
small enough in `C¹` keep it.

## Main results

* `TauCeti.exists_contDiff_diffeomorph_image_graphOn_eq_range_id_prod_fderiv_sup_eq_top`: a
  `C¹`-small `C^n` diffeomorphism supported near the graph of `b` over `K` carries it onto a piece
  of a smooth graph transverse to `L`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2 (transversality is dense and open).
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3
  (genericity of Morse–Smale vector fields: transversality of stable and unstable manifolds by
  local perturbations).
-/

public section

open Function Metric MeasureTheory Set
open scoped ContDiff Manifold NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace TauCeti

/-- **A small diffeomorphism makes a compact piece of a graph transverse to a linear subspace.**
Let `b : E → F` be `C^n`, `1 ≤ n`, on an open set `U`, let `K ⊆ U` be compact, let `W` be an open
neighbourhood of the graph of `b` over `K`, and let `L` be a linear subspace of `E × F`. For every
`ε > 0` there are a smooth map `b' : E → F`, whose graph is transverse to `L` at every point of
incidence, and a `C^n` diffeomorphism `h` of `E × F` carrying the graph of `b` over `K` onto that
of `b'`. It preserves the vertical fibres, its displacement `h - id` has compact support inside
`W`, and it is `ε`-Lipschitz and bounded by `ε`. -/
theorem exists_contDiff_diffeomorph_image_graphOn_eq_range_id_prod_fderiv_sup_eq_top
    {n : ℕ∞} (hn : 1 ≤ n) {U K : Set E} {W : Set (E × F)} {b : E → F} (hU : IsOpen U)
    (hb : ContDiffOn ℝ n b U) (hK : IsCompact K) (hKU : K ⊆ U) (hW : IsOpen W)
    (hKW : K.graphOn b ⊆ W) (L : Submodule ℝ (E × F)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ b' : E → F, ContDiff ℝ ∞ b' ∧
      (∀ x, (x, b' x) ∈ L →
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b' x)).range ⊔ L = ⊤) ∧
      ∃ h : (E × F) ≃ₘ^n⟮𝓘(ℝ, E × F), 𝓘(ℝ, E × F)⟯ (E × F),
        h '' K.graphOn b = K.graphOn b' ∧ (∀ z, (h z).1 = z.1) ∧
        HasCompactSupport (fun z ↦ h z - z) ∧ tsupport (fun z ↦ h z - z) ⊆ W ∧
        LipschitzWith ε (fun z ↦ h z - z) ∧ ∀ z, ‖h z - z‖ ≤ ε := by
  -- A cutoff `χ` equal to `1` on the graph of `b` over `K`, and the `C¹` threshold `δ` below which
  -- its graph cutoff maps are diffeomorphisms with `ε`-Lipschitz displacement.
  obtain ⟨χ, -, hrange, hcs, hsupp, hχ1, hδ⟩ :=
    exists_cutoff_forall_graphCutoffMap hn hU hb hK hKU hW hKW
  obtain ⟨δ, hδ, hmain⟩ := hδ ε hε
  -- The projection `C` of the support of `χ` is a compact subset of `U`.
  have hC : IsCompact (Prod.fst '' tsupport χ) := hcs.isCompact.image continuous_fst
  have hCU : Prod.fst '' tsupport χ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsupp hz).2
  -- A smooth map `b'` transverse to `L` and within `min δ ε` of `b` in `C¹` on that projection.
  have hb1 : ContDiffOn ℝ 1 b U := hb.of_le (by exact_mod_cast hn)
  obtain ⟨b', hb', hclose, htr⟩ :=
    hb1.exists_contDiff_norm_sub_lt_and_range_id_prod_fderiv_sup_eq_top hU hC hCU L
      (lt_min hδ hε)
  obtain ⟨h, hh, hlip⟩ := hmain b' (hb'.contDiffOn.of_le (by exact_mod_cast le_top))
    fun x hx ↦ ⟨(hclose x hx).1.le.trans (min_le_left _ _),
      (hclose x hx).2.le.trans (min_le_left _ _)⟩
  -- The displacement of `h` vanishes off the support of `χ`.
  have hzero (z : E × F) (hz : χ z = 0) : h z - z = 0 := by simp [hh, hz]
  have hsub : support (fun z ↦ h z - z) ⊆ support χ := fun z hz hχz ↦ hz (hzero z hχz)
  refine ⟨b', hb', htr, h, ?_, fun z ↦ by simp [hh], ?_,
    (closure_mono hsub).trans (hsupp.trans inter_subset_left), hlip, fun z ↦ ?_⟩
  · rw [hh]
    exact image_graphCutoffMap_graphOn hχ1
  · exact hcs.mono hsub
  · -- Off the support of `χ` the point is fixed; on it, `|χ| ≤ 1` and `‖b' - b‖ < ε`.
    by_cases hz : χ z = 0
    · rw [hzero z hz, norm_zero]
      exact ε.coe_nonneg
    rw [hh, norm_graphCutoffMap_sub_self]
    have hχz : |χ z| ≤ 1 := by
      obtain ⟨h0, h1⟩ := hrange (mem_range_self z)
      rwa [abs_of_nonneg h0]
    have hdz : ‖(b' - b) z.1‖ ≤ ε :=
      (hclose z.1 ⟨z, subset_closure hz, rfl⟩).1.le.trans (min_le_right _ _)
    calc |χ z| * ‖(b' - b) z.1‖ ≤ 1 * ε := mul_le_mul hχz hdz (norm_nonneg _) zero_le_one
      _ = ε := one_mul _

end TauCeti
