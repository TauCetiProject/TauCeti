/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.BochnerDual

/-!
# Operator norms under the integral pairing of Bochner spaces

Let `p, q` and `r, s` be two pairs of Hölder conjugate exponents. The integral pairing
`TauCeti.bochnerDualMap 𝕜 X μ p q` embeds `L^q(μ; X⋆)` isometrically into the dual of `Lᵖ(μ; X)` if
`p ≠ 1` or `μ` is semifinite (`TauCeti.norm_bochnerDualMap_of_ne_one_or_semifinite`), and
`Lˢ(ν; Y⋆)` norms `Lʳ(ν; Y)` if `r ≠ ∞` or `ν` is semifinite. Hence, if `μ` is semifinite when
`p = 1` and `ν` is semifinite when `r = ∞`, bounded operators `T : Lᵖ(μ; X) → Lʳ(ν; Y)` and
`T' : Lˢ(ν; Y⋆) → L^q(μ; X⋆)` that are transposes of each other under the pairings have the same
operator norm (`TauCeti.norm_eq_of_bochnerDualMap_apply_eq`). For `1 < p` and `r < ∞` both measures
are arbitrary. Neither fibre needs to be reflexive, and the embeddings need not be onto.

A measure is semifinite if every measurable set of nonzero measure contains a measurable subset of
finite nonzero measure. In particular σ-finite measures are semifinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Proposition 1.3.1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 R S X Y : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S} [MeasurableSpace R]
  {ν : Measure R} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] {p q r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
  [Fact (1 ≤ r)] [Fact (1 ≤ s)] [s.HolderConjugate r]

/-- **The Bochner integral pairing is an isometry if `p ≠ 1` or `μ` is semifinite.** This combines
`TauCeti.norm_bochnerDualMap_of_ne_top` (for `p ≠ 1`, that is, `q < ∞`) and
`TauCeti.norm_bochnerDualMap_one`. Semifinite means that every measurable set of nonzero measure
contains a measurable subset of finite nonzero measure. -/
theorem norm_bochnerDualMap_of_ne_one_or_semifinite
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (g : Lp (StrongDual 𝕜 X) q μ) : ‖bochnerDualMap 𝕜 X μ p q g‖ = ‖g‖ := by
  rcases eq_or_ne p 1 with rfl | hp
  · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    exact norm_bochnerDualMap_one (hμ.resolve_left (not_not.2 rfl)) g
  · exact norm_bochnerDualMap_of_ne_top ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp) g

/-- **Operators in duality have equal norms.** Let `p, q` and `r, s` be two pairs of Hölder
conjugate exponents. Assume that `μ` is semifinite if `p = 1` and that `ν` is semifinite if `r = ∞`,
in the sense that every measurable set of nonzero measure contains a measurable subset of finite
nonzero measure; for `1 < p` and `r < ∞` both measures are arbitrary. Let
`T : Lᵖ(μ; X) → Lʳ(ν; Y)` and `T' : Lˢ(ν; Y⋆) → L^q(μ; X⋆)` be bounded operators with
`∫ (T' g) f dμ = ∫ g (T f) dν` for all `g ∈ Lˢ(ν; Y⋆)` and `f ∈ Lᵖ(μ; X)`. Then `‖T'‖ = ‖T‖`. Thus
the restriction of the Banach adjoint of `T` to the embedded space `Lˢ(ν; Y⋆)` has the norm of `T`,
although `Lˢ(ν; Y⋆)` can be a proper subspace of the dual of `Lʳ(ν; Y)`. -/
theorem norm_eq_of_bochnerDualMap_apply_eq
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (hν : r ≠ ∞ ∨ ∀ s, MeasurableSet s → ν s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ ν t ≠ 0 ∧ ν t < ∞)
    {T : Lp X p μ →L[𝕜] Lp Y r ν}
    {T' : Lp (StrongDual 𝕜 Y) s ν →L[𝕜] Lp (StrongDual 𝕜 X) q μ}
    (h : ∀ g f, bochnerDualMap 𝕜 X μ p q (T' g) f = bochnerDualMap 𝕜 Y ν r s g (T f)) :
    ‖T'‖ = ‖T‖ := by
  refine le_antisymm (T'.opNorm_le_bound (norm_nonneg T) fun g ↦ ?_)
    (T.opNorm_le_bound (norm_nonneg T') fun f ↦ ?_)
  · rw [← norm_bochnerDualMap_of_ne_one_or_semifinite (p := p) hμ (T' g)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    calc ‖bochnerDualMap 𝕜 X μ p q (T' g) f‖ = ‖bochnerDualMap 𝕜 Y ν r s g (T f)‖ := by rw [h]
      _ ≤ ‖g‖ * ‖T f‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (norm_bochnerDualMap_apply_le g) (T f)
      _ ≤ ‖g‖ * (‖T‖ * ‖f‖) := by gcongr; exact T.le_opNorm f
      _ = ‖T‖ * ‖g‖ * ‖f‖ := by ring
  · have hbound (g : Lp (StrongDual 𝕜 Y) s ν) :
        ‖bochnerDualMap 𝕜 Y ν r s g (T f)‖ ≤ ‖T'‖ * ‖f‖ * ‖g‖ := by
      calc ‖bochnerDualMap 𝕜 Y ν r s g (T f)‖ = ‖bochnerDualMap 𝕜 X μ p q (T' g) f‖ := by rw [h]
        _ ≤ ‖T' g‖ * ‖f‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ (norm_bochnerDualMap_apply_le (T' g)) f
        _ ≤ ‖T'‖ * ‖g‖ * ‖f‖ := by gcongr; exact T'.le_opNorm g
        _ = ‖T'‖ * ‖f‖ * ‖g‖ := by ring
    rcases hν with hr | hν
    · exact norm_le_of_dual_pairing_bound_of_ne_top hr (T f) (by positivity) hbound
    · exact norm_le_of_dual_pairing_bound_of_semifinite hν (T f) (by positivity) hbound

end TauCeti
