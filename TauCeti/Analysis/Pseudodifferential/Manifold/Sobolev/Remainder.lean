/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.CompactOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Smoothing
import TauCeti.Analysis.Normed.Group.ScaleBootstrap

/-!
# Recognising classical operators from remainders gaining Sobolev orders

Let `M` be a compact manifold modelled on `ℝⁿ`, with the Sobolev spaces `H^s(M)` of finitely many
charts `eᵢ` and cutoffs `ψᵢ` whose readings on `M` add up to `1` (`TauCeti.chartReading`). An
operator on the smooth functions on `M` that gains every Sobolev order, from `H^{-s}(M)` to
`H^s(M)` for every `s`, has order `-∞`
(`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le`). Constructions
such as Seeley's description of the powers of an elliptic operator only give remainders gaining
every order from **one fixed** Sobolev space `H^{s₀}(M)`. This file shows how to recognise such
operators as pseudodifferential.

* **Classical remainders.** A classical pseudodifferential operator `R` of order `m` which maps
  `H^{s₀}(M)` into every `H^s(M)` has order `-∞`
  (`TauCeti.mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le`).
  Its extension `H^{s₀}(M) → H^{s₀ - m}(M)` factors through the compact inclusion
  `H^{s₀ - m + 1}(M) ⊆ H^{s₀ - m}(M)`, so it is compact, and its principal symbol vanishes
  (`TauCeti.classicalPrincipalSymbol_eq_zero_of_isCompactOperator`): `R` has order `m - 1`.
  Repeating, `R` has every order `m - k`, so it gains every Sobolev order.
* **Remainders of operators commuting with an elliptic operator.** Let `T` be an operator on the
  smooth functions and `Q` a classical operator of order `m` such that `T - Q` maps `H^{s₀}(M)`
  into every `H^s(M)`. If `T = E T G` for classical operators `E` and `G` of orders `d` and `-d`,
  `d > 0`, for instance an invertible elliptic operator `E` commuting with `T` and its inverse
  `G`, then `T - Q` has order `-∞`
  (`TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq`), so `T` is a classical
  pseudodifferential operator of order `m`
  (`TauCeti.mem_classicalPseudodifferentialOperators_of_comp_comp_eq`). Indeed, with `R = T - Q`,

  `R = E R G + (E Q G - Q)`.

  The classical operator `E Q G - Q` of order `m` is `R - E R G`, which maps `H^{s₀}(M)` into
  every `H^s(M)`, so it has order `-∞` by the first item. Since `G` gains `d` orders and `E`
  loses them, if `R` maps `H^{s₀ - k d}(M)` into every `H^s(M)`, then so does `E R G` from
  `H^{s₀ - (k + 1) d}(M)`, and hence so does `R`. By induction `R` gains every order
  (`TauCeti.forall_exists_norm_le_of_eq_comp_comp_add`).

The second item applies to the spectral powers `A^σ` of an operator `P` of Laplace type, with
`E = P` and `G` its inverse: they commute with `P`, and Seeley's construction describes them as
chart quantizations of classical symbols modulo remainders gaining every order from one Sobolev
space.

## Main results

* `TauCeti.mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le`: a
  classical operator gaining every order from one Sobolev space has order `-∞`.
* `TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq`,
  `TauCeti.mem_classicalPseudodifferentialOperators_of_comp_comp_eq`: an operator `T = E T G`
  which agrees with a classical operator `Q` modulo a remainder gaining every order from one
  Sobolev space is `Q` modulo an operator of order `-∞`, hence classical.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §11 (the complex powers of an elliptic operator are classical).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators I*, Ann. of Math. 87 (1968),
  (5.2) (compact operators of order `m` have vanishing principal symbol).
-/

public section

open OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- **Classical operators gaining every order from one Sobolev space have order `-∞`.** On a
compact manifold, with the Sobolev spaces of a chart partition `ψᵢ`, let `R` be a classical
pseudodifferential operator of order `m`, and `s₀` a real number such that for every real `s` there
is a constant `C` with `‖R u‖_{H^s(M)} ≤ C ‖u‖_{H^{s₀}(M)}` for every smooth `u`. Then `R` has
order `-∞`. -/
theorem mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
    (hR : R ∈ classicalPseudodifferentialOperators m) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖chartReading he ψ s (R u)‖ ≤ C * ‖chartReading he ψ s₀ u‖) :
    R ∈ smoothingPseudodifferentialOperators := by
  -- `R` has every order `m - k`: its extension `H^{s₀} → H^{s₀ - (m - k)}` is compact.
  have key (k : ℕ) : R ∈ classicalPseudodifferentialOperators (m - k) := by
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      have hT : IsCompactOperator (chartSobolevExtension he ψ he ψ R s₀ (s₀ - (m - k))) := by
        rw [chartSobolevExtension, ← LinearMap.rangeClosureMap_comp_rangeClosureExtension
          (piMap_inclusion_chartReading he ψ (le_add_of_nonneg_right zero_le_one))
          (h (s₀ - (m - k) + 1))]
        exact (isCompactOperator_chartSobolevInclusion he ψ (lt_add_one _)).comp_clm _
      have h' := (classicalPrincipalSymbol_eq_zero_iff ih).1
        (classicalPrincipalSymbol_eq_zero_of_isCompactOperator ih hψ hψ hT)
      convert h' using 2
      push_cast
      ring
  refine mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le hψ fun s ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (m + 2 * s)
  exact exists_norm_chartReading_apply_le (key k) hψ (by linarith)

/-- **Operators commuting with an elliptic operator.** On a compact manifold, with the Sobolev
spaces of a chart partition `ψᵢ`, let `T` be an operator on the smooth functions and `Q` a
classical pseudodifferential operator of order `m`, such that `T - Q` maps `H^{s₀}(M)` into every
`H^s(M)` for some real `s₀`. If `T = E T G` for classical pseudodifferential operators `E` and `G`
of orders `d` and `-d`, with `d > 0`, then `T - Q` has order `-∞`. -/
theorem sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {T Q E G : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m d : ℝ}
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hE : E ∈ classicalPseudodifferentialOperators d)
    (hG : G ∈ classicalPseudodifferentialOperators (-d)) (hd : 0 < d) (hT : E ∘ₗ T ∘ₗ G = T)
    {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖chartReading he ψ s ((T - Q) u)‖ ≤ C * ‖chartReading he ψ s₀ u‖) :
    T - Q ∈ smoothingPseudodifferentialOperators := by
  set R := T - Q with hRdef
  -- `R = E R G + (E Q G - Q)`.
  have hsplit : R = E ∘ₗ R ∘ₗ G + (E ∘ₗ Q ∘ₗ G - Q) := by
    rw [hRdef, LinearMap.sub_comp, LinearMap.comp_sub, hT]
    abel
  have hsplit_apply (u) : R u = E (R (G u)) + (E ∘ₗ Q ∘ₗ G - Q) u := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply] using LinearMap.congr_fun hsplit u
  -- The classical operator `E Q G - Q` of order `m` is `R - E R G`, which gains every order from
  -- `H^{s₀}`, so it has order `-∞`.
  have hR' : E ∘ₗ Q ∘ₗ G - Q ∈ smoothingPseudodifferentialOperators := by
    have hmem : E ∘ₗ Q ∘ₗ G - Q ∈ classicalPseudodifferentialOperators m := by
      refine sub_mem ?_ hQ
      have := comp_mem_classicalPseudodifferentialOperators hE
        (comp_mem_classicalPseudodifferentialOperators hQ hG)
      convert this using 2
      ring
    refine mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le hψ hmem
      (s₀ := s₀) fun s ↦ ?_
    obtain ⟨C, hC⟩ := exists_norm_sub_comp_comp_le (chartReading he ψ) (chartReading he ψ)
      (fun s ↦ exists_norm_chartReading_apply_le (hc' := he) (φ := ψ) hE hψ (by linarith))
      (exists_norm_chartReading_apply_le (hc' := he) (φ := ψ) hG hψ (s := s₀) (t := s₀)
        (by linarith)) h s
    refine ⟨C, fun u ↦ ?_⟩
    convert hC u using 3
    rw [hsplit_apply u]
    abel
  -- `R` gains every order from `H^{s₀ - k d}` for every `k`, hence from every `H^{-s}`.
  refine mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le hψ fun s ↦
    forall_exists_norm_le_of_eq_comp_comp_add (chartReading he ψ) (chartReading he ψ)
      (fun u _ _ hrs ↦ norm_chartReading_le_of_le he ψ hrs u)
      (fun s ↦ exists_norm_chartReading_apply_le (hc' := he) (φ := ψ) hE hψ (by linarith))
      (fun r ↦ exists_norm_chartReading_apply_le (hc' := he) (φ := ψ) hG hψ (by linarith))
      (fun r s ↦ exists_norm_chartReading_apply_le (hc' := he) (φ := ψ)
        (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (r - s) hR')
        hψ (by linarith))
      hd hsplit_apply h (-s) s

/-- **Operators commuting with an elliptic operator are classical.** On a compact manifold, with
the Sobolev spaces of a chart partition `ψᵢ`, let `T` be an operator on the smooth functions and
`Q` a classical pseudodifferential operator of order `m`, such that `T - Q` maps `H^{s₀}(M)` into
every `H^s(M)` for some real `s₀`. If `T = E T G` for classical pseudodifferential operators `E`
and `G` of orders `d` and `-d`, with `d > 0`, then `T` is a classical pseudodifferential operator
of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {T Q E G : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m d : ℝ}
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hE : E ∈ classicalPseudodifferentialOperators d)
    (hG : G ∈ classicalPseudodifferentialOperators (-d)) (hd : 0 < d) (hT : E ∘ₗ T ∘ₗ G = T)
    {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖chartReading he ψ s ((T - Q) u)‖ ≤ C * ‖chartReading he ψ s₀ u‖) :
    T ∈ classicalPseudodifferentialOperators m := by
  have := add_mem hQ (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m
    (sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq hψ hQ hE hG hd hT h))
  rwa [add_sub_cancel] at this

end TauCeti
