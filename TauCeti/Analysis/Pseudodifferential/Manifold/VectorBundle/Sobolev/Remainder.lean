/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Smoothing

/-!
# Recognising classical operators between bundles from remainders gaining Sobolev orders

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres, with the Sobolev spaces `H^s(M; E)` and `H^s(M; F)` of chart
and frame data forming partitions (`TauCeti.sectionChartReading`). An operator `Γ(E) → Γ(F)` that
gains every Sobolev order, from `H^{-s}(M; E)` to `H^s(M; F)` for every `s`, has order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le`).
Constructions such as Seeley's description of the powers of an elliptic operator only give
remainders gaining every order from **one fixed** Sobolev space `H^{s₀}(M; E)`. This file shows how
to recognise such operators as pseudodifferential. It is the bundle form of
`TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder`.

* **Classical remainders.** A classical pseudodifferential operator `R : Γ(E) → Γ(F)` of order `m`
  which maps `H^{s₀}(M; E)` into every `H^s(M; F)` has order `-∞`
  (`mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`
  in the namespace `TauCeti`).
  Its extension `H^{s₀}(M; E) → H^{s₀ - m}(M; F)` factors through the compact inclusion
  `H^{s₀ - m + 1}(M; F) ⊆ H^{s₀ - m}(M; F)`, so it is compact, and its principal symbol vanishes
  (`TauCeti.sectionClassicalPrincipalSymbol_eq_zero_of_isCompactOperator`): `R` has order
  `m - 1`. Repeating, `R` has every order `m - k`, so it gains every Sobolev order.
* **Remainders of operators commuting with an elliptic operator.** Let `T : Γ(E) → Γ(F)` be an
  operator and `Q` a classical operator of order `m` such that `T - Q` maps `H^{s₀}(M; E)` into
  every `H^s(M; F)`. If `T = L T G` for classical operators `L : Γ(F) → Γ(F)` and
  `G : Γ(E) → Γ(E)` of orders `d` and `-d`, `d > 0`, for instance an invertible elliptic operator
  `L = P` on `E = F` commuting with `T` and its inverse `G`, then `T - Q` has order `-∞`
  (`TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`), so `T` is a
  classical pseudodifferential operator of order `m`
  (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq`). Indeed, with
  `R = T - Q`,

  `R = L R G + (L Q G - Q)`.

  The classical operator `L Q G - Q` of order `m` is `R - L R G`, which maps `H^{s₀}(M; E)` into
  every `H^s(M; F)`, so it has order `-∞` by the first item. Since `G` gains `d` orders and `L`
  loses them, if `R` maps `H^{s₀ - k d}(M; E)` into every `H^s(M; F)`, then so does `L R G` from
  `H^{s₀ - (k + 1) d}(M; E)`, and hence so does `R`. By induction `R` gains every order.

The second item applies to the spectral powers `A^σ` of an elliptic operator `P` on a bundle, with
`L = P` and `G` its inverse: they commute with `P`, and Seeley's construction describes them as
chart quantizations of classical symbols modulo remainders gaining every order from one Sobolev
space.

## Main results

* In the namespace `TauCeti`,
  `mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`:
  a classical operator between bundles gaining every order from one Sobolev space has order `-∞`.
* `TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`,
  `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq`: an operator
  `T = L T G` which agrees with a classical operator `Q` modulo a remainder gaining every order
  from one Sobolev space is `Q` modulo an operator of order `-∞`, hence classical.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §11 (the complex powers of an elliptic operator are classical).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators I*, Ann. of Math. 87 (1968),
  (5.2) (compact operators of order `m` have vanishing principal symbol).
-/

public section

open Bundle OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- **Classical operators between bundles gaining every order from one Sobolev space have order
`-∞`.** On a compact manifold, let the chart and frame data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `E` and
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `F` form partitions, let `R : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`, and `s₀` a real number such that for every real `s` there
is a constant `C` with `‖R u‖_{H^s(M; F)} ≤ C ‖u‖_{H^{s₀}(M; E)}` for every smooth section `u`.
Then `R` has order `-∞`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    R ∈ sectionSmoothingPseudodifferentialOperators := by
  -- `R` has every order `m - k`: its extension `H^{s₀} → H^{s₀ - (m - k)}` is compact.
  have key (k : ℕ) : R ∈ sectionClassicalPseudodifferentialOperators (m - k) := by
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      have hT : IsCompactOperator (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R
          s₀ (s₀ - (m - k))) := by
        rw [sectionChartSobolevExtension, ← LinearMap.rangeClosureMap_comp_rangeClosureExtension
          (piMap_inclusion_sectionChartReading he' φ t' χ hχ b'
            (le_add_of_nonneg_right zero_le_one))
          (h (s₀ - (m - k) + 1))]
        exact (isCompactOperator_sectionChartSobolevInclusion he' φ t' χ hχ b'
          (lt_add_one _)).comp_clm _
      have h' := (sectionClassicalPrincipalSymbol_eq_zero_iff ih).1
        (sectionClassicalPrincipalSymbol_eq_zero_of_isCompactOperator ih hψ hρψ hφ hχφ hT)
      convert h' using 2
      push_cast
      ring
  refine mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le
    (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hφ hχφ
    fun s ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (m + 2 * s)
  exact exists_norm_sectionChartReading_apply_le (key k) hψ hρψ (by linarith)

section Commute

variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {L : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {d s₀ : ℝ}
  (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
  (hG : G ∈ sectionClassicalPseudodifferentialOperators (-d))
include hψ hρψ hφ hχφ hL hG

/-- If `R` gains every order from `H^{s₀}(M; E)`, so does `R - L R G`, for `L` and `G` of orders
`d` and `-d`, `d ≥ 0`. -/
private theorem exists_norm_sectionChartReading_sub_comp_comp_le (hd : 0 ≤ d)
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) (s : ℝ) :
    ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u - L (R (G u)))‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖ := by
  obtain ⟨C₁, hC₁⟩ := h s
  obtain ⟨C₂, hC₂⟩ := exists_norm_sectionChartReading_apply_le (he := he') (t := t') (hρ := hχ)
    (b := b') (he' := he') (φ := φ) (hχ := hχ) (b' := b') hL hφ hχφ (s := s + d) (q := s)
    (by linarith)
  obtain ⟨C₃, hC₃⟩ := h (s + d)
  obtain ⟨C₄, hC₄⟩ := exists_norm_sectionChartReading_apply_le (he := he) (t := t) (hρ := hρ)
    (b := b) (he' := he) (φ := ψ) (hχ := hρ) (b' := b) hG hψ hρψ (s := s₀) (q := s₀)
    (by linarith)
  refine ⟨|C₁| + |C₂| * (|C₃| * |C₄|), fun u ↦ ?_⟩
  calc ‖sectionChartReading he' φ t' χ hχ b' s (R u - L (R (G u)))‖
      ≤ ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ +
          ‖sectionChartReading he' φ t' χ hχ b' s (L (R (G u)))‖ := by
        rw [map_sub]
        exact norm_sub_le _ _
    _ ≤ |C₁| * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖ +
        |C₂| * (|C₃| * (|C₄| * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖)) := by
        gcongr
        · exact le_mul_of_le_mul_of_nonneg_right (hC₁ u) (le_abs_self _) (norm_nonneg _)
        · refine (le_mul_of_le_mul_of_nonneg_right (hC₂ _) (le_abs_self _) (norm_nonneg _)).trans ?_
          gcongr
          refine (le_mul_of_le_mul_of_nonneg_right (hC₃ _) (le_abs_self _) (norm_nonneg _)).trans ?_
          gcongr
          exact le_mul_of_le_mul_of_nonneg_right (hC₄ u) (le_abs_self _) (norm_nonneg _)
    _ = (|C₁| + |C₂| * (|C₃| * |C₄|)) * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖ := by ring

/-- If `R = L R G + R'` with `R'` of order `-∞` and `R` gains every order from `H^{s₀}(M; E)`,
then `R` gains every order from `H^{s₀ - k d}(M; E)` for every `k`. -/
private theorem exists_norm_sectionChartReading_le_sub_mul
    {R' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hR' : R' ∈ sectionSmoothingPseudodifferentialOperators)
    (hsplit : ∀ u, R u = L (R (G u)) + R' u)
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) (k : ℕ) (s : ℝ) :
    ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b (s₀ - k * d) u‖ := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact h s
  | succ k ih =>
    obtain ⟨C₁, hC₁⟩ := exists_norm_sectionChartReading_apply_le (he := he') (t := t') (hρ := hχ)
      (b := b') (he' := he') (φ := φ) (hχ := hχ) (b' := b') hL hφ hχφ (s := s + d) (q := s)
      (by linarith)
    obtain ⟨C₂, hC₂⟩ := ih (s + d)
    obtain ⟨C₃, hC₃⟩ := exists_norm_sectionChartReading_apply_le (he := he) (t := t) (hρ := hρ)
      (b := b) (he' := he) (φ := ψ) (hχ := hρ) (b' := b) hG hψ hρψ (s := s₀ - (k + 1 : ℕ) * d)
      (q := s₀ - k * d)
      (by push_cast; linarith)
    obtain ⟨C₄, hC₄⟩ := exists_norm_sectionChartReading_apply_le (he := he) (t := t) (hρ := hρ)
      (b := b) (he' := he') (φ := φ) (hχ := hχ) (b' := b')
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        (s₀ - (k + 1 : ℕ) * d - s) hR') hψ hρψ (s := s₀ - (k + 1 : ℕ) * d) (q := s)
      (by linarith)
    refine ⟨|C₁| * (|C₂| * |C₃|) + |C₄|, fun u ↦ ?_⟩
    calc ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖
        ≤ ‖sectionChartReading he' φ t' χ hχ b' s (L (R (G u)))‖ +
            ‖sectionChartReading he' φ t' χ hχ b' s (R' u)‖ := by
          rw [hsplit u, map_add]
          exact norm_add_le _ _
      _ ≤ |C₁| * (|C₂| * (|C₃| * ‖sectionChartReading he ψ t ρ hρ b (s₀ - (k + 1 : ℕ) * d) u‖)) +
          |C₄| * ‖sectionChartReading he ψ t ρ hρ b (s₀ - (k + 1 : ℕ) * d) u‖ := by
          gcongr
          · refine (le_mul_of_le_mul_of_nonneg_right (hC₁ _) (le_abs_self _)
                (norm_nonneg _)).trans ?_
            gcongr
            refine (le_mul_of_le_mul_of_nonneg_right (hC₂ _) (le_abs_self _)
                (norm_nonneg _)).trans ?_
            gcongr
            exact le_mul_of_le_mul_of_nonneg_right (hC₃ u) (le_abs_self _) (norm_nonneg _)
          · exact le_mul_of_le_mul_of_nonneg_right (hC₄ u) (le_abs_self _) (norm_nonneg _)
      _ = (|C₁| * (|C₂| * |C₃|) + |C₄|) *
          ‖sectionChartReading he ψ t ρ hρ b (s₀ - (k + 1 : ℕ) * d) u‖ := by
          ring

end Commute

/-- **Operators commuting with an elliptic operator.** On a compact manifold, let the chart and
frame data of `E` and of `F` form partitions, let `T : Γ(E) → Γ(F)` be an operator and `Q` a
classical pseudodifferential operator of order `m`, such that `T - Q` maps `H^{s₀}(M; E)` into
every `H^s(M; F)` for some real `s₀`. If `T = L T G` for classical pseudodifferential operators
`L : Γ(F) → Γ(F)` and `G : Γ(E) → Γ(E)` of orders `d` and `-d`, with `d > 0`, then `T - Q` has
order `-∞`. -/
theorem sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {T Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {L : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {G : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m d : ℝ}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
    (hG : G ∈ sectionClassicalPseudodifferentialOperators (-d)) (hd : 0 < d)
    (hT : L ∘ₗ T ∘ₗ G = T) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s ((T - Q) u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    T - Q ∈ sectionSmoothingPseudodifferentialOperators := by
  set R := T - Q with hRdef
  -- `R = L R G + (L Q G - Q)`.
  have hsplit : R = L ∘ₗ R ∘ₗ G + (L ∘ₗ Q ∘ₗ G - Q) := by
    rw [hRdef, LinearMap.sub_comp, LinearMap.comp_sub, hT]
    abel
  have hsplit_apply (u) : R u = L (R (G u)) + (L ∘ₗ Q ∘ₗ G - Q) u := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply] using LinearMap.congr_fun hsplit u
  -- The classical operator `L Q G - Q` of order `m` is `R - L R G`, which gains every order from
  -- `H^{s₀}`, so it has order `-∞`.
  have hR' : L ∘ₗ Q ∘ₗ G - Q ∈ sectionSmoothingPseudodifferentialOperators := by
    have hmem : L ∘ₗ Q ∘ₗ G - Q ∈ sectionClassicalPseudodifferentialOperators m := by
      refine sub_mem ?_ hQ
      have := comp_mem_sectionClassicalPseudodifferentialOperators hL
        (comp_mem_sectionClassicalPseudodifferentialOperators hQ hG)
      convert this using 2
      ring
    refine
      mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le
        (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hψ hρψ hφ hχφ hmem
        (s₀ := s₀) fun s ↦ ?_
    obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sub_comp_comp_le hψ hρψ hφ hχφ hL hG hd.le
      h s
    refine ⟨C, fun u ↦ ?_⟩
    convert hC u using 3
    rw [hsplit_apply u]
    abel
  -- `R` gains every order from `H^{s₀ - k d}` for every `k`, hence from every `H^{-s}`.
  refine mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le
    (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hφ hχφ
    fun s ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge ((s₀ + s) / d)
  rw [div_le_iff₀ hd] at hk
  obtain ⟨C₁, hC₁⟩ := exists_norm_sectionChartReading_le_sub_mul hψ hρψ hφ hχφ hL hG hR'
    hsplit_apply h k s
  refine ⟨|C₁|, fun u ↦
    (le_mul_of_le_mul_of_nonneg_right (hC₁ u) (le_abs_self _) (norm_nonneg _)).trans ?_⟩
  gcongr
  -- The chart readings of order `s₀ - k d ≤ -s` are those of order `-s` under the componentwise
  -- inclusions `H^{-s}(ℝⁿ) ⊆ H^{s₀ - k d}(ℝⁿ)`, which do not increase norms.
  have hle : s₀ - k * d ≤ -s := by linarith
  rw [← piMap_inclusion_sectionChartReading he ψ t ρ hρ b hle]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (PiLp.norm_piMap_le zero_le_one fun _ ↦
    BesselPotentialSpace.norm_inclusion_le hle) _).trans_eq (one_mul _)

/-- **Operators commuting with an elliptic operator are classical.** On a compact manifold, let
the chart and frame data of `E` and of `F` form partitions, let `T : Γ(E) → Γ(F)` be an operator
and `Q` a classical pseudodifferential operator of order `m`, such that `T - Q` maps
`H^{s₀}(M; E)` into every `H^s(M; F)` for some real `s₀`. If `T = L T G` for classical
pseudodifferential operators `L : Γ(F) → Γ(F)` and `G : Γ(E) → Γ(E)` of orders `d` and `-d`, with
`d > 0`, then `T` is a classical pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {T Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {L : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {G : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m d : ℝ}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
    (hG : G ∈ sectionClassicalPseudodifferentialOperators (-d)) (hd : 0 < d)
    (hT : L ∘ₗ T ∘ₗ G = T) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s ((T - Q) u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    T ∈ sectionClassicalPseudodifferentialOperators m := by
  rw [← sub_add_cancel T Q]
  exact add_mem
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
      (sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq hψ hρψ hφ hχφ hQ hL hG
        hd hT h)) hQ

end TauCeti
