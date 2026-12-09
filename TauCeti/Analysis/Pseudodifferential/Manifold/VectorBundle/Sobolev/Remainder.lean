/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Smoothing

/-!
# Recognising classical operators between bundles from remainders gaining Sobolev orders

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres. Read the Sobolev spaces `H^s(M; E)` and `H^s(M; F)` through
finitely many charts, trivializations, cutoffs and bases (`TauCeti.sectionChartReading`), those of
`F` (and, for the second result below, those of `E`) forming partitions: the chart cutoffs read on
`M` add up to `1`, which forces `M` to be compact, and the frame cutoffs equal `1` over them. An
operator `Γ(E) → Γ(F)` that gains every Sobolev order, from `H^{-s}(M; E)` to `H^s(M; F)` for every
`s`, has order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le`).
Constructions such as Seeley's description of the powers of an elliptic operator on a bundle only
give remainders gaining every order from **one fixed** Sobolev space `H^{s₀}(M; E)`. This file
shows how to recognise such operators as pseudodifferential. It is the bundle form of
`TauCeti.mem_classicalPseudodifferentialOperators_of_comp_comp_eq` for functions; the first result
is deduced from the scalar one, and the second follows the scalar proof of
`TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder`.

* **Classical remainders.** A classical pseudodifferential operator `R : Γ(E) → Γ(F)` of order `m`
  which maps `H^{s₀}(M; E)` into every `H^s(M; F)` has order `-∞`
  (`mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`,
  in the namespace `TauCeti`). Its matrix entries `f ↦ χ₀ ℓ(t'₀ (R (f ψ₀ t₀⁻¹ v)))` in cut-off
  frames are scalar classical operators of order `m` which inherit these estimates
  (`TauCeti.exists_norm_chartReading_sectionEntry_apply_le`), so they have order `-∞` by the scalar
  theorem `TauCeti.mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le`,
  and so does `R` (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`).
  Only the data of `F` need to form a partition here.
* **Remainders of operators commuting with an elliptic operator.** Let `T : Γ(E) → Γ(F)` be a
  linear map and `Q : Γ(E) → Γ(F)` a classical operator of order `m` such that `T - Q` maps
  `H^{s₀}(M; E)` into every `H^s(M; F)`. If `T = L T G` for classical operators `L : Γ(F) → Γ(F)`
  and `G : Γ(E) → Γ(E)` of orders `d` and `-d`, `d > 0`, for instance an invertible elliptic
  operator `L` on `F = E` commuting with `T` and its inverse `G`, then `T - Q` has order `-∞`
  (`TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`), so `T` is a
  classical pseudodifferential operator of order `m`
  (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq`). Indeed, with
  `R = T - Q`,

  `R = L R G + (L Q G - Q)`.

  The classical operator `L Q G - Q` of order `m` is `R - L R G`, which maps `H^{s₀}(M; E)` into
  every `H^s(M; F)`, so it has order `-∞` by the first item. Since `G` gains `d` orders and `L`
  loses them, if `R` maps `H^{s₀ - k d}(M; E)` into every `H^s(M; F)`, then so does `L R G` from
  `H^{s₀ - (k + 1) d}(M; E)`, and hence so does `R`. By induction `R` gains every order.

The second item applies to the spectral powers `A^σ` of an operator `P` of Laplace type on a
bundle, with `L = P` and `G` its Green operator, a classical operator of order `-2`
(`mem_sectionClassicalPseudodifferentialOperators_of_toLp_eq_greenOperator` in the namespace
`TauCeti.IsSectionClassicalElliptic`): the powers commute with `P` and `G`, and Seeley's
construction describes them as chart quantizations of symbols modulo remainders that are only
controlled from the fixed space `L²(E, μ)`
(`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).

## Main results

* `mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`
  (in the namespace `TauCeti`): a classical operator between bundles gaining every order from one
  Sobolev space has order `-∞`.
* `TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`,
  `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq`: an operator
  `T = L T G` which agrees with a classical operator `Q` modulo a remainder gaining every order
  from one Sobolev space is `Q` modulo an operator of order `-∞`, hence classical.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §11 (the complex powers of an elliptic operator are classical).
-/

public section

open Bundle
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
`-∞`.** Let the chart and frame data `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` defining the Sobolev norms of `F`
form a partition: the chart cutoffs `φⱼ` read on `M` add up to `1`, and the frame cutoffs `χⱼ`
equal `1` over them. Let `R : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`,
and `s₀` a real number such that for every real `s` there is a constant `C` with
`‖R u‖_{H^s(M; F)} ≤ C ‖u‖_{H^{s₀}(M; E)}` in the chart readings for every smooth section `u`,
where the Sobolev norms of `E` are those of any finite chart and frame data. Then `R` has order
`-∞`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    R ∈ sectionSmoothingPseudodifferentialOperators := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' φ hφ
  -- Every matrix entry is classical of order `m` and gains every order from `H^{s₀}(M)`.
  exact mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨.of_compactSpace R, fun t₀ _ ψ₀ hψ₀ v t'₀ _ χ₀ hχ₀ ℓ ↦
      mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le hφ
        ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hR).2 t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ)
        fun s ↦
          exists_norm_chartReading_sectionEntry_apply_le hφ hχφ (h s) t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ⟩

section Commute

variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {d s₀ : ℝ} (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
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
  obtain ⟨C₂, hC₂⟩ := exists_norm_sectionChartReading_apply_le (he' := he') (φ := φ) (t' := t')
    (hχ := hχ) (b' := b') (t := t') (hρ := hχ) (b := b') hL hφ hχφ (s := s + d) (q := s)
    (by linarith)
  obtain ⟨C₃, hC₃⟩ := h (s + d)
  obtain ⟨C₄, hC₄⟩ := exists_norm_sectionChartReading_apply_le (he' := he) (φ := ψ) (t' := t)
    (hχ := hρ) (b' := b) (t := t) (hρ := hρ) (b := b) hG hψ hρψ (s := s₀) (q := s₀) (by linarith)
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
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖)
    (k : ℕ) (s : ℝ) :
    ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b (s₀ - k * d) u‖ := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact h s
  | succ k ih =>
    obtain ⟨C₁, hC₁⟩ := exists_norm_sectionChartReading_apply_le (he' := he') (φ := φ) (t' := t')
      (hχ := hχ) (b' := b') (t := t') (hρ := hχ) (b := b') hL hφ hχφ (s := s + d) (q := s)
      (by linarith)
    obtain ⟨C₂, hC₂⟩ := ih (s + d)
    obtain ⟨C₃, hC₃⟩ := exists_norm_sectionChartReading_apply_le (he' := he) (φ := ψ) (t' := t)
      (hχ := hρ) (b' := b) (t := t) (hρ := hρ) (b := b) hG hψ hρψ (s := s₀ - (k + 1 : ℕ) * d)
      (q := s₀ - k * d)
      (by push_cast; linarith)
    obtain ⟨C₄, hC₄⟩ := exists_norm_sectionChartReading_apply_le (he' := he') (φ := φ) (t' := t')
      (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b)
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        (s₀ - (k + 1 : ℕ) * d - s) hR') hψ hρψ (s := s₀ - (k + 1 : ℕ) * d) (q := s)
      (by linarith)
    refine ⟨|C₁| * (|C₂| * |C₃|) + |C₄|, fun u ↦ ?_⟩
    calc ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖
        ≤ ‖sectionChartReading he' φ t' χ hχ b' s (L (R (G u)))‖ +
            ‖sectionChartReading he' φ t' χ hχ b' s (R' u)‖ := by
          rw [hsplit u, map_add]
          exact norm_add_le _ _
      _ ≤ |C₁| * (|C₂| * (|C₃| *
            ‖sectionChartReading he ψ t ρ hρ b (s₀ - (k + 1 : ℕ) * d) u‖)) +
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

/-- **Operators between bundles commuting with an elliptic operator.** Let the chart and frame data
of `E` and of `F` form partitions: their chart cutoffs read on `M` add up to `1`, and their frame
cutoffs equal `1` over them. Let `T : Γ(E) → Γ(F)` be a linear map and `Q : Γ(E) → Γ(F)` a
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
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m d : ℝ} (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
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
        (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hφ hχφ
        hmem (s₀ := s₀) fun s ↦ ?_
    obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sub_comp_comp_le hψ hρψ hφ hχφ hL hG hd.le h s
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
  obtain ⟨C₁, hC₁⟩ :=
    exists_norm_sectionChartReading_le_sub_mul hψ hρψ hφ hχφ hL hG hR' hsplit_apply h k s
  refine ⟨|C₁|, fun u ↦
    (le_mul_of_le_mul_of_nonneg_right (hC₁ u) (le_abs_self _) (norm_nonneg _)).trans ?_⟩
  gcongr
  -- The chart-reading norms increase with the order.
  rw [← piMap_inclusion_sectionChartReading he ψ t ρ hρ b (by linarith : s₀ - k * d ≤ -s)]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (PiLp.norm_piMap_le zero_le_one fun _ ↦
    BesselPotentialSpace.norm_inclusion_le _) _).trans_eq (one_mul _)

/-- **Operators between bundles commuting with an elliptic operator are classical.** Let the chart
and frame data of `E` and of `F` form partitions: their chart cutoffs read on `M` add up to `1`,
and their frame cutoffs equal `1` over them. Let `T : Γ(E) → Γ(F)` be a linear map and
`Q : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m`, such that `T - Q` maps
`H^{s₀}(M; E)` into every `H^s(M; F)` for some real `s₀`. If `T = L T G` for classical
pseudodifferential operators `L : Γ(F) → Γ(F)` and `G : Γ(E) → Γ(E)` of orders `d` and `-d`, with
`d > 0`, then `T` is a classical pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {T Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m d : ℝ} (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
    (hG : G ∈ sectionClassicalPseudodifferentialOperators (-d)) (hd : 0 < d)
    (hT : L ∘ₗ T ∘ₗ G = T) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s ((T - Q) u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    T ∈ sectionClassicalPseudodifferentialOperators m := by
  have := add_mem hQ
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
      (sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq hψ hρψ hφ hχφ hQ hL hG
        hd hT h))
  rwa [add_sub_cancel] at this

end TauCeti
