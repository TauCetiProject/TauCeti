/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition

/-!
# Every real power is classical once the fractional negative powers are

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `P` a classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(M, μ)`, with domain `H^m(M)` (`TauCeti.chartSobolevRealization`), is self-adjoint, strictly
positive and has compact resolvent. Seeley's construction of the powers of `A` integrates
parametrices of its resolvent, and it describes directly only the negative powers `A^{-τ}` with
`0 < τ < 1`. This file passes from these to every real power.

Suppose that for every `0 < τ < 1` there is a classical pseudodifferential operator `T_τ` of order
`-m τ` which is `A^{-τ}` on smooth functions: `A^{-τ} u = T_τ u`.

* **Negative powers.** For every real `σ ≥ 0`, `A^{-σ}` is a classical pseudodifferential operator
  of order `-m σ` on smooth functions
  (`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one`). Indeed, for
  `N > σ` the spectral powers satisfy `A^{-σ} = (A^{-σ / N})^N`, so `A^{-σ}` is `T_{σ / N}^N` on
  smooth functions.
* **Positive powers.** If `P` is moreover elliptic, then for every real `σ ≥ 0` every smooth
  function lies in the domain of `A^σ`, and `A^σ` is a classical pseudodifferential operator of
  order `m σ` on smooth functions (in the namespace `TauCeti`,
  `IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one`).
  Indeed, with `k = ⌈σ⌉`, `A^σ = A^k A^{-(k - σ)}`, and `A^k` is `P^k` on smooth functions
  (`TauCeti.IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp`), so `A^σ` is
  `P^k ∘ T` for the operator `T` describing `A^{-(k - σ)}`.

So every real power `A^z` is classical of order `m z` on smooth functions. The principal symbols
follow the same formulas. Fix a nonzero covector `ξ ∈ T*ₓM` and `r > 0`, and suppose that the
principal symbol of order `-m τ` of `T_τ` at `ξ` is `r ^ (-τ)` for every `0 < τ < 1`. Then the
principal symbol of `A^{-σ}` at `ξ` is `r ^ (-σ)`
(`TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_forall_lt_one`), and, if the principal
symbol of `P` at `ξ` is `r`, that of `A^σ` is `r ^ σ`
(`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_of_posPow_of_forall_lt_one`), since
principal symbols multiply under composition (`TauCeti.classicalPrincipalSymbol_pow`).

For operators of Laplace type the fractional negative powers are known to be classical, and the
results here give all their real powers
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`,
`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`).

## Main results

* `TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one`: the negative
  powers `A^{-σ}` are classical of order `-m σ`.
* `IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one`
  in the namespace `TauCeti`: for elliptic `P`, the positive powers `A^σ` are classical of order
  `m σ`.
* `TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_forall_lt_one`,
  `TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_of_posPow_of_forall_lt_one`: their
  principal symbols are `r ^ (-σ)` and `r ^ σ`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator are classical).
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ} {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ} {hm : 0 ≤ m}
  (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm))
  (h : (chartSobolevRealization hμ he φ hφ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ he φ hφ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ he φ hφ P hm).ker = ⊥)

/-- The realization of `P` in `L²(M, μ)`, with domain `H^m(M)`. -/
local notation "𝒜" => chartSobolevRealization hμ he φ hφ P hm

/-! ### Negative powers -/

include hpos in
/-- If `T` is `A^{-τ}` on smooth functions, then `T ^ N` is `A^{-N τ}` there. -/
private theorem negPow_natCast_mul_toL2 {τ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (𝒜).negPow hA h τ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) (N : ℕ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (𝒜).negPow hA h (N * τ) (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ ((T ^ N) u) := by
  induction N generalizing u with
  | zero => simp [LinearPMap.negPow_zero hpos]
  | succ N ih =>
    rw [Nat.cast_succ, add_one_mul, LinearPMap.negPow_add hpos, mul_apply_eq_comp, hT, ih,
      pow_succ, mul_apply_eq_comp]

/-- A positive real `σ` is `N τ` for a natural number `N` and some `0 < τ < 1`. -/
private theorem exists_eq_natCast_mul {σ : ℝ≥0} (hσ : 0 < σ) :
    ∃ (N : ℕ) (τ : ℝ≥0), 0 < τ ∧ τ < 1 ∧ σ = N * τ := by
  have hN : (0 : ℝ≥0) < (⌊σ⌋₊ + 1 : ℕ) := by positivity
  refine ⟨⌊σ⌋₊ + 1, σ / (⌊σ⌋₊ + 1 : ℕ), div_pos hσ hN, (div_lt_one hN).2 ?_,
    (mul_div_cancel₀ σ hN.ne').symm⟩
  push_cast
  exact Nat.lt_floor_add_one σ

include hpos in
/-- **The negative powers are classical once the fractional ones are.** Let `P` be a classical
pseudodifferential operator of order `m ≥ 0` on a compact manifold whose realization `A` in
`L²(M, μ)` is self-adjoint, strictly positive and has compact resolvent. Suppose that for every
`0 < τ < 1` some classical pseudodifferential operator of order `-m τ` is `A^{-τ}` on smooth
functions. Then for every real `σ ≥ 0` some classical pseudodifferential operator `T` of order
`-m σ` is `A^{-σ}` on smooth functions: `A^{-σ} u = T u` for every smooth `u`. -/
theorem exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * τ)) ∧
      ∀ u, (𝒜).negPow hA h τ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u))
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * σ)) ∧
      ∀ u, (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u) := by
  rcases eq_zero_or_pos σ with rfl | hσ
  · -- `A^0` is the identity.
    refine ⟨LinearMap.id, ?_, fun u ↦ by
      rw [LinearPMap.negPow_zero hpos, one_apply_eq_self, LinearMap.id_apply]⟩
    simpa using id_mem_classicalPseudodifferentialOperators
  -- `A^{-σ} = (A^{-τ})^N` for `σ = N τ` with `0 < τ < 1`.
  obtain ⟨N, τ, hτ, hτ1, rfl⟩ := exists_eq_natCast_mul hσ
  obtain ⟨T, hT, hTu⟩ := H τ hτ hτ1
  refine ⟨T ^ N, ?_, negPow_natCast_mul_toL2 hA h hpos hTu N⟩
  convert pow_mem_classicalPseudodifferentialOperators hT N using 2
  push_cast
  ring

/-! ### Positive powers -/

include hpos hker in
/-- `A^{-σ}` sends `P^k (T u)` back to `u`, for `σ ≤ k` and `T` describing `A^{-(k - σ)}` on smooth
functions. -/
private theorem IsClassicalElliptic.negPow_toL2_pow_apply (hPe : IsClassicalElliptic m P)
    {σ : ℝ≥0} {k : ℕ} (hσk : σ ≤ k)
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (𝒜).negPow hA h (k - σ) (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ ((P ^ k) (T u))) = ContMDiffMap.toL2 μ u := by
  -- Both sides have the image `A^{-k} (P^k (T u)) = T u = A^{-(k - σ)} u` under the injective
  -- `A^{-(k - σ)}`.
  refine LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker (k - σ) ?_
  have h1 := hPe.posPow_natCast_chartSobolevRealization_toLp hA h hpos hker k (T u)
  rw [LinearPMap.posPow_apply_eq_iff hpos hker] at h1
  rw [← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos, tsub_add_cancel_of_le hσk, hT,
    ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply]
  exact h1.symm

include hpos hker in
/-- **The positive powers are classical once the fractional negative ones are.** Let `P` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` on a compact manifold whose
realization `A` in `L²(M, μ)` is self-adjoint, strictly positive and has compact resolvent.
Suppose that for every `0 < τ < 1` some classical pseudodifferential operator of order `-m τ` is
`A^{-τ}` on smooth functions. Then for every real `σ ≥ 0` some classical pseudodifferential operator
`T` of order `m σ` is `A^σ` on smooth functions: every smooth `u` lies in the domain of `A^σ`, and
`A^σ u = T u`. -/
theorem IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one
    (hPe : IsClassicalElliptic m P)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * τ)) ∧
      ∀ u, (𝒜).negPow hA h τ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u))
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (m * σ) ∧
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u) := by
  -- `A^σ = A^k A^{-(k - σ)}` with `k = ⌈σ⌉`, and `A^k` is `P^k` on smooth functions.
  have hσk : σ ≤ ⌈σ⌉₊ := Nat.le_ceil σ
  obtain ⟨T, hT, hTu⟩ :=
    exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one hA h hpos H
      (⌈σ⌉₊ - σ)
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  refine ⟨(P ^ ⌈σ⌉₊) ∘ₗ T, ?_, fun u ↦
    LinearPMap.posPow_apply_of_negPow_apply_eq hpos hker
      (hPe.negPow_toL2_pow_apply hA h hpos hker hσk hTu u)⟩
  convert comp_mem_classicalPseudodifferentialOperators
    (pow_mem_classicalPseudodifferentialOperators hP ⌈σ⌉₊) hT using 2
  rw [NNReal.coe_sub hσk]
  push_cast
  ring

/-! ### Principal symbols -/

include hpos in
/-- **The principal symbols of the negative powers.** Let `P` and `A` be as in
`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one`, `ξ ∈ T*ₓM` a
nonzero covector and `r ≥ 0`. Suppose that for every `0 < τ < 1` some classical pseudodifferential
operator of order `-m τ` which is `A^{-τ}` on smooth functions has principal symbol `r ^ (-τ)` at
`ξ`. Then for every real `σ ≥ 0`, an operator `T` on smooth functions which is `A^{-σ}` there has
principal symbol `r ^ (-σ)` of order `-m σ` at `ξ`. -/
theorem classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_forall_lt_one
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ}
    (hr : 0 ≤ r)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) ∧
      classicalPrincipalSymbol (-(m * τ)) T x ξ = (r ^ (-(τ : ℝ)) : ℝ))
    {σ : ℝ≥0} {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) :
    classicalPrincipalSymbol (-(m * σ)) T x ξ = (r ^ (-(σ : ℝ)) : ℝ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  rcases eq_zero_or_pos σ with rfl | hσ
  · -- `T` is the identity.
    obtain rfl : T = LinearMap.id := LinearMap.ext fun u ↦ hinj <| by
      rw [← hT, LinearPMap.negPow_zero hpos, one_apply_eq_self, LinearMap.id_apply]
    simp [classicalPrincipalSymbol_id x hξ]
  -- `T = T_τ ^ N` for `σ = N τ` with `0 < τ < 1`, and principal symbols multiply.
  obtain ⟨N, τ, hτ, hτ1, rfl⟩ := exists_eq_natCast_mul hσ
  obtain ⟨T', hT', hT'u, hT'ξ⟩ := H τ hτ hτ1
  obtain rfl : T = T' ^ N := LinearMap.ext fun u ↦ hinj <| by
    rw [← hT, negPow_natCast_mul_toL2 hA h hpos hT'u]
  have hord : -(m * ((N * τ : ℝ≥0) : ℝ)) = N * -(m * τ) := by
    push_cast
    ring
  rw [hord, classicalPrincipalSymbol_pow hT' N x hξ, hT'ξ, ← Complex.ofReal_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 2
  push_cast
  ring

include hpos hker in
/-- **The principal symbols of the positive powers.** Let `P` and `A` be as in
`IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one` (in
the namespace `TauCeti`), `ξ ∈ T*ₓM` a nonzero covector at which the principal symbol of order `m`
of `P` is a real `r > 0`, and suppose that for every `0 < τ < 1` some classical pseudodifferential
operator of order `-m τ` which is `A^{-τ}` on smooth functions has principal symbol `r ^ (-τ)` at
`ξ`. Then for every real `σ ≥ 0`, an operator `T` on smooth functions which is `A^σ` there has
principal symbol `r ^ σ` of order `m σ` at `ξ`. -/
theorem IsClassicalElliptic.classicalPrincipalSymbol_eq_rpow_of_posPow_of_forall_lt_one
    (hPe : IsClassicalElliptic m P) {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r) (hPr : classicalPrincipalSymbol m P x ξ = r)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) ∧
      classicalPrincipalSymbol (-(m * τ)) T x ξ = (r ^ (-(τ : ℝ)) : ℝ))
    {σ : ℝ≥0} {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((𝒜).posPow hA h σ).domain,
      (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u)) :
    classicalPrincipalSymbol (m * σ) T x ξ = (r ^ (σ : ℝ) : ℝ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  -- `T = P^k ∘ T'` for `k = ⌈σ⌉` and `T'` describing `A^{-(k - σ)}`.
  have hσk : σ ≤ ⌈σ⌉₊ := Nat.le_ceil σ
  obtain ⟨T', hT', hT'u⟩ :=
    exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one hA h hpos
      (fun τ hτ hτ1 ↦ (H τ hτ hτ1).imp fun _ hT ↦ ⟨hT.1, hT.2.1⟩) (⌈σ⌉₊ - σ)
  obtain rfl : T = (P ^ ⌈σ⌉₊) ∘ₗ T' := LinearMap.ext fun u ↦ hinj <| by
    obtain ⟨hu, hTu⟩ := hT u
    rw [← hTu, LinearPMap.posPow_apply_eq_iff hpos hker, LinearMap.comp_apply,
      hPe.negPow_toL2_pow_apply hA h hpos hker hσk hT'u]
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hord : m * σ = (⌈σ⌉₊ : ℕ) * m + -(m * ((⌈σ⌉₊ - σ : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_sub hσk]
    push_cast
    ring
  rw [hord, classicalPrincipalSymbol_comp (pow_mem_classicalPseudodifferentialOperators hP _) hT',
    classicalPrincipalSymbol_pow hP _ x hξ, hPr,
    classicalPrincipalSymbol_eq_rpow_neg_of_negPow_of_forall_lt_one hA h hpos hξ hr.le H hT'u,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
    ← Real.rpow_add hr, NNReal.coe_sub hσk]
  congr 2
  push_cast
  ring

end TauCeti
