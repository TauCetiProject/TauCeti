/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition

/-!
# Positive powers on bundles are classical once the fractional negative powers are

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms, and `P : Γ(E) → Γ(E)` a classical
pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)`, with domain
`H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is self-adjoint, strictly positive and has
compact resolvent. Seeley's construction of the powers of `A` integrates parametrices of its
resolvent along a ray of spectral parameters, and describes directly only the negative powers
`A^{-τ}` with `0 < τ < 1`. This file passes from these to the positive powers, and computes the
principal symbols of all real powers.

Suppose that for every `0 < τ < 1` there is a classical pseudodifferential operator `T_τ` of order
`-m τ` which is `A^{-τ}` on smooth sections: `A^{-τ} u = T_τ u`.

* **Positive powers.** For every real `σ ≥ 0` every smooth section lies in the domain of `A^σ`,
  and `A^σ` is a classical pseudodifferential operator of order `m σ` on smooth sections
  (`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one`).
  Indeed, with `k = ⌈σ⌉`, `A^σ = A^k A^{-(k - σ)}`, and `A^k` is `P^k` on smooth sections
  (`TauCeti.posPow_natCast_sectionChartSobolevRealization_toLp`), so
  `A^σ` is `P^k ∘ T_{k - σ}`, with `T_0` the identity.

The principal symbols are linear maps `E_x → E_x` of the fibres, which in general do not commute
with one another, and the powers of a positive principal symbol are read on its eigenvectors. Fix a
nonzero covector `ξ ∈ T*ₓM`, a real `r` and a vector `v ∈ E_x` which, for every `0 < τ < 1`, is an
eigenvector with eigenvalue `r ^ (-τ)` of the principal symbol of `T_τ` at `ξ`.

* **Principal symbols of the negative powers.** For `r ≥ 0` and every real `σ ≥ 0`, `v` is an
  eigenvector with eigenvalue `r ^ (-σ)` of the principal symbol of order `-m σ` at `ξ` of an
  operator which is `A^{-σ}` on smooth sections
  (`hasEigenvector_sectionClassicalPrincipalSymbol_of_negPow_of_forall_lt_one` in the namespace
  `TauCeti`). Indeed `A^{-σ} = (A^{-τ})^N` for `σ = N τ` with `0 < τ < 1`, and principal symbols
  multiply (`TauCeti.sectionClassicalPrincipalSymbol_pow`).
* **Principal symbols of the positive powers.** If `v` is moreover an eigenvector with eigenvalue
  `r > 0` of the principal symbol `σ_m(P)(x, ξ)`, then for every real
  `σ ≥ 0`, `v` is an eigenvector with eigenvalue `r ^ σ` of the principal symbol of order `m σ` at
  `ξ` of an operator which is `A^σ` on smooth sections
  (`TauCeti.hasEigenvector_sectionClassicalPrincipalSymbol_of_posPow_of_forall_lt_one`).

When `σ_m(P)(x, ξ)` is self-adjoint and positive for the fibre metric, as for a formally
self-adjoint strictly positive operator
(`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`), its eigenvectors span
`E_x`, so these statements determine the principal symbols of the powers: on each eigenspace of
`σ_m(P)(x, ξ)` with eigenvalue `r`, they act by `r ^ σ` and `r ^ (-σ)`.

* **The principal symbols are the real powers of the principal symbol.** Let `σ_m(P)(x, ξ)` be
  positive, and suppose that for every `0 < τ < 1` the principal symbol at `ξ` of the operator
  describing `A^{-τ}` is the real power `σ_m(P)(x, ξ) ^ (-τ)` of the continuous functional
  calculus of `E_x` (`TauCeti.sectionSymbolRpow`). Then every operator which is `A^{-σ}` on smooth
  sections has principal symbol `σ_m(P)(x, ξ) ^ (-σ)` at `ξ`
  (`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one`),
  and, if `σ_m(P)(x, ξ)` is moreover injective, every operator which is `A^σ` on smooth sections
  has principal symbol `σ_m(P)(x, ξ) ^ σ` at `ξ`
  (`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_forall_lt_one`).
  Both follow from the eigenvector statements, since a real power of a positive endomorphism is
  determined by its action on eigenvectors (`TauCeti.eq_sectionSymbolRpow_iff`).

This is the bundle form of `TauCeti.Analysis.Pseudodifferential.Manifold.Power.Classical`, for
operators on functions, where the principal symbols are scalars.

## Main results

* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one`: the
  positive powers `A^σ` are classical of order `m σ`.
* `TauCeti.hasEigenvector_sectionClassicalPrincipalSymbol_of_negPow_of_forall_lt_one` and
  `TauCeti.hasEigenvector_sectionClassicalPrincipalSymbol_of_posPow_of_forall_lt_one`: the principal
  symbols of the negative and positive powers
  act on the eigenvectors by `r ^ (-σ)` and `r ^ σ`.
* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one`
  and `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_forall_lt_one`:
  the principal symbols of the negative and positive powers are the real powers `σ_m(P) ^ (-σ)`
  and `σ_m(P) ^ σ` of the principal symbol of `P`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator are classical).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ} {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)

/-- The realization of `P` in `L²(E, μ)`, with domain `H^m(M; E)`. -/
local notation "𝒜" =>
  sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm

/-! ### Negative powers -/

include hpos in
/-- If `T` is `A^{-τ}` on smooth sections, then `T ^ N` is `A^{-N τ}` there. -/
private theorem negPow_natCast_mul_toLp {τ : ℝ≥0}
    {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u))
    (N : ℕ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (𝒜).negPow hA h (N * τ) (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ ((T ^ N) u) := by
  induction N generalizing u with
  | zero => simp [LinearPMap.negPow_zero hpos]
  | succ N ih =>
    rw [Nat.cast_succ, add_one_mul, LinearPMap.negPow_add hpos, mul_apply_eq_comp, hT, ih,
      pow_succ, mul_apply_eq_comp]

include hpos in
/-- If `A^{-τ}` is classical on smooth sections for every `0 < τ < 1`, it is for `0 ≤ τ < 1`: the
power `A^0` is the identity. -/
private theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      ∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u))
    {τ : ℝ≥0} (hτ : τ < 1) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      ∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u) := by
  rcases eq_zero_or_pos τ with rfl | hτ0
  · refine ⟨LinearMap.id, ?_, fun u ↦ by
      rw [LinearPMap.negPow_zero hpos, one_apply_eq_self, LinearMap.id_apply]⟩
    simpa using id_mem_sectionClassicalPseudodifferentialOperators
  · exact H τ hτ0 hτ

include hpos in
/-- **The principal symbols of the negative powers.** Let `P` be a classical pseudodifferential
operator of order `m ≥ 0` on a compact manifold whose realization `A` in `L²(E, μ)` is
self-adjoint, strictly positive and has compact resolvent, `ξ ∈ T*ₓM` a nonzero covector,
`r ≥ 0` and `v ∈ E_x`. Suppose that for every `0 < τ < 1` some classical pseudodifferential
operator of order `-m τ` which is `A^{-τ}` on smooth sections has `v` as an eigenvector with
eigenvalue `r ^ (-τ)` of its principal symbol at `ξ`. Then for every real `σ ≥ 0`, `v` is an
eigenvector with eigenvalue `r ^ (-σ)` of the principal symbol of order `-m σ` at `ξ` of every
operator `T` on smooth sections which is `A^{-σ}` there. -/
theorem hasEigenvector_sectionClassicalPrincipalSymbol_of_negPow_of_forall_lt_one {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    {v : E x}
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      Module.End.HasEigenvector (sectionClassicalPrincipalSymbol (-(m * τ)) T x ξ)
        ((r ^ (-(τ : ℝ)) : ℝ) : ℂ) v)
    {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, (𝒜).negPow hA h σ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) :
    Module.End.HasEigenvector (sectionClassicalPrincipalSymbol (-(m * σ)) T x ξ)
      ((r ^ (-(σ : ℝ)) : ℝ) : ℂ) v := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffSection.toLp_injective (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
    2 μ
  -- `v` is nonzero, being an eigenvector of the principal symbol of `A^{-1/2}`.
  have hv : v ≠ 0 := by
    obtain ⟨_, _, _, hT'v⟩ := H 2⁻¹ (by norm_num) (by norm_num)
    exact (Module.End.hasEigenvector_iff.1 hT'v).2
  rcases eq_zero_or_pos σ with rfl | hσ
  · -- `T` is the identity.
    obtain rfl : T = LinearMap.id := LinearMap.ext fun u ↦ hinj <| by
      rw [← hT, LinearPMap.negPow_zero hpos, one_apply_eq_self, LinearMap.id_apply]
    refine Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
    simp [sectionClassicalPrincipalSymbol_id x hξ]
  -- `T = T_τ ^ N` for `σ = N τ` with `0 < τ < 1`, and principal symbols multiply.
  obtain ⟨N, τ, hτ, hτ1, rfl⟩ := exists_eq_natCast_mul_of_pos hσ
  obtain ⟨T', hT', hT'u, hT'v⟩ := H τ hτ hτ1
  obtain rfl : T = T' ^ N := LinearMap.ext fun u ↦ hinj <| by
    rw [← hT, negPow_natCast_mul_toLp hA h hpos hT'u]
  have hord : -(m * ((N * τ : ℝ≥0) : ℝ)) = N * -(m * τ) := by
    push_cast
    ring
  refine Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
  rw [hord, sectionClassicalPrincipalSymbol_pow hT' N x hξ, hT'v.pow_apply, ← Complex.ofReal_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 3
  push_cast
  ring

/-! ### Positive powers -/

include hpos hker in
/-- `A^{-σ}` sends `P^k (T u)` back to `u`, for `σ ≤ k` and `T` describing `A^{-(k - σ)}` on smooth
sections. -/
private theorem negPow_toLp_pow_apply (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {σ : ℝ≥0} {k : ℕ} (hσk : σ ≤ k)
    {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, (𝒜).negPow hA h (k - σ) (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ (T u))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (𝒜).negPow hA h σ (ContMDiffSection.toLp 2 μ ((P ^ k) (T u))) =
      ContMDiffSection.toLp 2 μ u := by
  -- Both sides have the image `A^{-k} (P^k (T u)) = T u = A^{-(k - σ)} u` under the injective
  -- `A^{-(k - σ)}`.
  refine LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker (k - σ) ?_
  rw [← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos, tsub_add_cancel_of_le hσk,
    negPow_natCast_contMDiffSectionToLp_pow_apply hP hm hA h hpos hker k (T u), hT]

include hpos hker in
/-- **The positive powers are classical once the fractional negative ones are.** Let `P` be a
classical pseudodifferential operator of order `m ≥ 0` on a compact manifold whose
realization `A` in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent.
Suppose that for every `0 < τ < 1` some classical pseudodifferential operator of order `-m τ` is
`A^{-τ}` on smooth sections. Then for every real `σ ≥ 0` some classical pseudodifferential operator
`T` of order `m σ` is `A^σ` on smooth sections: every smooth section `u` lies in the domain of
`A^σ`, and `A^σ u = T u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      ∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u))
    (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (m * σ) ∧
      ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u) := by
  -- `A^σ = A^k A^{-(k - σ)}` with `k = ⌈σ⌉`, and `A^k` is `P^k` on smooth sections.
  have hσk : σ ≤ ⌈σ⌉₊ := Nat.le_ceil σ
  obtain ⟨T, hT, hTu⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one hA h hpos H
      (tsub_lt_iff_left hσk |>.2 (Nat.ceil_lt_add_one σ.coe_nonneg))
  refine ⟨(P ^ ⌈σ⌉₊) ∘ₗ T, ?_, fun u ↦
    LinearPMap.posPow_apply_of_negPow_apply_eq hpos hker
      (negPow_toLp_pow_apply hA h hpos hker hP hσk hTu u)⟩
  convert comp_mem_sectionClassicalPseudodifferentialOperators
    (pow_mem_sectionClassicalPseudodifferentialOperators hP ⌈σ⌉₊) hT using 2
  rw [NNReal.coe_sub hσk]
  push_cast
  ring

include hpos hker in
/-- **The principal symbols of the positive powers.** Let `P` and `A` be as in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one`,
`ξ ∈ T*ₓM` a nonzero covector and `v ∈ E_x` an
eigenvector with eigenvalue `r > 0` of the principal symbol of order `m` of `P` at `ξ`. Suppose that
for every
`0 < τ < 1` some classical pseudodifferential operator of order `-m τ` which is `A^{-τ}` on smooth
sections has `v` as an eigenvector with eigenvalue `r ^ (-τ)` of its principal symbol at `ξ`. Then
for every real `σ ≥ 0`, `v` is an eigenvector with eigenvalue `r ^ σ` of the principal symbol of
order `m σ` at `ξ` of every operator `T` on smooth sections which is `A^σ` there. -/
theorem hasEigenvector_sectionClassicalPrincipalSymbol_of_posPow_of_forall_lt_one
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r)
    {v : E x}
    (hPv : Module.End.HasEigenvector (sectionClassicalPrincipalSymbol m P x ξ) (r : ℂ) v)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      Module.End.HasEigenvector (sectionClassicalPrincipalSymbol (-(m * τ)) T x ξ)
        ((r ^ (-(τ : ℝ)) : ℝ) : ℂ) v)
    {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain,
      (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u)) :
    Module.End.HasEigenvector (sectionClassicalPrincipalSymbol (m * σ) T x ξ)
      ((r ^ (σ : ℝ) : ℝ) : ℂ) v := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffSection.toLp_injective (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
    2 μ
  -- `T = P^k ∘ T'` for `k = ⌈σ⌉` and `T'` describing `A^{-(k - σ)}`.
  have hσk : σ ≤ ⌈σ⌉₊ := Nat.le_ceil σ
  obtain ⟨T', hT', hT'u⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one hA h hpos
      (fun τ hτ hτ1 ↦ (H τ hτ hτ1).imp fun _ hT ↦ ⟨hT.1, hT.2.1⟩)
      (tsub_lt_iff_left hσk |>.2 (Nat.ceil_lt_add_one σ.coe_nonneg))
  obtain rfl : T = (P ^ ⌈σ⌉₊) ∘ₗ T' := LinearMap.ext fun u ↦ hinj <| by
    obtain ⟨hu, hTu⟩ := hT u
    rw [← hTu, LinearPMap.posPow_apply_eq_iff hpos hker, LinearMap.comp_apply,
      negPow_toLp_pow_apply hA h hpos hker hP hσk hT'u]
  have hord : m * σ = (⌈σ⌉₊ : ℕ) * m + -(m * ((⌈σ⌉₊ - σ : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_sub hσk]
    push_cast
    ring
  -- `σ(T') v = r^{-(k - σ)} v` and `σ(P)^k v = r^k v`.
  have hT'v := hasEigenvector_sectionClassicalPrincipalSymbol_of_negPow_of_forall_lt_one hA h hpos
    hξ hr.le H hT'u
  refine Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 ?_, (Module.End.hasEigenvector_iff.1 hPv).2⟩
  rw [hord, sectionClassicalPrincipalSymbol_comp
      (pow_mem_sectionClassicalPseudodifferentialOperators hP _) hT', LinearMap.comp_apply,
    hT'v.apply_eq_smul, map_smul, sectionClassicalPrincipalSymbol_pow hP _ x hξ,
    hPv.pow_apply, smul_smul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
    ← Real.rpow_add hr, NNReal.coe_sub hσk]
  congr 3
  push_cast
  ring

/-! ### Principal symbols as real powers of the principal symbol -/

/-- Operators whose principal symbols at `ξ` are the real powers `σ_m(P)(x, ξ) ^ (-τ)` have every
eigenvector of `σ_m(P)(x, ξ)` with eigenvalue `r` as an eigenvector with eigenvalue `r ^ (-τ)`:
the hypothesis of the eigenvector forms
`TauCeti.hasEigenvector_sectionClassicalPrincipalSymbol_of_negPow_of_forall_lt_one` and
`TauCeti.hasEigenvector_sectionClassicalPrincipalSymbol_of_posPow_of_forall_lt_one`. -/
private theorem forall_exists_hasEigenvector_of_forall_exists_eq_sectionSymbolRpow {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hPξ : (sectionClassicalPrincipalSymbol m P x ξ).IsPositive) {r : ℝ} {v : E x}
    (hv : Module.End.HasEigenvector (sectionClassicalPrincipalSymbol m P x ξ) (r : ℂ) v)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      sectionClassicalPrincipalSymbol (-(m * τ)) T x ξ =
        sectionSymbolRpow V (sectionClassicalPrincipalSymbol m P) (-(τ : ℝ)) x ξ)
    (τ : ℝ≥0) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      Module.End.HasEigenvector (sectionClassicalPrincipalSymbol (-(m * τ)) T x ξ)
        ((r ^ (-(τ : ℝ)) : ℝ) : ℂ) v := by
  obtain ⟨T, hT, hTu, hTξ⟩ := H τ hτ hτ1
  refine ⟨T, hT, hTu, Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_,
    (Module.End.hasEigenvector_iff.1 hv).2⟩⟩
  rw [hTξ, sectionSymbolRpow_apply_of_apply_eq_smul _ hξ hPξ hv.apply_eq_smul]

include hpos in
/-- **The principal symbols of the negative powers are the powers of the principal symbol.** Let
`P` be a classical pseudodifferential operator of order `m ≥ 0` on a compact manifold whose
realization `A` in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent, and
`ξ ∈ T*ₓM` a covector at which the principal symbol `σ_m(P)(x, ξ)` is a positive endomorphism of
`E_x`. Suppose that for every `0 < τ < 1` some classical pseudodifferential operator of order
`-m τ` which is `A^{-τ}` on smooth sections has principal symbol `σ_m(P)(x, ξ) ^ (-τ)` at `ξ`, the
real power of the continuous functional calculus of `E_x` (`TauCeti.sectionSymbolRpow`). Then for
every real `σ ≥ 0`, every operator `T` on smooth sections which is `A^{-σ}` there has principal
symbol `σ_m(P)(x, ξ) ^ (-σ)` of order `-m σ` at `ξ`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hPξ : (sectionClassicalPrincipalSymbol m P x ξ).IsPositive)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      sectionClassicalPrincipalSymbol (-(m * τ)) T x ξ =
        sectionSymbolRpow V (sectionClassicalPrincipalSymbol m P) (-(τ : ℝ)) x ξ)
    {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, (𝒜).negPow hA h σ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) :
    sectionClassicalPrincipalSymbol (-(m * σ)) T x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol m P) (-(σ : ℝ)) x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector]
  refine (eq_sectionSymbolRpow_iff _ hξ hPξ).2 fun r v hr hv ↦ ?_
  exact (hasEigenvector_sectionClassicalPrincipalSymbol_of_negPow_of_forall_lt_one hA h hpos hξ hr
    (forall_exists_hasEigenvector_of_forall_exists_eq_sectionSymbolRpow hA h hξ hPξ hv H)
    hT).apply_eq_smul

include hpos hker in
/-- **The principal symbols of the positive powers are the powers of the principal symbol.** Let
`P` and `A` be as in
`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one`, and
`ξ ∈ T*ₓM` a covector at which `σ_m(P)(x, ξ)` is a positive and injective endomorphism of `E_x`.
Suppose that for every `0 < τ < 1` some classical pseudodifferential operator of order `-m τ`
which is `A^{-τ}` on smooth sections has principal symbol `σ_m(P)(x, ξ) ^ (-τ)` at `ξ`. Then for
every real `σ ≥ 0`, every operator `T` on smooth sections which is `A^σ` there has principal symbol
`σ_m(P)(x, ξ) ^ σ` of order `m σ` at `ξ`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_forall_lt_one
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hPξ : (sectionClassicalPrincipalSymbol m P x ξ).IsPositive)
    (hPinj : Function.Injective (sectionClassicalPrincipalSymbol m P x ξ))
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      (∀ u, (𝒜).negPow hA h τ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      sectionClassicalPrincipalSymbol (-(m * τ)) T x ξ =
        sectionSymbolRpow V (sectionClassicalPrincipalSymbol m P) (-(τ : ℝ)) x ξ)
    {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain,
      (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u)) :
    sectionClassicalPrincipalSymbol (m * σ) T x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol m P) σ x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector]
  refine (eq_sectionSymbolRpow_iff _ hξ hPξ).2 fun r v hr hv ↦ ?_
  -- An eigenvector of the injective `σ_m(P)(x, ξ)` has a nonzero eigenvalue, and `P` is classical
  -- of order `m`, since otherwise `σ_m(P)` would be `0`.
  have hv0 := (Module.End.hasEigenvector_iff.1 hv).2
  have hr0 : 0 < r := hr.lt_of_ne fun hr0 ↦ hv0 <| hPinj <| by
    rw [hv.apply_eq_smul, ← hr0, Complex.ofReal_zero, zero_smul, map_zero]
  have hP : P ∈ sectionClassicalPseudodifferentialOperators m := of_not_not fun hP ↦ hv0 <|
    hPinj <| by simp [sectionClassicalPrincipalSymbol_of_notMem hP]
  exact (hasEigenvector_sectionClassicalPrincipalSymbol_of_posPow_of_forall_lt_one hA h hpos hker
    hP hξ hr0 hv
    (forall_exists_hasEigenvector_of_forall_exists_eq_sectionSymbolRpow hA h hξ hPξ hv H)
    hT).apply_eq_smul

end TauCeti
