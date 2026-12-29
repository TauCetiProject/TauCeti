/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.Inverse
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# Inverses of elliptic operators between vector bundles on a compact manifold

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, let `E`, `F` be smooth
complex vector bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be
an elliptic classical pseudodifferential operator of order `m`
(`TauCeti.IsSectionClassicalElliptic`). This file shows that **every left inverse of `P` is a
classical pseudodifferential operator of order `-m`**
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id` in the namespace
`TauCeti.IsSectionClassicalElliptic`), whose principal symbol is the fibrewise inverse of that of
`P` (`sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_eq_id`, in the same
namespace). No continuity of the left inverse is assumed. The same holds for every linear map `Q`
which is a left inverse only modulo operators of order `-∞`
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem` in the same namespace). For
instance, a linear map `G` with `P ∘ G ∘ P = P` is such a `Q` when the projection `1 - G ∘ P` onto
the kernel of `P` has order `-∞`. In particular every integer power
`A^k`, `k ∈ ℤ`, of an invertible elliptic operator `A : Γ(E) → Γ(E)` of order `m` is classical of
order `k m`
(`TauCeti.IsSectionClassicalElliptic.coe_zpow_mem_sectionClassicalPseudodifferentialOperators`).
This is the bundle form of
`TauCeti.IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id` for operators
on functions.

Conversely, when `E` and `F` have the same rank, an operator with a left inverse of order `-m` is
elliptic (`mem_sectionClassicalPseudodifferentialOperators_neg_iff_isSectionClassicalElliptic`, in
the namespace `TauCeti`). The equal rank is needed: the inclusion `u ↦ (u, 0)` of `Γ(E)` into
`Γ(E ⊕ E)` has order `0` and has the projection onto the first factor as a left inverse of order
`0`, but its principal symbol is not surjective.

## The argument

Let `Q₀` be a parametrix of `P`, so that `R = 1 - P Q₀` has order `-∞`, and let `Q` be a linear map
for which `Q P - 1` has order `-∞`. Then `Q (1 - R) = Q P Q₀ = Q₀ + (Q P - 1) Q₀` is classical of
order `-m`. As `Q` is a mere linear map, `Q R` cannot be
handled through the calculus. Instead, `1 - R` is inverted on the right modulo finite rank, by an
operator `1 + S` with `S` of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_sub_comp_comp_mem`), so that

`Q = Q (1 - R) (1 + S) + (Q - Q (1 - R) (1 + S)) = Q P Q₀ + Q P Q₀ S + (Q - Q (1 - R) (1 + S))`,

where the last term is `Q` applied to an operator of finite rank with smooth kernel, and so has
order `-∞` whatever `Q` is.

To invert `1 - R`, finitely many cut-off frame coefficients `αₖ` and cut-off frame sections `sₖ`
of `F` expand every section, `h = ∑ₖ αₖ(h) sₖ`
(`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`). The matrix
`Aₖₗ = αₖ ∘ R ∘ (· sₗ)` of `R` in this frame consists of scalar operators of order `-∞`, its
entries (`TauCeti.sectionEntry`). Such a matrix is invertible modulo finite rank,
`(1 - A) (1 + S) = 1 - F (1 + S)` with the entries of `S` of order `-∞` and `F` of finite rank
(`TauCeti.exists_add_sum_sub_sum_eq_sub_sum_sum_integral_smul`): the Stone–Weierstrass theorem
splits the kernels of the `Aₖₗ` into finite sums of products and small remainders, whose matrix is
inverted by its Neumann series. Then `S' = ∑ₖ ∑ₗ (Sₖₗ ∘ αₗ) sₖ` has order `-∞`, and
`(1 - R) (1 + S') = 1 - F'`, where `F' h = ∑ (∫ g wₗ(h) dμ) f sₖ` for
`wₗ = αₗ + ∑ⱼ Sₗⱼ ∘ αⱼ`. Applied to `Q`, the finite-rank part `Q F'` is a sum of operators
`h ↦ (∫ g wₗ(h) dμ) Q (f sₖ)`. Each is a scalar operator of order `-∞` read through cut-off frame
coefficients and tensored with the smooth section `Q (f sₖ)`, so it has order `-∞`
(`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators`).

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_sub_comp_comp_mem`: for
  an operator `R : Γ(F) → Γ(F)` of order `-∞`, there is an operator `S` of order `-∞` such that
  `Q - Q (1 - R) (1 + S)` has order `-∞` for every linear map `Q` out of `Γ(F)`.
* `mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: a linear map which is a left inverse, modulo order `-∞`, of
  an elliptic operator of order `m` is classical of order `-m`. The case of an exact left inverse is
  `mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id`. Such a linear map is also a
  right inverse modulo order `-∞`
  (`comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators_of_comp_sub_id_mem`).
* `sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_eq_id`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: its principal symbol is the two-sided inverse of `σ_m(P)`.
  This too holds for left inverses modulo order `-∞`
  (`sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_sub_id_mem`).
* `mem_sectionClassicalPseudodifferentialOperators_neg_iff_isSectionClassicalElliptic`: between
  bundles of equal rank, an operator with a left inverse has a left inverse of order `-m` exactly
  when it is elliptic.
* `TauCeti.IsSectionClassicalElliptic.coe_zpow_mem_sectionClassicalPseudodifferentialOperators`:
  the integer powers of an invertible elliptic operator of order `m` on `Γ(E)` have order `k m`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  §8 (the inverse of an invertible elliptic operator on a compact manifold is pseudodifferential).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (operators of
  order `-∞` and their kernels, and operators between vector bundles).
* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, §§66–67 (Neumann series of
  integral equations with small kernels).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-! ### Inverting `1 - R` modulo finite rank -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- The algebra behind
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_sub_comp_comp_mem`. Let
`h = ∑ₖ αₖ(h) sₖ` for every section `h`, and let the matrix `Aₖₗ = αₖ ∘ R ∘ (· sₗ)` satisfy
`(1 - A) (1 + S) = 1 - F (1 + S)` with `F k l v = ∑ᵢ (∫ g k l i v dμ) f k l i`. Then
`S' = ∑ₖ ∑ₗ (S k l ∘ αₗ) sₖ` satisfies `(1 - R) (1 + S') u = u - ∑ₖ ∑ₗ F k l (w l) sₖ`, where
`w l = αₗ(u) + ∑ⱼ S l j (αⱼ(u))`. -/
private theorem add_sum_sub_add_sum_eq_sub_sum [MeasurableSpace M] {μ : Measure M} {κ : Type*}
    [Fintype κ]
    {α : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hαs : ∀ h, ∑ k, α k h • s k = h)
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {S : κ → κ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r : κ → κ → ℕ}
    {f g : ∀ k l, Fin (r k l) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hSA : ∀ (h : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) k,
      (h k + ∑ l, S k l (h l)) - ∑ l, α k (R ((h l + ∑ j, S l j (h j)) • s l)) =
        h k - ∑ l, ∑ i, (∫ y, g k l i y * (h l + ∑ j, S l j (h j)) y ∂μ) • f k l i)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (u + ∑ k, ∑ l, S k l (α l u) • s k) - R (u + ∑ k, ∑ l, S k l (α l u) • s k) =
      u - ∑ k, ∑ l, ∑ i,
        (∫ y, g k l i y * (α l u + ∑ j, S l j (α j u)) y ∂μ) • (f k l i • s k) := by
  have hπw : u + ∑ k, ∑ l, S k l (α l u) • s k =
      ∑ k, (α k u + ∑ l, S k l (α l u)) • s k := by
    simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, hαs]
  -- `∑ₖ (∑ₗ Aₖₗ (w l)) sₖ = R (∑ₗ w l sₗ)`, by the expansion of each `R (w l sₗ)`.
  have hAπ : ∑ k, ∑ l, α k (R ((α l u + ∑ j, S l j (α j u)) • s l)) • s k =
      R (∑ k, (α k u + ∑ l, S k l (α l u)) • s k) := by
    rw [Finset.sum_comm]
    simp only [hαs, map_sum]
  rw [hπw, ← hAπ, ← Finset.sum_sub_distrib]
  conv_rhs => enter [1]; rw [← hαs u]
  simp only [← Finset.sum_smul, ← sub_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hSA (fun j ↦ α j u) k, sub_smul, Finset.sum_smul]
  simp only [Finset.sum_smul, smul_assoc]

omit [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The finite-rank step of
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_sub_comp_comp_mem`, for a
frame `h = ∑ₖ αₖ(h) sₖ` of `F` along which scalar operators of order `-∞` give operators of order
`-∞` between bundles, and a right inverse `1 + S` of `1 - A` modulo finite rank, where
`Aₖₗ = αₖ ∘ R ∘ (· sₗ)`. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_of_sum_smul_eq
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {κ : Type*} [Fintype κ]
    {α : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hαs : ∀ h, ∑ k, α k h • s k = h)
    (hαF : ∀ T ∈ smoothingPseudodifferentialOperators, ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      l, (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ T ∘ₗ α l ∈
        sectionSmoothingPseudodifferentialOperators)
    (hαE : ∀ T ∈ smoothingPseudodifferentialOperators, ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      l, (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ T ∘ₗ α l ∈
        sectionSmoothingPseudodifferentialOperators)
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {S : κ → κ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r : κ → κ → ℕ}
    {f g : ∀ k l, Fin (r k l) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hS : ∀ k l, S k l ∈ smoothingPseudodifferentialOperators)
    (hSA : ∀ (h : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) k,
      (h k + ∑ l, S k l (h l)) - ∑ l, α k (R ((h l + ∑ j, S l j (h j)) • s l)) =
        h k - ∑ l, ∑ i, (∫ y, g k l i y * (h l + ∑ j, S l j (h j)) y ∂μ) • f k l i) :
    ∃ S' ∈ sectionSmoothingPseudodifferentialOperators (V := W) (E := F) (W := W) (F := F),
      ∀ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        Q - Q ∘ₗ (LinearMap.id - R) ∘ₗ (LinearMap.id + S') ∈
          sectionSmoothingPseudodifferentialOperators := by
  -- The rank-one operators `v ↦ (∫ gᵢ v dμ) • 1` have order `-∞`.
  let B (k l i) := smoothKernelOperator μ (K := fun p ↦ g k l i p.2)
    ((g k l i).contMDiff.comp contMDiff_snd) (.of_compactSpace _)
  have hB (k l i) : B k l i ∈ smoothingPseudodifferentialOperators :=
    smoothKernelOperator_mem_smoothingPseudodifferentialOperators
      (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) _ _
  -- So `S' = ∑ₖ ∑ₗ (S k l ∘ α l) • s k` works: `Q - Q (1 - R) (1 + S')` is the sum over `k, l, i`
  -- of the operators `u ↦ (∫ g k l i (w l u) dμ) • Q (f k l i • s k)`, where
  -- `w l = α l + ∑ⱼ S l j ∘ α j`.
  let w (l) := α l + ∑ j, S l j ∘ₗ α j
  refine ⟨∑ k, ∑ l, (LinearMap.toSpanSingleton _ _ (s k)).restrictScalars ℂ ∘ₗ S k l ∘ₗ α l,
    Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ hαF _ (hS k l) _ _, fun Q ↦ ?_⟩
  have hQ : Q - Q ∘ₗ (LinearMap.id - R) ∘ₗ (LinearMap.id +
      ∑ k, ∑ l, (LinearMap.toSpanSingleton _ _ (s k)).restrictScalars ℂ ∘ₗ S k l ∘ₗ α l) =
      ∑ k, ∑ l, ∑ i,
        (LinearMap.toSpanSingleton _ _ (Q (f k l i • s k))).restrictScalars ℂ ∘ₗ B k l i ∘ₗ
          w l := by
    refine LinearMap.ext fun u ↦ ?_
    have h := add_sum_sub_add_sum_eq_sub_sum hαs hSA u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply] at h ⊢
    rw [h, map_sub, sub_sub_cancel]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    -- `B v` is the constant function `∫ g v dμ`.
    have hBw (x : M) : B k l i (w l u) x =
        ∫ y, g k l i y * (α l u + ∑ j, S l j (α j u)) y ∂μ := by
      simp only [B, smoothKernelOperator_apply, w, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.comp_apply]
    ext x
    simp [hBw]
  rw [hQ]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ Submodule.sum_mem _
    fun i _ ↦ ?_
  have hw : (LinearMap.toSpanSingleton _ _ (Q (f k l i • s k))).restrictScalars ℂ ∘ₗ B k l i ∘ₗ
      w l = (LinearMap.toSpanSingleton _ _ (Q (f k l i • s k))).restrictScalars ℂ ∘ₗ B k l i ∘ₗ
        α l + ∑ j, (LinearMap.toSpanSingleton _ _ (Q (f k l i • s k))).restrictScalars ℂ ∘ₗ
          (B k l i ∘ₗ S l j) ∘ₗ α j :=
    LinearMap.ext fun u ↦ by simp [w, LinearMap.sum_apply, add_smul, Finset.sum_smul]
  rw [hw]
  exact add_mem (hαE _ (hB k l i) _ _) (Submodule.sum_mem _ fun j _ ↦ hαE _
    (comp_mem_smoothingPseudodifferentialOperators_of_left (hB k l i)
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators 0 (hS l j)))
    _ _)

omit [FiniteDimensional ℂ V] in
/-- **`1 - R` is invertible modulo finite rank.** On a compact manifold of positive dimension, let
`R : Γ(F) → Γ(F)` be an operator of order `-∞` on a bundle of finite rank. There is an operator
`S : Γ(F) → Γ(F)` of order `-∞` such that `Q - Q (1 - R) (1 + S)` has order `-∞` for every linear
map `Q : Γ(F) → Γ(E)`, continuous or not. The reason is that `(1 - R) (1 + S) = 1 - F'` for an
operator `F'` of finite rank with smooth kernel, so that `Q - Q (1 - R) (1 + S) = Q F'`; this
identity is used in the proof but is not part of the statement. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_forall_sub_comp_comp_mem
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hR : R ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ S ∈ sectionSmoothingPseudodifferentialOperators (V := W) (E := F) (W := W) (F := F),
      ∀ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        Q - Q ∘ₗ (LinearMap.id - R) ∘ₗ (LinearMap.id + S) ∈
          sectionSmoothingPseudodifferentialOperators := by
  -- Finitely many cut-off frame coefficients `α k` and sections `s k` of `F` with
  -- `h = ∑ₖ α k h • s k`.
  set b := Module.finBasis ℂ W
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hexp⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) b
  let α (k : ι × Fin (Module.finrank ℂ W)) := (trivializationAt W F (c k.1)).cutoffFrameCoeff
    (ρ k.1) (hρ k.1) (b.coord k.2).toContinuousLinearMap
  let s (k : ι × Fin (Module.finrank ℂ W)) :=
    (trivializationAt W F (c k.1)).cutoffFrameSection (ψ k.1) (hψ k.1) (b k.2)
  have hαs (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) : ∑ k, α k h • s k = h := by
    ext x
    rw [← hexp h x (mem_univ x), Fintype.sum_prod_type]
  -- The entries `α k ∘ R ∘ (· • s l)` of `R` in this frame have order `-∞`, so for a measure `μ`
  -- with a smooth positive density, `1 - A` has a right inverse `1 + S` modulo finite rank.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  obtain ⟨S, r, f, g, hS, hSA⟩ := exists_add_sum_sub_sum_eq_sub_sum_sum_integral_smul hμ
    (A := fun (k l : ι × Fin (Module.finrank ℂ W)) ↦ sectionEntry (trivializationAt W F (c l.1))
      (ψ l.1) (hψ l.1) (b l.2) (trivializationAt W F (c k.1)) (ρ k.1) (hρ k.1)
      (b.coord k.2).toContinuousLinearMap R)
    fun k l ↦
      (mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 hR).2 _ _ _ _ _ _ _ _
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_of_sum_smul_eq hμ hαs
    (fun T hT σ l ↦
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators
        hT _ _ _ _ σ)
    (fun T hT σ l ↦
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators
        hT _ _ _ _ σ)
    hS (by simpa only [sectionEntry_apply_eq_cutoffFrameCoeff] using hSA)

/-! ### Left inverses of elliptic operators -/

/-- **Left inverses modulo order `-∞` are pseudodifferential.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
between bundles of finite rank. Every linear map `Q : Γ(F) → Γ(E)` for which `Q ∘ P - 1` has order
`-∞` is a classical pseudodifferential operator of order `-m`. No continuity of `Q` is assumed. -/
theorem
    IsSectionClassicalElliptic.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators) :
    Q ∈ sectionClassicalPseudodifferentialOperators (-m) := by
  -- A parametrix `Q₀`, with `R = 1 - P Q₀` of order `-∞`, so that
  -- `Q (1 - R) = Q P Q₀ = Q₀ + (Q P - 1) Q₀`.
  obtain ⟨Q₀, hQ₀, hPQ₀, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  obtain ⟨S, hS, hQS⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_forall_sub_comp_comp_mem (V := V)
      (E := E) (R := LinearMap.id - P ∘ₗ Q₀) (by simpa using neg_mem hPQ₀)
  have hQ₁ : Q ∘ₗ P ∘ₗ Q₀ ∈ sectionClassicalPseudodifferentialOperators (-m) := by
    rw [show Q ∘ₗ P ∘ₗ Q₀ = Q₀ + (Q ∘ₗ P - LinearMap.id) ∘ₗ Q₀ by ext u : 1; simp]
    exact add_mem hQ₀
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
        (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left hQP hQ₀))
  -- Then `Q = Q P Q₀ + Q P Q₀ S + (Q - Q (1 - R) (1 + S))`.
  have hQ : Q = Q ∘ₗ P ∘ₗ Q₀ + (Q ∘ₗ P ∘ₗ Q₀) ∘ₗ S +
      (Q - Q ∘ₗ (LinearMap.id - (LinearMap.id - P ∘ₗ Q₀)) ∘ₗ (LinearMap.id + S)) := by
    ext u : 1
    simp
  rw [hQ]
  exact add_mem (add_mem hQ₁
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
      (comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hQ₁ hS)))
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
      (hQS Q))

/-- **Left inverses of elliptic operators between bundles are pseudodifferential.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m` between bundles of finite rank. Every left inverse `Q` of `P`,
`Q ∘ P = 1`, is a classical pseudodifferential operator of order `-m`. No continuity of `Q` is
assumed. -/
theorem IsSectionClassicalElliptic.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (hQP : Q ∘ₗ P = LinearMap.id) :
    Q ∈ sectionClassicalPseudodifferentialOperators (-m) :=
  hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem hP (by simp [hQP])

namespace IsSectionClassicalElliptic

/-- **A left inverse modulo order `-∞` is a right inverse modulo order `-∞`.** On a compact manifold
of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator.
If `Q ∘ P - 1` has order `-∞` for a linear map `Q : Γ(F) → Γ(E)`, continuous or not, then so has
`P ∘ Q - 1`. -/
theorem comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators_of_comp_sub_id_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ Q - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators := by
  obtain ⟨R, hR, hPR, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  exact comp_left_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem hP hQP) hR hQP hPR hP

/-- **The principal symbol of a left inverse modulo order `-∞`.** Under the hypotheses of
`mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem`, in the same namespace,
the principal symbol `σ_{-m}(Q)(x, ξ) : F_x → E_x` is the inverse of `σ_m(P)(x, ξ)` at every
nonzero covector `ξ`: their composites in both orders are the identity. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_sub_id_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol (-m) Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ =
        LinearMap.id ∧
      sectionClassicalPrincipalSymbol m P x ξ ∘ₗ sectionClassicalPrincipalSymbol (-m) Q x ξ =
        LinearMap.id := by
  have hl := sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem
    (hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem hP hQP) hP
    (neg_add_cancel m)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
      hQP) x hξ
  -- `σ_m(P)(x, ξ)` is bijective, so its left inverse is also a right inverse.
  refine ⟨hl, LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x)
    ξ hξ).2 v
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (sectionClassicalPrincipalSymbol (-m) Q x ξ),
    hl, LinearMap.id_apply, LinearMap.id_apply]

/-- **The principal symbol of a left inverse.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id`,
the principal symbol `σ_{-m}(Q)(x, ξ) : F_x → E_x` of the left inverse is the inverse of
`σ_m(P)(x, ξ)` at every nonzero covector `ξ`: their composites in both orders are the identity. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_eq_id
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (hQP : Q ∘ₗ P = LinearMap.id) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol (-m) Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ =
        LinearMap.id ∧
      sectionClassicalPrincipalSymbol m P x ξ ∘ₗ sectionClassicalPrincipalSymbol (-m) Q x ξ =
        LinearMap.id :=
  hPe.sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_sub_id_mem hP
    (by simp [hQP]) x hξ

end IsSectionClassicalElliptic

/-- **Ellipticity is necessary.** On a compact manifold of positive dimension, let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` between bundles of the
same finite rank, with a left inverse `Q`. Then `Q` is a classical pseudodifferential operator of
order `-m` exactly when `P` is elliptic. Without equal ranks this fails: the inclusion of `Γ(E)` in
`Γ(E ⊕ E)` has a left inverse of order `0` without being elliptic. -/
theorem mem_sectionClassicalPseudodifferentialOperators_neg_iff_isSectionClassicalElliptic
    (hVW : Module.finrank ℂ V = Module.finrank ℂ W)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQP : Q ∘ₗ P = LinearMap.id) :
    Q ∈ sectionClassicalPseudodifferentialOperators (-m) ↔ IsSectionClassicalElliptic m P := by
  refine ⟨fun hQ ↦ isSectionClassicalElliptic_iff.2 fun x ↦
      isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_,
    fun hPe ↦ hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id hP hQP⟩
  -- `σ_{-m}(Q)(x, ξ) ∘ σ_m(P)(x, ξ) = 1`, so `σ_m(P)(x, ξ) : E_x → F_x` is injective, hence
  -- bijective since the fibres have the same dimension.
  have hl := sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem hQ hP
    (neg_add_cancel m) (by simp [hQP]) x hξ
  have hinj : Function.Injective (sectionClassicalPrincipalSymbol m P x ξ) :=
    Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun hl u
  let eE := (trivializationAt V E x).linearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt V E x)
  let eF := (trivializationAt W F x).linearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt W F x)
  have : FiniteDimensional ℂ (E x) := eE.symm.finiteDimensional
  have : FiniteDimensional ℂ (F x) := eF.symm.finiteDimensional
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [eE.finrank_eq, eF.finrank_eq, hVW])).1 hinj⟩

/-- **Integer powers of an invertible elliptic operator.** On a compact manifold of positive
dimension, let `A : Γ(E) → Γ(E)` be an invertible linear map which is an elliptic classical
pseudodifferential operator of order `m`. Then every integer power `A^k`, `k ∈ ℤ`, is a classical
pseudodifferential operator of order `k m`; in particular `A⁻¹` has order `-m`. -/
theorem IsSectionClassicalElliptic.coe_zpow_mem_sectionClassicalPseudodifferentialOperators
    {A : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ}
    (hA : (A : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators m)
    (hAe : IsSectionClassicalElliptic m (A : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯))
    (k : ℤ) :
    ((A ^ k : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ) :
      Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionClassicalPseudodifferentialOperators (k * m) := by
  have hinv : ((A⁻¹ : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ) :
      Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionClassicalPseudodifferentialOperators (-m) :=
    hAe.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id hA (by
      rw [← Module.End.mul_eq_comp, Units.inv_mul, Module.End.one_eq_id])
  cases k with
  | ofNat j => simpa using pow_mem_sectionClassicalPseudodifferentialOperators hA j
  | negSucc j =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    convert pow_mem_sectionClassicalPseudodifferentialOperators hinv (j + 1) using 2
    push_cast
    ring

end TauCeti
