/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Ultrametric contractions from finite matrix-weighted translations

Given a finite family of translations `tr : α → G → G` and coefficient matrices
`A : α → Matrix ι ι k` over an ultrametric normed field `k`, the matrix-weighted translation
operator `(matrixTranslateOp s tr A φ) (g, i) = ∑ u ∈ s, ∑ b, A u i b * φ (tr u g, b)` can be
rescaled by a nonzero scalar `a` (equal to `-1` whenever every `A u = 1`) and any integer `c : ℤ`
so that `c • a • matrixTranslateOp s tr A` does not increase uniform norms. We also establish the
intertwining eigenvector identity for matrix-valued models and the preservation of uniform closures
of spans under uniformly bounded linear maps.

## Main definitions and results

* `TauCeti.matrixTranslateOp`: the finite matrix-weighted translation endomorphism on `G × ι → k`.
* `TauCeti.exists_ultrametric_contraction_matrixTranslateOp`: constructs the normalizing scalar
  `a ≠ 0` (`a = -1` when every `A u = 1`) making `c • a • matrixTranslateOp s tr A` a sup-norm
  contraction that scales eigenvectors by `a * (c * μ)`.
* `TauCeti.matrixTranslateOp_eq_smul_of_intertwine`: proves `matrixTranslateOp s tr A F = μ • F`
  for a twisted model `F (g, i) = (M *ᵥ (ρ g *ᵥ f g)) i` when `M` intertwines `A` with `ρ`.
* `TauCeti.exists_mem_span_norm_sub_le_of_bound`: a uniformly bounded linear map sending `S` into
  `span k D` carries uniform limits from `span k S` to uniform limits from `span k D`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/WeightCongruence.lean` (`New.GaloisRep.exists_padicModel_hecke_contraction`
and `New.map_mem_uniformClosure_of_bound`).
-/

public section

namespace TauCeti

open Matrix Finset

/-- The `k`-linear endomorphism on `G × ι → k` summing matrix-weighted translates
`(g, i) ↦ ∑ u ∈ s, ∑ b, A u i b * φ (tr u g, b)`. -/
noncomputable def matrixTranslateOp {k G ι α : Type*} [CommSemiring k] [Fintype ι]
    (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k) : Module.End k (G × ι → k) :=
  ∑ u ∈ s, LinearMap.pi fun z : G × ι ↦ ∑ b : ι, A u z.snd b • LinearMap.proj (tr u z.fst, b)

/-- Pointwise evaluation of `matrixTranslateOp`. -/
@[simp]
theorem matrixTranslateOp_apply {k G ι α : Type*} [CommSemiring k] [Fintype ι]
    (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k) (φ : G × ι → k) (z : G × ι) :
    matrixTranslateOp s tr A φ z = ∑ u ∈ s, ∑ b : ι, A u z.snd b * φ (tr u z.fst, b) := by
  simp only [matrixTranslateOp, LinearMap.sum_apply, Finset.sum_apply, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- **Ultrametric contraction normalization.** Over an ultrametric normed field `k`, for any finite
index set `α`, finite matrix index `ι`, translations `tr`, matrices `A`, and integer `c`, there is
`a ≠ 0` (with `a = -1` whenever every `A u = 1`) such that `T = c • a • matrixTranslateOp s tr A`
does not increase uniform norms and scales any `μ`-eigenvector of `matrixTranslateOp s tr A` by
`a * (c * μ)`. -/
theorem exists_ultrametric_contraction_matrixTranslateOp {k G ι α : Type*} [NormedField k]
    [IsUltrametricDist k] [Finite α] [Fintype ι] [DecidableEq ι] (s : Finset α) (tr : α → G → G)
    (A : α → Matrix ι ι k) (c : ℤ) :
    ∃ a : k, a ≠ 0 ∧ ((∀ u : α, A u = 1) → a = -1) ∧
      (∀ (φ : G × ι → k) (r : ℝ), (∀ z : G × ι, ‖φ z‖ ≤ r) →
        ∀ z : G × ι, ‖(c • a • matrixTranslateOp s tr A) φ z‖ ≤ r) ∧
      (∀ (F : G × ι → k) (μ : k), matrixTranslateOp s tr A F = μ • F →
        (c • a • matrixTranslateOp s tr A) F = (a * (c * μ)) • F) := by
  let Y : Option (α × ι × ι) → k := Option.elim' 1 fun (u, i, b) ↦ A u i b
  obtain ⟨y, hmax⟩ : ∃ y, ∀ y', ‖Y y'‖ ≤ ‖Y y‖ := Finite.exists_max fun y ↦ ‖Y y‖
  have hpos : 0 < ‖Y y‖ := by
    have h1 : (0 : ℝ) < ‖(1 : k)‖ := by simp only [norm_one, zero_lt_one]
    exact h1.trans_le (hmax none)
  have hYne : Y y ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨-(Y y)⁻¹, neg_ne_zero.mpr (inv_ne_zero hYne), fun h1 ↦ ?_, fun φ r hφ z ↦ ?_,
    fun F μ hF ↦ ?_⟩
  · cases y with
    | none => simp only [Y, Option.elim'_none, inv_one]
    | some p =>
      rcases p with ⟨u, i, b⟩
      by_cases hib : i = b
      · simp only [Y, Option.elim'_some, h1 u, hib, Matrix.one_apply_eq, inv_one]
      · exfalso
        have hzero : Y (some (u, i, b)) = 0 := by
          simp only [Y, Option.elim'_some, h1 u, Matrix.one_apply_ne hib]
        exact hYne hzero
  · have hsum : ‖matrixTranslateOp s tr A φ z‖ ≤ ‖Y y‖ * r := by
      have hr : 0 ≤ ‖Y y‖ * r := mul_nonneg hpos.le ((norm_nonneg _).trans (hφ z))
      rw [matrixTranslateOp_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun u _ ↦ ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun b _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (hmax (some (u, z.snd, b))) (hφ _) (norm_nonneg _) hpos.le
    have hneg : ‖(-(Y y)⁻¹ • matrixTranslateOp s tr A) φ z‖ ≤ r := by
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, norm_inv]
      exact (inv_mul_le_iff₀ hpos).mpr hsum
    exact (IsUltrametricDist.norm_zsmul_le _ c).trans hneg
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hF, mul_smul, mul_smul, Int.cast_smul_eq_zsmul]
    exact smul_comm _ _ _

/-- **Intertwining eigenvector identity.** If `A u * M * ρ (tr u g) = M * ρ g` for all `u ∈ s` and
`g : G`, and `∑ u ∈ s, f (tr u g) = μ • f g`, then the twisted model
`F (g, i) = (M *ᵥ (ρ g *ᵥ f g)) i` is a `μ`-eigenvector of `matrixTranslateOp s tr A`. -/
theorem matrixTranslateOp_eq_smul_of_intertwine {k G ι ι' α : Type*} [CommSemiring k]
    [Fintype ι] [Fintype ι'] (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k)
    (M : Matrix ι ι' k) (ρ : G → Matrix ι' ι' k) (f : G → ι' → k) (μ : k)
    (hM : ∀ u ∈ s, ∀ g : G, A u * M * ρ (tr u g) = M * ρ g)
    (hf : ∀ g : G, ∑ u ∈ s, f (tr u g) = μ • f g) :
    matrixTranslateOp s tr A (fun z : G × ι ↦ (M *ᵥ (ρ z.fst *ᵥ f z.fst)) z.snd) =
      μ • fun z : G × ι ↦ (M *ᵥ (ρ z.fst *ᵥ f z.fst)) z.snd := by
  ext ⟨g, i⟩
  rw [matrixTranslateOp_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ u ∈ s, ∑ b : ι, A u i b * (M *ᵥ (ρ (tr u g) *ᵥ f (tr u g))) b =
      (M *ᵥ (ρ g *ᵥ f (tr u g))) i := fun u hu ↦ by
    have hmul : (A u *ᵥ (M *ᵥ (ρ (tr u g) *ᵥ f (tr u g)))) i = (M *ᵥ (ρ g *ᵥ f (tr u g))) i := by
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, hM u hu g]
    exact hmul
  rw [sum_congr rfl hterm, ← Finset.sum_apply, ← mulVec_sum, ← mulVec_sum, hf g,
    mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- A uniformly bounded linear map sending `S` into `Submodule.span k D` carries uniform limits
from `Submodule.span k S` to uniform limits from `Submodule.span k D`. -/
theorem exists_mem_span_norm_sub_le_of_bound {X Y k : Type*} [NormedField k] {S : Set (X → k)}
    {D : Set (Y → k)} (L : (X → k) →ₗ[k] Y → k) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (φ : X → k) (δ : ℝ), 0 < δ → (∀ x : X, ‖φ x‖ ≤ δ) → ∀ y : Y, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ Submodule.span k D) {φ : X → k}
    (hφ : ∀ ε > 0, ∃ g ∈ Submodule.span k S, ∀ x : X, ‖φ x - g x‖ ≤ ε) :
    ∀ ε > 0, ∃ g ∈ Submodule.span k D, ∀ y : Y, ‖L φ y - g y‖ ≤ ε := by
  intro ε hε
  obtain ⟨ψ, hψ, hnear⟩ := hφ (ε / C) (div_pos hε hC)
  refine ⟨L ψ, (Submodule.map_span_le (f := L) (s := S) (N := Submodule.span k D)).mpr hS
    ⟨ψ, hψ, rfl⟩, fun y ↦ ?_⟩
  have hsub : L φ y - L ψ y = L (φ - ψ) y := by simp only [map_sub, Pi.sub_apply]
  rw [hsub]
  exact (hbound (φ - ψ) (ε / C) (div_pos hε hC) hnear y).trans_eq (mul_div_cancel₀ ε hC.ne')

end TauCeti
