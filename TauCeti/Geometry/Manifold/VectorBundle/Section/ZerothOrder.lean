/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Operators of order zero on sections are bounded

Let `V` be a `C^n` Riemannian vector bundle of finite rank over a compact manifold `M`, and `L` a
real-linear operator from the `C^n` sections of `V` to sections of a family of normed spaces. If `L`
commutes with multiplication by `C^n` functions, then `L σ` at `x` depends only on `σ` at `x`, and
`|L σ (x)| ≤ C |σ(x)|` with a constant `C` independent of `σ` and `x`, as soon as every single `L σ`
is bounded (`ContMDiffSection.exists_forall_norm_apply_le_of_map_smul`).

The proof expands `σ = ∑ᵢ ⟪Xᵢ, σ⟫ Xᵢ` in a finite Parseval frame of sections `Xᵢ`
(`IsCompact.exists_sum_inner_smul_apply_eq`), so that `L σ = ∑ᵢ ⟪Xᵢ, σ⟫ L Xᵢ`. No continuity of
`L σ` is needed, and the target need not be a bundle.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- **An operator of order zero on the sections of a bundle over a compact manifold is bounded.**
Let `L` be a real-linear operator from the `C^n` sections of a `C^n` Riemannian vector bundle of
finite rank over a compact manifold to sections of a family of normed spaces that commutes with
multiplication by `C^n` functions. If every `L σ` is a bounded section, then
`‖L σ (x)‖ ≤ C ‖σ (x)‖` for a constant `C` independent of `σ` and `x`. -/
theorem exists_forall_norm_apply_le_of_map_smul {G : M → Type*}
    [∀ x, SeminormedAddCommGroup (G x)] [∀ x, NormedSpace ℝ (G x)]
    (L : Cₛ^n⟮I; F, V⟯ →ₗ[ℝ] ∀ x, G x)
    (hL : ∀ (f : C^n⟮I, M; ℝ⟯) (σ : Cₛ^n⟮I; F, V⟯) x, L (f • σ) x = f x • L σ x)
    (hbdd : ∀ σ, ∃ C, ∀ x, ‖L σ x‖ ≤ C) :
    ∃ C, ∀ (σ : Cₛ^n⟮I; F, V⟯) x, ‖L σ x‖ ≤ C * ‖σ x‖ := by
  obtain ⟨N, X, -, hX⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (n := n) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := n) (F := F) (V := V)
  have hK (i : Fin N) : ∃ K, ∀ x, ‖X i x‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((TauCeti.continuous_norm_bundle F V).comp (X i).contMDiff.continuous).continuousOn
    exact ⟨K, fun x ↦ (le_abs_self _).trans (hK x (mem_univ x))⟩
  choose K hK using hK
  choose C hC using fun i ↦ hbdd (X i)
  refine ⟨∑ i, K i * C i, fun σ x ↦ ?_⟩
  have hσ : σ = ∑ i, innerSection (X i) σ • X i := by
    ext y
    simp only [coe_sum, Finset.sum_apply, smul_apply, innerSection_apply]
    conv_lhs => rw [← hX y (mem_univ y) (σ y)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  have hLσ : L σ x = ∑ i, innerSection (X i) σ x • L (X i) x := by
    conv_lhs => rw [hσ, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hL _ _ _
  rw [hLσ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, innerSection_apply, mul_right_comm]
  refine mul_le_mul ((norm_inner_le_norm _ _).trans ?_) (hC i x) (norm_nonneg _) ?_
  · rw [mul_comm]
    gcongr
    exact hK i x
  · exact mul_nonneg ((norm_nonneg _).trans (hK i x)) (norm_nonneg _)

end ContMDiffSection
