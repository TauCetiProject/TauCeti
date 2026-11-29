/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax

/-!
# Zero mixed eigenvalues of the Laplacian

For the Laplacian `-Δ` with energy `a(u, v) = ⟪∇u, ∇v⟫_{L²(Ω)}`, the min–max values
`λₖ(Γ) = TauCeti.PDE.mixedEigenvalue mu Ω Γ 1 0 0 k` are nonnegative with no hypothesis on `Ω` or
`Γ` (`TauCeti.PDE.zero_le_mixedEigenvalue_laplacian`): every constant admissible in the min–max
satisfies `0 ≤ a(v, v) ≤ C ‖v‖²` for some `v` with nonzero value, and an empty infimum is `0`.

Functions of `H¹_Γ(Ω)` with vanishing weak gradient have zero energy. If they span a space of
values of dimension at least `k + 1`, that space is admissible with the constant `0`, so
`λ₀(Γ) = ⋯ = λₖ(Γ) = 0` (`TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`). On a
disconnected domain this makes `0` a multiple eigenvalue: on `(0, 1) ∪ (2, 3)` with `Γ = ∅` both
`λ₀` and `λ₁` vanish (`Examples/Analysis/PDE/Neumann/TwoIntervals.lean`). No Rellich property is
used, so these statements hold on every open set.

## Main declarations

* `TauCeti.PDE.zero_le_mixedEigenvalue_laplacian`: `0 ≤ λₖ(Γ)` for `-Δ`, unconditionally.
* `TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`: `λₖ(Γ) = 0` when the functions of
  some subspace of `H¹_Γ(Ω)` have vanishing gradient and values spanning at least `k + 1`
  dimensions.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

/-- Every constant `C` admissible in the min–max of `-Δ` is nonnegative: an admissible subspace
contains a function `v` with nonzero value, and `0 ≤ ‖∇v‖² ≤ C ‖v‖²`. -/
theorem nonneg_of_mem_mixedEigenvalue_laplacian_set {k : ℕ} {C : ℝ}
    (hC : ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2) :
    0 ≤ C := by
  obtain ⟨W, hW, hCW⟩ := hC
  have hne : W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
      (Γ := Γ)).toLinearMap ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hW
    omega
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (by simpa [W1pVanishingOn.valueL_apply] using hv0)) 2
  have h := hCW v hv
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at h
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) hpos

/-- **The min–max values of `-Δ` are nonnegative**, for every open set `Ω`, every `Γ` and every
`k`, with no Rellich property: every admissible constant is nonnegative
(`TauCeti.PDE.nonneg_of_mem_mixedEigenvalue_laplacian_set`), and an empty infimum is `0`. -/
theorem zero_le_mixedEigenvalue_laplacian (k : ℕ) :
    0 ≤ mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k := by
  rw [mixedEigenvalue_def]
  exact Real.sInf_nonneg fun _ hC ↦ nonneg_of_mem_mixedEigenvalue_laplacian_set hC

/-- **Zero mixed eigenvalues of `-Δ` from functions of vanishing gradient.** If the functions of a
subspace `W` of `H¹_Γ(Ω)` have vanishing weak gradient and their values span a subspace of `L²(Ω)`
of dimension at least `k + 1`, then `λₖ(Γ) = 0`: `W` is admissible with the constant `0`. -/
theorem mixedEigenvalue_laplacian_eq_zero_of_le_finrank {k : ℕ}
    (W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ))
    (hW : ∀ v ∈ W, W1p.gradient (v : W1p mu Omega 2) = 0)
    (hk : k + 1 ≤ Module.finrank ℝ
      (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap)) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = 0 := by
  rw [mixedEigenvalue_def]
  refine IsLeast.csInf_eq ⟨⟨W, hk, fun v hv ↦ ?_⟩, fun _ hC ↦
    nonneg_of_mem_mixedEigenvalue_laplacian_set hC⟩
  rw [energyFormH1_one_zero_zero_eq_inner, hW v hv, inner_zero_left, zero_mul]

end PDE

end TauCeti
