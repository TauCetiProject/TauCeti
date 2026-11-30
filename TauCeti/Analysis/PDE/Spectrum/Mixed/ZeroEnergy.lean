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
`Γ` (`TauCeti.PDE.mixedEigenvalue_laplacian_nonneg`): every constant admissible in the min–max
is nonnegative (`TauCeti.PDE.nonneg_of_mem_mixedEigenvalue_laplacian_set`).

Functions of `H¹_Γ(Ω)` with vanishing weak gradient have zero energy. If they span a space of
values of dimension at least `k + 1`, that space is admissible with the constant `0`, so
`λ₀(Γ) = ⋯ = λₖ(Γ) = 0` (`TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`). On a
nonempty bounded `Ω` with `Γ = ∅` the constants are such functions, so `λ₀(∅) = 0`
(`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`). When the zero-gradient functions of
`H¹_Γ(Ω)` have values spanning at least two dimensions, `λ₀(Γ) = λ₁(Γ) = 0`, as on
`(0, 1) ∪ (2, 3)` with `Γ = ∅` (`Examples/Analysis/PDE/Neumann/TwoIntervals.lean`). No Rellich
property is used; only `λ₀(∅) = 0` needs `Ω` to be bounded and nonempty.

## Main declarations

* `TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`: `λₖ(Γ) = 0` when the functions of
  some subspace of `H¹_Γ(Ω)` have vanishing gradient and values spanning at least `k + 1`
  dimensions.
* `TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`: `λ₀(∅) = 0` on a nonempty bounded `Ω`.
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

/-- **The least mixed eigenvalue of `-Δ` with `Γ = ∅` is `0`** (the Neumann eigenvalue where
`H¹_∅(Ω) = H¹(Ω)`). On a nonempty bounded open set, `λ₀(∅) = 0`, with no Rellich property: the
line of the constants is admissible with the constant `0`. -/
theorem mixedEigenvalue_laplacian_empty_zero
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    mixedEigenvalue mu Omega ∅ (fun _ ↦ 1) 0 0 0 = 0 := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let one : W1pVanishingOn mu Omega 2 ∅ :=
    ⟨W1p.const 1, W1p.const_mem_w1pVanishingOnSubmodule_empty (mu := mu) ENNReal.ofNat_ne_top hb 1⟩
  refine mixedEigenvalue_laplacian_eq_zero_of_le_finrank (ℝ ∙ one) (fun v hv ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [one, W1p.gradient_const]
  · rw [Submodule.map_span, Set.image_singleton, finrank_span_singleton (by
      simpa [one] using W1p.value_const_ne_zero (mu := mu) (p := 2) hOmega one_ne_zero)]

end PDE

end TauCeti
