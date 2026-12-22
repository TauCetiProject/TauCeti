/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Integration.WedgePow
public import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# Symplectic volumes of an affine family of cohomology classes

Let `M` be a compact oriented boundaryless manifold of dimension `2 n`, and let `σ_c` be closed
two-forms on `M`, indexed by the points `c` of a set `U ⊆ ℝ^r`, whose de Rham classes vary
affinely:

`[σ_c] = [β] + Σ cᵢ [Fᵢ]` for `c ∈ U`,

for two-forms `β` and `F₁, …, F_r`, in the sense that `σ_c - (β + Σ cᵢ Fᵢ)` is exact. Then the
symplectic volume `∫_M σ_c ^ n / n!` agrees on `U` with a polynomial in `c` of total degree at
most `n`
(`TauCeti.SmoothTwoForm.exists_totalDegree_le_integralTopForm_volumeForm_eq_eval`). The volume
form `σ ^ n / n!` is `TauCeti.SmoothTwoForm.volumeForm`, and the polynomial is the one for the
top power `σ_c ^ n` of the affine class, divided by `n!`
(`TauCeti.SmoothForm.exists_totalDegree_le_integralTopForm_wedgePow_eq_eval_of_sub_mem_exactForms`).

This is the form in which the variation of reduced spaces enters the Duistermaat–Heckman theorem.
Over a chamber `U` of regular values of the moment map of a free Hamiltonian action of an
`r`-dimensional torus on a `2 N`-dimensional manifold, the reduced spaces `M_c` are identified with
a fixed one, of dimension `2 n = 2 (N - r)`, and their symplectic forms satisfy
`[ω_c] = [ω_(c₀)] + ⟨c - c₀, [F]⟩`, with `F` the curvature of the level bundle. Taking
`β = ω_(c₀) - Σ c₀ᵢ Fᵢ`, the theorem shows that the reduced volumes are polynomial in `c` of degree
at most `N - r`.

## Main results

* `TauCeti.SmoothTwoForm.exists_totalDegree_le_integralTopForm_volumeForm_eq_eval`: the symplectic
  volume of a family of closed two-forms with affinely varying classes is polynomial of total degree
  at most half the dimension.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι]

/-- **Polynomial symplectic volumes.** On a compact oriented boundaryless manifold of dimension
`2 n`, let `σ_c` be closed two-forms, indexed by the points `c` of a set `U ⊆ ℝ^ι`, whose de Rham
classes vary affinely: `σ_c - (β + Σ cᵢ Fᵢ)` is exact for `c ∈ U`, that is
`[σ_c] = [β] + Σ cᵢ [Fᵢ]` when `β` and the `Fᵢ` are closed. Then the
symplectic volume `c ↦ ∫_M σ_c ^ n / n!` agrees on `U` with a polynomial of total degree at
most `n`. -/
theorem exists_totalDegree_le_integralTopForm_volumeForm_eq_eval {n : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * n))) {β : SmoothTwoForm I M}
    {F : ι → SmoothTwoForm I M} {U : Set (ι → ℝ)} {σ : (ι → ℝ) → SmoothTwoForm I M}
    (hσ : ∀ c ∈ U, σ c ∈ closedForms I M 2)
    (hσβ : ∀ c ∈ U, σ c - (β + ∑ i, c i • F i) ∈ exactForms I M 2) :
    ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧
      ∀ c ∈ U, integralTopForm o ((σ c).volumeForm n).val = MvPolynomial.eval c P := by
  obtain ⟨P, hP, hPc⟩ :=
    SmoothForm.exists_totalDegree_le_integralTopForm_wedgePow_eq_eval_of_sub_mem_exactForms o hσ hσβ
  refine ⟨MvPolynomial.C (n.factorial : ℝ)⁻¹ * P,
    (MvPolynomial.totalDegree_mul _ _).trans (by rwa [MvPolynomial.totalDegree_C, zero_add]),
    fun c hc ↦ ?_⟩
  have h := hPc c hc
  rw [wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul, integralTopForm_smul] at h
  rw [map_mul, MvPolynomial.eval_C, ← h, inv_mul_cancel_left₀ (by positivity)]

end SmoothTwoForm

end TauCeti
