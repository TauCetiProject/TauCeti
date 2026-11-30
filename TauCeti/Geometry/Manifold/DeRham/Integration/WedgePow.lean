/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Integrals of wedge powers of affine families of cohomology classes

Let `β` and `F₁, …, F_r` be smooth forms of degree `k` on a manifold `M`. For a parameter
`c ∈ ℝ^r`, the wedge power `(β + Σ cᵢ Fᵢ) ^ m` is a sum of wedge products of `m` factors taken
from `β, F₁, …, F_r`, the factor `Fᵢ` contributing a coefficient `cᵢ`. So every linear functional
of `(β + Σ cᵢ Fᵢ) ^ m` is a polynomial in `c` of total degree at most `m`
(`TauCeti.SmoothForm.exists_totalDegree_le_apply_wedgePow_add_sum_smul_eq_eval`). No closedness,
commutativity of the wedge product or finite dimensionality is needed for this. On a compact
oriented manifold of dimension `k * m` the integral of top forms is such a functional, so
`c ↦ ∫_M (β + Σ cᵢ Fᵢ) ^ m` is a polynomial of total degree at most `m`
(`TauCeti.SmoothForm.exists_totalDegree_le_integralTopForm_wedgePow_add_sum_smul_eq_eval`).

On a compact oriented boundaryless manifold this integral only depends on de Rham classes. If `φ`
and `ψ` are closed and `φ - ψ` is exact, then `φ ^ m - ψ ^ m` is exact
(`TauCeti.SmoothForm.wedgePow_sub_wedgePow_mem_exactForms`), so by Stokes' theorem
`∫_M φ ^ m = ∫_M ψ ^ m` (`TauCeti.SmoothForm.integralTopForm_wedgePow_eq_of_sub_mem_exactForms`).
Combining the two: if a family of closed forms `σ_c`, indexed by the points `c` of a set
`U ⊆ ℝ^r`, has classes varying affinely, in the sense that `σ_c - (β + Σ cᵢ Fᵢ)` is exact,

`[σ_c] = [β] + Σ cᵢ [Fᵢ]` for `c ∈ U`,

then `c ↦ ∫_M σ_c ^ m` agrees on `U` with a polynomial of total degree at most `m`
(`TauCeti.SmoothForm.exists_totalDegree_le_integralTopForm_wedgePow_eq_eval_of_sub_mem_exactForms`).
For two-forms on a manifold of dimension `2 m` this is the polynomial dependence of the symplectic
volume on the cohomology class. It applies to the reduced spaces `M_c` of a Hamiltonian torus
action over a chamber of regular values: identified with a fixed reduced space, their symplectic
forms vary in cohomology by the Duistermaat–Heckman formula
`[ω_c] = [ω_(c₀)] + ⟨c - c₀, [F]⟩`, `F` the curvature of the level bundle. Taking
`β = ω_(c₀) - Σ c₀ᵢ Fᵢ`, the reduced volumes are then polynomial in `c` of degree at most the half
dimension of the reduced space.

## Main results

* `TauCeti.SmoothForm.exists_totalDegree_le_apply_wedgePow_add_sum_smul_eq_eval`: a linear
  functional of `(β + Σ cᵢ Fᵢ) ^ m` is a polynomial in `c` of total degree at most `m`.
* `TauCeti.SmoothForm.exists_totalDegree_le_integralTopForm_wedgePow_add_sum_smul_eq_eval`: so is
  the integral of `(β + Σ cᵢ Fᵢ) ^ m` over a compact oriented manifold.
* `TauCeti.SmoothForm.integralTopForm_wedgePow_eq_of_sub_mem_exactForms`: on a compact oriented
  boundaryless manifold, `∫_M φ ^ m` depends only on the class of the closed form `φ`.
* `TauCeti.SmoothForm.exists_totalDegree_le_integralTopForm_wedgePow_eq_eval_of_sub_mem_exactForms`:
  for a family of closed forms whose classes vary affinely, `∫_M σ_c ^ m` is polynomial in `c` of
  total degree at most `m`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (polynomial reduced volumes from the variation formula).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {ι : Type*} [Fintype ι]

section Polynomial

variable [IsManifold I 1 M]

/-- **Linear functionals of wedge powers of an affine family are polynomial.** For smooth forms
`β` and `F i` of degree `k` and a linear functional `L` on forms of degree `k * m`, the function
`c ↦ L ((β + Σ cᵢ Fᵢ) ^ m)` is a polynomial in `c` of total degree at most `m`. -/
theorem exists_totalDegree_le_apply_wedgePow_add_sum_smul_eq_eval (β : SmoothForm I M ℝ k)
    (F : ι → SmoothForm I M ℝ k) (m : ℕ) (L : SmoothForm I M ℝ (k * m) →ₗ[ℝ] ℝ) :
    ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ m ∧
      ∀ c : ι → ℝ, L ((β + ∑ i, c i • F i).wedgePow m) = MvPolynomial.eval c P := by
  induction m with
  | zero =>
    -- The empty wedge power is the constant function `1`, independently of `c`.
    refine ⟨MvPolynomial.C (L (β.wedgePow 0)), by simp, fun c ↦ ?_⟩
    rw [MvPolynomial.eval_C]
    exact congrArg L (Subtype.ext (by rw [wedgePow_zero, wedgePow_zero]))
  | succ m ih =>
    -- Expand `φ ^ (m + 1) = φ ^ m ∧ β + Σ cᵢ φ ^ m ∧ Fᵢ` and apply the induction hypothesis to
    -- the functionals `L (· ∧ β)` and `L (· ∧ Fᵢ)`.
    obtain ⟨P₀, hP₀, hβ⟩ := ih (L ∘ₗ (wedge (k := k * m) (l := k)).flip β)
    choose P hP hF using fun i ↦ ih (L ∘ₗ (wedge (k := k * m) (l := k)).flip (F i))
    refine ⟨P₀ + ∑ i, MvPolynomial.X i * P i, ?_, fun c ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hP₀.trans m.le_succ) ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      exact (Nat.add_le_add_left (hP i) 1).trans_eq (Nat.add_comm 1 m)
    · have h₀ := hβ c
      have hi := fun i ↦ hF i c
      simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h₀ hi
      simp only [wedgePow_succ, map_add, map_sum, map_smul, smul_eq_mul, h₀, hi, map_mul,
        MvPolynomial.eval_X]

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- **The integral of a wedge power of an affine family is polynomial.** On a compact oriented
manifold, `c ↦ ∫_M (β + Σ cᵢ Fᵢ) ^ m` is a polynomial in `c` of total degree at most `m`. -/
theorem exists_totalDegree_le_integralTopForm_wedgePow_add_sum_smul_eq_eval {m : ℕ}
    (o : Manifold.Orientation I M (Fin (k * m))) (β : SmoothForm I M ℝ k)
    (F : ι → SmoothForm I M ℝ k) :
    ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ m ∧
      ∀ c : ι → ℝ, integralTopForm o ((β + ∑ i, c i • F i).wedgePow m).val =
        MvPolynomial.eval c P := by
  simpa only [integralTopFormₗ_apply] using
    exists_totalDegree_le_apply_wedgePow_add_sum_smul_eq_eval β F m (integralTopFormₗ o)

end Polynomial

section Cohomology

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M]

/-- **The integral of a wedge power depends only on the de Rham class.** On a compact oriented
boundaryless manifold, if `φ` and `ψ` are closed and `φ - ψ` is exact, then
`∫_M φ ^ m = ∫_M ψ ^ m`. -/
theorem integralTopForm_wedgePow_eq_of_sub_mem_exactForms {m : ℕ}
    (o : Manifold.Orientation I M (Fin (k * m))) {φ ψ : SmoothForm I M ℝ k}
    (hφ : φ ∈ closedForms I M k) (hψ : ψ ∈ closedForms I M k) (h : φ - ψ ∈ exactForms I M k) :
    integralTopForm o (φ.wedgePow m).val = integralTopForm o (ψ.wedgePow m).val := by
  have h₀ := integralTopForm_eq_zero_of_mem_exactForms o
    (wedgePow_sub_wedgePow_mem_exactForms hφ hψ h m)
  rwa [← integralTopFormₗ_apply, map_sub, integralTopFormₗ_apply, integralTopFormₗ_apply,
    sub_eq_zero] at h₀

/-- **Polynomial volumes of an affine family of classes.** On a compact oriented boundaryless
manifold, let `σ_c` be closed forms of degree `k`, indexed by the points `c` of a set `U ⊆ ℝ^ι`,
whose de Rham classes vary affinely: `σ_c - (β + Σ cᵢ Fᵢ)` is exact for `c ∈ U`, that is
`[σ_c] = [β] + Σ cᵢ [Fᵢ]` when `β` and the `Fᵢ` are closed. Then `c ↦ ∫_M σ_c ^ m` agrees on `U`
with a polynomial of total degree at most `m`. -/
theorem exists_totalDegree_le_integralTopForm_wedgePow_eq_eval_of_sub_mem_exactForms {m : ℕ}
    (o : Manifold.Orientation I M (Fin (k * m))) {β : SmoothForm I M ℝ k}
    {F : ι → SmoothForm I M ℝ k} {U : Set (ι → ℝ)} {σ : (ι → ℝ) → SmoothForm I M ℝ k}
    (hσ : ∀ c ∈ U, σ c ∈ closedForms I M k)
    (hσβ : ∀ c ∈ U, σ c - (β + ∑ i, c i • F i) ∈ exactForms I M k) :
    ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ m ∧
      ∀ c ∈ U, integralTopForm o ((σ c).wedgePow m).val = MvPolynomial.eval c P := by
  obtain ⟨P, hP, hPc⟩ := exists_totalDegree_le_integralTopForm_wedgePow_add_sum_smul_eq_eval o β F
  refine ⟨P, hP, fun c hc ↦ ?_⟩
  rw [← hPc c]
  -- `β + Σ cᵢ Fᵢ` differs from the closed form `σ_c` by an exact form, so it is closed.
  have hclosed : β + ∑ i, c i • F i ∈ closedForms I M k := by
    simpa using sub_mem (hσ c hc) (exactForms_le_closedForms I k (hσβ c hc))
  exact integralTopForm_wedgePow_eq_of_sub_mem_exactForms o (hσ c hc) hclosed (hσβ c hc)

end Cohomology

end SmoothForm

end TauCeti
