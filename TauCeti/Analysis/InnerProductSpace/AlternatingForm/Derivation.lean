/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Exterior multiplication on vectors and the derivation of a symmetric endomorphism

Let `V` be a finite-dimensional real inner product space. Exterior multiplication
`ε_u β = ⟪u, ·⟫ ∧ β` (`TauCeti.wedgeCovector`) by a covector, evaluated on vectors, is the
alternating sum

`(ε_u β)(w₀, …, wₖ) = ∑ⱼ (-1)ʲ ⟪u, wⱼ⟫ β(w₀, …, ŵⱼ, …, wₖ)`

(`TauCeti.wedgeCovector_apply_eq_sum`), and on a family `(e, v₀, …, vₖ)` with a distinguished first
vector it is `⟪u, e⟫ β(v) - ∑ᵢ (-1)ⁱ ⟪u, vᵢ⟫ β(e, v₀, …, v̂ᵢ, …, vₖ)`
(`TauCeti.wedgeCovector_apply_vecCons`). Replacing the vectors one at a time by the vectors of a
second family `z` and summing gives the variation of `ε_u β` along `z`, which splits into a term
varying the covector factor and a term varying `β` (`TauCeti.sum_wedgeCovector_apply_update`); this
is the pointwise algebra in the Leibniz rule for the covariant derivative of `df ∧ β`.

For an endomorphism `H` of `V` that is symmetric, `⟪H u, w⟫ = ⟪u, H w⟫`, and an orthonormal basis
`(eᵢ)`, the operator `∑_{i,j} ⟪H eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}]` on forms of positive degree, where
`[ε_{eᵢ}, ι_{eⱼ}] a = ε_{eᵢ} ι_{eⱼ} a - ι_{eⱼ} ε_{eᵢ} a`, is twice the derivation of forms induced
by `H`, which applies `H` to one argument at a time and sums (`LinearMap.alternatingDerivation`),
minus the trace of `H`:

`(∑_{i,j} ⟪H eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}] a)(v) = 2 ∑ₚ a(v₀, …, H vₚ, …, vₖ) - (tr H) a(v)`

(`TauCeti.sum_sum_inner_smul_wedgeCovector_curryLeft_sub_apply`). The proof uses the anticommutation
relation `[ε_{eᵢ}, ι_{eⱼ}] = 2 ε_{eᵢ} ι_{eⱼ} - ⟪eⱼ, eᵢ⟫` and
`∑ⱼ ⟪eⱼ, y⟫ a(eⱼ, r) = a(y, r)` (`OrthonormalBasis.sum_inner_smul_apply_vecCons`). For the Hessian
endomorphism of a function this identifies the closed form of the Hessian term of the Witten
Laplacian with Witten's expression in an orthonormal frame.

## Main results

* `TauCeti.wedgeCovector_apply_eq_sum`, `TauCeti.wedgeCovector_apply_vecCons`: `ε_u β` evaluated on
  vectors.
* `TauCeti.sum_wedgeCovector_apply_update`: the variation of `ε_u β` along a family of vectors.
* `OrthonormalBasis.sum_inner_smul_apply_vecCons`: expanding the first vector in an orthonormal
  basis.
* `TauCeti.sum_sum_inner_smul_wedgeCovector_curryLeft_sub_apply`: the operator
  `∑_{i,j} ⟪H eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}]` is `2 D_H - tr H`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11.
-/

public section

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Expanding the first vector in an orthonormal basis**: for a continuous alternating map `α`
and an orthonormal basis `(eⱼ)`, `∑ⱼ ⟪eⱼ, y⟫ α(eⱼ, r) = α(y, r)`. -/
theorem OrthonormalBasis.sum_inner_smul_apply_vecCons {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : OrthonormalBasis ι ℝ V) {k : ℕ}
    (α : V [⋀^Fin (k + 1)]→L[ℝ] F) (y : V) (r : Fin k → V) :
    ∑ j, ⟪b j, y⟫ • α (Matrix.vecCons (b j) r) = α (Matrix.vecCons y r) := by
  have h := congrArg (fun z ↦ α.curryLeft z r) (b.sum_repr' y)
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply] at h
  exact h

variable [FiniteDimensional ℝ V]

namespace TauCeti

/-- **Exterior multiplication by a covector on vectors**:
`(⟪u, ·⟫ ∧ β)(w₀, …, wₖ) = ∑ⱼ (-1)ʲ ⟪u, wⱼ⟫ β(w₀, …, ŵⱼ, …, wₖ)`. -/
theorem wedgeCovector_apply_eq_sum (u : V) {k : ℕ} (β : V [⋀^Fin k]→L[ℝ] ℝ)
    (w : Fin (k + 1) → V) :
    wedgeCovector u k β w =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * (⟪u, w j⟫ * β (j.removeNth w)) := by
  rw [← alternatizeUncurryFin_innerSL_smulRight,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [zsmul_eq_mul]

/-- Exterior multiplication by a covector on a family with a distinguished first vector:
`(⟪u, ·⟫ ∧ β)(e, v₀, …, vₖ) = ⟪u, e⟫ β(v) - ∑ᵢ (-1)ⁱ ⟪u, vᵢ⟫ β(e, v₀, …, v̂ᵢ, …, vₖ)`. -/
theorem wedgeCovector_apply_vecCons (u e : V) {k : ℕ} (β : V [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (v : Fin (k + 1) → V) :
    wedgeCovector u (k + 1) β (Matrix.vecCons e v) = ⟪u, e⟫ * β v -
      ∑ i : Fin (k + 1),
        (-1 : ℝ) ^ (i : ℕ) * (⟪u, v i⟫ * β (Matrix.vecCons e (i.removeNth v))) := by
  rw [wedgeCovector_apply_eq_sum, Fin.sum_univ_succ]
  simp [Matrix.vecCons, Fin.removeNth_succ_cons, pow_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **The variation of exterior multiplication along a family of vectors**: replacing the vectors
`wₚ` one at a time by `zₚ` and summing, `ε_u β` varies through the covector factor `⟪u, wⱼ⟫` and
through `β`:

`∑ₚ (ε_u β)(w₀, …, zₚ, …, wₖ) =
  ∑ⱼ (-1)ʲ (⟪u, zⱼ⟫ β(ŵⱼ) + ⟪u, wⱼ⟫ ∑_q β(ŵⱼ with its q-th vector replaced by the matching z))`,

where `ŵⱼ` is `w` with its `j`-th vector removed. -/
theorem sum_wedgeCovector_apply_update (u : V) {k : ℕ} (β : V [⋀^Fin k]→L[ℝ] ℝ)
    (w z : Fin (k + 1) → V) :
    ∑ p, wedgeCovector u k β (Function.update w p (z p)) =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * (⟪u, z j⟫ * β (j.removeNth w) +
        ⟪u, w j⟫ * ∑ q, β (Function.update (j.removeNth w) q (z (j.succAbove q)))) := by
  simp only [wedgeCovector_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- Split the replaced slot `p` into `p = j` and `p = j.succAbove q`.
  rw [Fin.sum_univ_succAbove _ j, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun q _ ↦ by simp

/-- **The frame operator of a symmetric endomorphism**: for a symmetric endomorphism `H` of `V` and
an orthonormal basis `(eᵢ)`, the operator `∑_{i,j} ⟪H eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}]` on forms of degree
`k + 1`, where `[ε_{eᵢ}, ι_{eⱼ}] a = ε_{eᵢ} ι_{eⱼ} a - ι_{eⱼ} ε_{eᵢ} a`, is twice the derivation of
forms induced by `H` minus the trace of `H`:

`(∑_{i,j} ⟪H eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}] a)(v) = 2 ∑ₚ a(v₀, …, H vₚ, …, vₖ) - (∑ⱼ ⟪H eⱼ, eⱼ⟫) a(v)`. -/
theorem sum_sum_inner_smul_wedgeCovector_curryLeft_sub_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (H : V →L[ℝ] V) (hH : ∀ u w, ⟪H u, w⟫ = ⟪u, H w⟫) {k : ℕ}
    (a : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : Fin (k + 1) → V) :
    (∑ i, ∑ j, ⟪H (b i), b j⟫ • (wedgeCovector (b i) k (a.curryLeft (b j)) -
        (wedgeCovector (b i) (k + 1) a).curryLeft (b j))) v =
      2 * ∑ p, a (Function.update v p (H (v p))) - (∑ j, ⟪H (b j), b j⟫) * a v := by
  -- `[ε_{eᵢ}, ι_{eⱼ}] = 2 ε_{eᵢ} ι_{eⱼ} - ⟪eⱼ, eᵢ⟫`.
  have hk (i j : ι) : (wedgeCovector (b i) (k + 1) a).curryLeft (b j) =
      ⟪b j, b i⟫ • a - wedgeCovector (b i) k (a.curryLeft (b j)) := by
    have h := curryLeftFlipL_wedgeCovector_add (b j) (b i) k a
    rw [ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
      ContinuousAlternatingMap.curryLeftFlipL_apply_apply] at h
    exact eq_sub_of_add_eq h
  have htr : ∑ i, ∑ j, ⟪H (b i), b j⟫ * ⟪b j, b i⟫ = ∑ j, ⟪H (b j), b j⟫ :=
    Finset.sum_congr rfl fun i _ ↦ b.sum_inner_mul_inner (H (b i)) (b i)
  -- `∑ᵢ ⟪H eᵢ, eⱼ⟫ ε_{eᵢ} = ε_{H eⱼ}`, so the first part is `∑ⱼ ε_{H eⱼ} ι_{eⱼ} a`.
  have hε : ∑ i, ∑ j, ⟪H (b i), b j⟫ * wedgeCovector (b i) k (a.curryLeft (b j)) v =
      ∑ p, a (Function.update v p (H (v p))) := by
    have h₁ (j : ι) : ∑ i, ⟪H (b i), b j⟫ * wedgeCovector (b i) k (a.curryLeft (b j)) v =
        wedgeCovector (H (b j)) k (a.curryLeft (b j)) v := by
      rw [wedgeCovector_eq_sum b (H (b j))]
      simp only [sum_apply, smul_apply, smul_eq_mul, hH]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ h₁ j]
    simp only [wedgeCovector_apply_eq_sum, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Fin.insertNth_removeNth, ContinuousAlternatingMap.map_insertNth, zsmul_eq_mul,
      ← b.sum_inner_smul_apply_vecCons a (H (v p)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH, smul_eq_mul]
    push_cast
    ring
  have hsplit : (∑ i, ∑ j, ⟪H (b i), b j⟫ • (wedgeCovector (b i) k (a.curryLeft (b j)) -
      (wedgeCovector (b i) (k + 1) a).curryLeft (b j))) v =
      2 * ∑ i, ∑ j, ⟪H (b i), b j⟫ * wedgeCovector (b i) k (a.curryLeft (b j)) v -
        (∑ i, ∑ j, ⟪H (b i), b j⟫ * ⟪b j, b i⟫) * a v := by
    simp only [hk, sum_apply, smul_apply, sub_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hε, htr]

end TauCeti
