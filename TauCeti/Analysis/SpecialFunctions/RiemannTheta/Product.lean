/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic

/-!
# Products of two Riemann theta functions

The product of two values of the Riemann theta function at `Ω` is a combination of the `2^g`
theta functions with characteristics `[a/2, 0]`, `a ∈ {0, 1}^g`, at `2Ω`:

  `θ(x|Ω) θ(y|Ω) = ∑_{a∈{0,1}^g} θ[a/2, 0](x + y|2Ω) θ[a/2, 0](x − y|2Ω)`

(`TauCeti.riemannTheta_mul_riemannTheta`). It holds whenever the quadratic form of `Im Ω` is
positive on nonzero real vectors, in particular on the Siegel upper half space; `Ω` need not be
symmetric. In genus one it is Watson's identity `θ₃(z|τ)θ₃(w|τ) = θ₃(z + w|2τ)θ₃(z − w|2τ) +
θ₂(z + w|2τ)θ₂(z − w|2τ)` (`TauCeti.jacobiThetaThree_mul_jacobiThetaThree`) at `z = πx`, `w = πy`.

For `Ω` in the Siegel upper half space, the `2^g` functions `x ↦ θ[a/2, 0](2x|2Ω)` form
Mumford's basis of the theta functions of order `2`. Substituting `x + y` and `x − y` for `x` and
`y` gives `θ(x + y|Ω) θ(x − y|Ω) = ∑_a θ[a/2, 0](2x|2Ω) θ[a/2, 0](2y|2Ω)`
(`TauCeti.riemannTheta_add_mul_riemannTheta_sub`), which writes, for fixed `y`, the product
`x ↦ θ(x + y|Ω) θ(x − y|Ω)` of two translates of `θ` explicitly in that basis, with the
coefficients `θ[a/2, 0](2y|2Ω)`. At `y = 0` it is the square identity
`θ(x|Ω)² = ∑_a θ[a/2, 0](2x|2Ω) θ[a/2, 0](0|2Ω)` (`TauCeti.riemannTheta_sq`).

The proof is the parity reindexing of `TauCeti.jacobiTheta₂_mul_jacobiTheta₂` in each coordinate.
The product `θ(x)θ(y)` is the absolutely convergent sum over `(n, m) ∈ (ℤ^g)²` of
`exp(πi (n·Ωn + m·Ωm) + 2πi (n·x + m·y))`. Each such pair is `(p + q + a, p − q)` for exactly one
`a ∈ {0, 1}^g`, the parity of `n + m`, and one `(p, q) ∈ (ℤ^g)²`. With `u = p + a/2` and
`v = q + a/2`, so that `n = u + v` and `m = u − v`, the exponent is
`πi (u·(2Ω)u + v·(2Ω)v) + 2πi (u·(x + y) + v·(x − y))`, which is the exponent of the term of index
`(p, q)` of `θ[a/2, 0](x + y|2Ω) θ[a/2, 0](x − y|2Ω)`.

## Main results

* `TauCeti.riemannTheta_mul_riemannTheta`: the product formula.
* `TauCeti.riemannTheta_add_mul_riemannTheta_sub`: the product of two translates of `θ` in the
  basis of theta functions of order `2`.
* `TauCeti.riemannTheta_sq`: the square identity.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §1, Def. 1.2, p. 122, and
  Prop. 1.3, p. 124, for the theta functions of order `N`.
* NIST *Digital Library of Mathematical Functions*, 20.7.14, <https://dlmf.nist.gov/20.7>, for
  the genus-one case.
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti

variable {ι : Type*}

/-! ### Splitting `(ℤ^g)²` by parity -/

/-- The parametrization `(a, p, q) ↦ (p + q + a, p − q)` of `(ℤ^g)²` by `{0, 1}^g × (ℤ^g)²`, in
which `a` is the parity of `n + m`. -/
private def splitPair (a : ι → Fin 2) (pq : (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) × (ι → ℤ) :=
  (fun i ↦ pq.1 i + pq.2 i + (a i : ℕ), fun i ↦ pq.1 i - pq.2 i)

/-- `(a, p, q) ↦ splitPair a (p, q)` is a bijection `{0, 1}^g × (ℤ^g)² ≃ (ℤ^g)²`. -/
private theorem bijective_splitPair :
    Function.Bijective fun q : (ι → Fin 2) × (ι → ℤ) × (ι → ℤ) ↦ splitPair q.1 q.2 := by
  refine ⟨?_, fun nm ↦ ?_⟩
  · rintro ⟨a, p, q⟩ ⟨a', p', q'⟩ h
    simp only [splitPair, Prod.mk.injEq] at h
    have key (i : ι) : a i = a' i ∧ p i = p' i ∧ q i = q' i := by
      have := congrFun h.1 i
      have := congrFun h.2 i
      have := (a i).isLt
      have := (a' i).isLt
      exact ⟨Fin.ext (by omega), by omega, by omega⟩
    rw [funext fun i ↦ (key i).1, funext fun i ↦ (key i).2.1, funext fun i ↦ (key i).2.2]
  · set s : ι → ℤ := fun i ↦ nm.1 i + nm.2 i
    refine ⟨(fun i ↦ ⟨(s i % 2).toNat, by omega⟩, fun i ↦ s i / 2, fun i ↦ s i / 2 - nm.2 i),
      Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;>
    · simp only [splitPair, s]
      omega

/-- The parametrization of `(ℤ^g)²` by `{0, 1}^g × (ℤ^g)²`. -/
private noncomputable def splitPairEquiv (ι : Type*) :
    (ι → Fin 2) × (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
  Equiv.ofBijective _ bijective_splitPair

private theorem splitPairEquiv_apply (a : ι → Fin 2) (pq : (ι → ℤ) × (ι → ℤ)) :
    splitPairEquiv ι (a, pq) = splitPair a pq := (rfl)

variable [Fintype ι]

/-! ### The change of summation variables -/

/-- For `n = u + v` and `m = u − v`, the exponents of the terms of `θ(x|Ω)θ(y|Ω)` and of
`θ[·, 0](x + y|2Ω)θ[·, 0](x − y|2Ω)` agree, for any matrix `Ω`. -/
private theorem quadratic_add_pairing_eq (Ω : Matrix ι ι ℂ) {n m u v : ι → ℂ} (x y : ι → ℂ)
    (hn : n = u + v) (hm : m = u - v) :
    π * I * (n ⬝ᵥ (Ω *ᵥ n)) + 2 * π * I * (n ⬝ᵥ x) +
        (π * I * (m ⬝ᵥ (Ω *ᵥ m)) + 2 * π * I * (m ⬝ᵥ y)) =
      π * I * (u ⬝ᵥ (((2 : ℂ) • Ω) *ᵥ u)) + 2 * π * I * (u ⬝ᵥ (x + y)) +
        (π * I * (v ⬝ᵥ (((2 : ℂ) • Ω) *ᵥ v)) + 2 * π * I * (v ⬝ᵥ (x - y))) := by
  subst hn hm
  simp only [smul_mulVec, mulVec_add, mulVec_sub, dotProduct_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, smul_eq_mul]
  ring

/-- **The change of variables.** The term of index `splitPair a (p, q)` of the product
`θ(x|Ω)θ(y|Ω)` is the term of index `(p, q)` of the product
`θ[a/2, 0](x + y|2Ω)θ[a/2, 0](x − y|2Ω)`. -/
private theorem riemannThetaCharTerm_mul_splitPair (a : ι → Fin 2) (x y : ι → ℂ)
    (Ω : Matrix ι ι ℂ) (pq : (ι → ℤ) × (ι → ℤ)) :
    riemannThetaCharTerm 0 0 x Ω (splitPair a pq).1 *
        riemannThetaCharTerm 0 0 y Ω (splitPair a pq).2 =
      riemannThetaCharTerm (fun i ↦ (a i : ℝ) / 2) 0 (x + y) ((2 : ℂ) • Ω) pq.1 *
        riemannThetaCharTerm (fun i ↦ (a i : ℝ) / 2) 0 (x - y) ((2 : ℂ) • Ω) pq.2 := by
  simp only [riemannThetaCharTerm_def, ← exp_add, Pi.zero_apply, ofReal_zero, add_zero]
  congr 1
  refine quadratic_add_pairing_eq Ω x y ?_ ?_ <;>
  · funext i
    simp only [splitPair, Pi.add_apply, Pi.sub_apply]
    push_cast
    ring

/-! ### The product formula -/

/-- When the quadratic form of `Im Ω` is positive on nonzero real vectors, so is that of
`Im (2Ω)`. -/
private theorem two_smul_im_pos {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) (w : ι → ℝ) (hw : w ≠ 0) :
    0 < w ⬝ᵥ (((2 : ℂ) • Ω).map Complex.im *ᵥ w) := by
  have hmap : ((2 : ℂ) • Ω).map Complex.im = (2 : ℝ) • Ω.map Complex.im := by
    ext i j
    simp
  rw [hmap, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos two_pos (hΩ w hw)

/-- **The product formula** for the Riemann theta function: for `x, y ∈ ℂ^g`,
`θ(x|Ω) θ(y|Ω) = ∑_{a∈{0,1}^g} θ[a/2, 0](x + y|2Ω) θ[a/2, 0](x − y|2Ω)`, whenever the quadratic
form of `Im Ω` is positive on nonzero real vectors, in particular on the Siegel upper half space.
In genus one it is Watson's identity DLMF 20.7.14 for `θ₃`. -/
theorem riemannTheta_mul_riemannTheta [DecidableEq ι] (x y : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) :
    riemannTheta x Ω * riemannTheta y Ω =
      ∑ a : ι → Fin 2,
        riemannThetaChar (fun i ↦ (a i : ℝ) / 2) 0 (x + y) ((2 : ℂ) • Ω) *
          riemannThetaChar (fun i ↦ (a i : ℝ) / 2) 0 (x - y) ((2 : ℂ) • Ω) := by
  have hΩ₂ := two_smul_im_pos hΩ
  have hx := summable_norm_riemannThetaCharTerm 0 0 x hΩ
  have hy := summable_norm_riemannThetaCharTerm 0 0 y hΩ
  rw [riemannTheta_def, riemannTheta_def, riemannThetaChar_def, riemannThetaChar_def,
    tsum_mul_tsum_of_summable_norm hx hy]
  -- split `(ℤ^g)²` by the parity `a` of `n + m`
  have hS : Summable fun q ↦ riemannThetaCharTerm 0 0 x Ω (splitPairEquiv ι q).1 *
      riemannThetaCharTerm 0 0 y Ω (splitPairEquiv ι q).2 :=
    (splitPairEquiv ι).summable_iff.2 (summable_mul_of_summable_norm hx hy)
  rw [← (splitPairEquiv ι).tsum_eq, hS.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  -- for each `a`, the remaining sum over `(p, q)` is the product of two theta series at `2Ω`
  simp only [splitPairEquiv_apply, riemannThetaCharTerm_mul_splitPair]
  rw [riemannThetaChar_def, riemannThetaChar_def, tsum_mul_tsum_of_summable_norm
    (summable_norm_riemannThetaCharTerm _ 0 _ hΩ₂) (summable_norm_riemannThetaCharTerm _ 0 _ hΩ₂)]

/-- **The product of two translates of `θ`** in the basis of theta functions of order `2`: for
`x, y ∈ ℂ^g`,
`θ(x + y|Ω) θ(x − y|Ω) = ∑_{a∈{0,1}^g} θ[a/2, 0](2x|2Ω) θ[a/2, 0](2y|2Ω)`, whenever the
quadratic form of `Im Ω` is positive on nonzero real vectors, in particular on the Siegel upper
half space. -/
theorem riemannTheta_add_mul_riemannTheta_sub [DecidableEq ι] (x y : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) :
    riemannTheta (x + y) Ω * riemannTheta (x - y) Ω =
      ∑ a : ι → Fin 2,
        riemannThetaChar (fun i ↦ (a i : ℝ) / 2) 0 ((2 : ℂ) • x) ((2 : ℂ) • Ω) *
          riemannThetaChar (fun i ↦ (a i : ℝ) / 2) 0 ((2 : ℂ) • y) ((2 : ℂ) • Ω) := by
  rw [riemannTheta_mul_riemannTheta _ _ hΩ, add_add_sub_cancel, add_sub_sub_cancel,
    ← two_smul ℂ x, ← two_smul ℂ y]

/-- **The square identity**: for `z ∈ ℂ^g`,
`θ(z|Ω)² = ∑_{a∈{0,1}^g} θ[a/2, 0](2z|2Ω) θ[a/2, 0](0|2Ω)`, whenever the quadratic form of
`Im Ω` is positive on nonzero real vectors, in particular on the Siegel upper half space. -/
theorem riemannTheta_sq [DecidableEq ι] (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) :
    riemannTheta z Ω ^ 2 =
      ∑ a : ι → Fin 2,
        riemannThetaChar (fun i ↦ (a i : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • Ω) *
          riemannThetaChar (fun i ↦ (a i : ℝ) / 2) 0 0 ((2 : ℂ) • Ω) := by
  rw [sq, riemannTheta_mul_riemannTheta _ _ hΩ, sub_self, ← two_smul ℂ z]

end TauCeti
