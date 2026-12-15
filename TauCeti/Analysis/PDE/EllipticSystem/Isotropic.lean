/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.LegendreHadamard

/-!
# Ellipticity of the isotropic elasticity tensor

For `N = d` unknowns (a displacement field) and Lamé constants `λ`, `μ`, the isotropic tensor
`TauCeti.PDE.isotropicTensor λ μ` is
`A^{αβ}_{ij} = λ δ_{iα} δ_{jβ} + μ (δ_{ij} δ_{αβ} + δ_{iβ} δ_{jα})`, the tensor of the
quadratic form `A ξ : ξ = λ (tr ξ)² + 2μ |(ξ + ξᵀ)/2|²` of linear isotropic elasticity
(`TauCeti.PDE.dotProduct_isotropicTensor_mulVec`). This file computes its symbol and decides
exactly when it satisfies the Legendre–Hadamard condition of
`TauCeti.Analysis.PDE.EllipticSystem.LegendreHadamard`. For the Legendre condition it shows that
for `d ≥ 2` no positive constant is admissible (a necessary condition only), and decides it
exactly for `d = 1`.

## Main results

* `TauCeti.PDE.systemSymbol_isotropicTensor`: the symbol is `A(η) = μ |η|² I + (λ + μ) η ηᵀ`, so
  `A(η) ζ = μ |η|² ζ + (λ + μ)(η · ζ) η` (`TauCeti.PDE.systemSymbol_isotropicTensor_mulVec`) and
  `A(ζ ⊗ η) : (ζ ⊗ η) = (λ + μ)(ζ · η)² + μ |ζ|² |η|²`
  (`TauCeti.PDE.dotProduct_systemSymbol_isotropicTensor_mulVec`). It has the eigenvalue
  `(λ + 2μ)|η|²` on `η` and `μ |η|²` on the orthogonal complement of `η`
  (`TauCeti.PDE.systemSymbol_isotropicTensor_mulVec_self`,
  `TauCeti.PDE.systemSymbol_isotropicTensor_mulVec_of_dotProduct_eq_zero`).
* `TauCeti.PDE.legendreHadamard_isotropicTensor_iff`: for `d ≥ 2` the Legendre–Hadamard condition
  holds with constant `c` exactly when `c ≤ min(μ, λ + 2μ)`, so `min(μ, λ + 2μ)` is the best
  constant, and `TauCeti.PDE.exists_pos_legendreHadamard_isotropicTensor_iff`: a positive
  constant exists exactly when `μ > 0` and `λ + 2μ > 0`.
* `TauCeti.PDE.nonpos_of_legendre_isotropicTensor`: for `d ≥ 2` the Legendre condition holds
  with no positive constant, since `A ξ : ξ = 0` for antisymmetric `ξ`.
* `TauCeti.PDE.legendre_isotropicTensor_iff_of_unique`: for `d = 1`, `A ξ : ξ = (λ + 2μ) ξ²`, and
  the Legendre condition (equivalently, by
  `TauCeti.PDE.legendre_iff_legendreHadamard_of_subsingleton_right`, the Legendre–Hadamard
  condition) holds with constant `c` exactly when `c ≤ λ + 2μ`.

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale (2012), Chapter 3.
* P. G. Ciarlet, *Mathematical Elasticity, Volume I: Three-Dimensional Elasticity*,
  North-Holland (1988), Chapter 3.
-/

public section

open Matrix

namespace TauCeti.PDE

variable {ι R : Type*} [DecidableEq ι]

section CommRing

variable [CommRing R]

/-- The **isotropic elasticity tensor** with Lamé constants `λ`, `μ`:
`A^{αβ}_{ij} = λ δ_{iα} δ_{jβ} + μ (δ_{ij} δ_{αβ} + δ_{iβ} δ_{jα})`, so that
`A ξ : ξ = λ (tr ξ)² + 2μ |(ξ + ξᵀ)/2|²`. -/
def isotropicTensor (lam mu : R) : Matrix (ι × ι) (ι × ι) R :=
  of fun p q => lam * ((1 : Matrix ι ι R) p.1 p.2 * (1 : Matrix ι ι R) q.1 q.2) +
    mu * ((1 : Matrix (ι × ι) (ι × ι) R) p q + (1 : Matrix (ι × ι) (ι × ι) R) p q.swap)

@[simp]
theorem isotropicTensor_apply (lam mu : R) (i α j β : ι) :
    isotropicTensor lam mu (i, α) (j, β) =
      lam * ((1 : Matrix ι ι R) i α * (1 : Matrix ι ι R) j β) +
        mu * ((1 : Matrix (ι × ι) (ι × ι) R) (i, α) (j, β) +
          (1 : Matrix (ι × ι) (ι × ι) R) (i, α) (β, j)) :=
  (rfl)

variable [Fintype ι]

/-- The symbol of the isotropic tensor is `A(η) = μ |η|² I + (λ + μ) η ηᵀ`. -/
theorem systemSymbol_isotropicTensor (lam mu : R) (η : ι → R) :
    systemSymbol (isotropicTensor lam mu) η =
      (mu * ∑ α, η α ^ 2) • 1 + (lam + mu) • vecMulVec η η := by
  ext i j
  simp only [systemSymbol_apply, isotropicTensor_apply, Matrix.one_apply, Prod.mk.injEq,
    Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ite_and]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, eq_comm, sq, Finset.mul_sum, mul_assoc]
  ring

/-- The symbol of the isotropic tensor acts by
`A(η) *ᵥ ζ = μ |η|² ζ + (λ + μ)(η · ζ) η`. -/
theorem systemSymbol_isotropicTensor_mulVec (lam mu : R) (ζ η : ι → R) :
    systemSymbol (isotropicTensor lam mu) η *ᵥ ζ =
      (mu * ∑ α, η α ^ 2) • ζ + ((lam + mu) * (η ⬝ᵥ ζ)) • η := by
  rw [systemSymbol_isotropicTensor, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The form of the isotropic tensor on rank-one matrices:
`ζ ⬝ᵥ (A(η) *ᵥ ζ) = (ζ ⊗ η) ⬝ᵥ (A *ᵥ (ζ ⊗ η)) = (λ + μ)(ζ · η)² + μ |ζ|² |η|²`. -/
theorem dotProduct_systemSymbol_isotropicTensor_mulVec (lam mu : R) (ζ η : ι → R) :
    ζ ⬝ᵥ (systemSymbol (isotropicTensor lam mu) η *ᵥ ζ) =
      (lam + mu) * (ζ ⬝ᵥ η) ^ 2 + mu * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) := by
  rw [systemSymbol_isotropicTensor_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm η ζ]
  simp only [smul_eq_mul, dotProduct, ← sq]
  ring

/-- The symbol of the isotropic tensor has the eigenvalue `(λ + 2μ)|η|²` on `η`. -/
theorem systemSymbol_isotropicTensor_mulVec_self (lam mu : R) (η : ι → R) :
    systemSymbol (isotropicTensor lam mu) η *ᵥ η = ((lam + 2 * mu) * ∑ α, η α ^ 2) • η := by
  rw [systemSymbol_isotropicTensor_mulVec, ← add_smul]
  simp only [dotProduct, ← sq]
  congr 1
  ring

/-- The symbol of the isotropic tensor has the eigenvalue `μ |η|²` on vectors orthogonal to
`η`. -/
theorem systemSymbol_isotropicTensor_mulVec_of_dotProduct_eq_zero (lam mu : R) {ζ η : ι → R}
    (h : η ⬝ᵥ ζ = 0) :
    systemSymbol (isotropicTensor lam mu) η *ᵥ ζ = (mu * ∑ α, η α ^ 2) • ζ := by
  rw [systemSymbol_isotropicTensor_mulVec, h, mul_zero, zero_smul, add_zero]

end CommRing

section Field

variable [Field R] [Fintype ι]

/-- The quadratic form of the isotropic tensor is
`A ξ : ξ = λ (tr ξ)² + 2μ |(ξ + ξᵀ)/2|²`. -/
theorem dotProduct_isotropicTensor_mulVec [NeZero (2 : R)] (lam mu : R) (ξ : ι × ι → R) :
    ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ) =
      lam * (∑ i, ξ (i, i)) ^ 2 + 2 * mu * ∑ q, ((ξ q + ξ q.swap) / 2) ^ 2 := by
  have hswap : ∑ q : ι × ι, ξ q.swap ^ 2 = ∑ q, ξ q ^ 2 :=
    Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun _ ↦ rfl
  have hform : ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ) =
      lam * (∑ i, ξ (i, i)) ^ 2 + mu * ∑ q, (ξ q ^ 2 + ξ q * ξ q.swap) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, isotropicTensor_apply,
      Matrix.one_apply, Prod.mk.injEq, Prod.swap_prod_mk, ite_and]
    simp only [mul_ite, mul_one, mul_zero, mul_add, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.mul_sum, mul_left_comm, sq, Finset.sum_mul, add_left_inj]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_)
    ring
  have hpt (q : ι × ι) :
      2 * ((ξ q + ξ q.swap) / 2) ^ 2 = (ξ q ^ 2 + ξ q.swap ^ 2) / 2 + ξ q * ξ q.swap := by
    field_simp
    ring
  have h2 : 2 * mu * ∑ q, ((ξ q + ξ q.swap) / 2) ^ 2 =
      mu * ∑ q, 2 * ((ξ q + ξ q.swap) / 2) ^ 2 := by
    rw [← Finset.mul_sum]
    ring
  rw [hform, h2]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_div, hswap, add_self_div_two]

end Field

section LinearOrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

/-- For `d ≥ 2` the isotropic tensor satisfies the **Legendre–Hadamard condition** with constant
`c` exactly when `c ≤ min(μ, λ + 2μ)`: the best constant is `min(μ, λ + 2μ)`. -/
theorem legendreHadamard_isotropicTensor_iff [Nontrivial ι] {lam mu c : R} :
    (∀ ζ η : ι → R, c * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : ι × ι => ζ q.1 * η q.2) ⬝ᵥ
        (isotropicTensor lam mu *ᵥ fun q : ι × ι => ζ q.1 * η q.2)) ↔
      c ≤ min mu (lam + 2 * mu) := by
  simp only [← dotProduct_systemSymbol_mulVec, dotProduct_systemSymbol_isotropicTensor_mulVec]
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    have h₁ := h (Pi.single a 1) (Pi.single a 1)
    have h₂ := h (Pi.single a 1) (Pi.single b 1)
    simp only [dotProduct_single, Pi.single_apply, ite_pow, one_pow, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_one, hab.symm, ite_false, zero_pow two_ne_zero] at h₁ h₂
    exact le_min (by linarith) (by linarith)
  · intro hc ζ η
    have hs : 0 ≤ (∑ i, ζ i ^ 2) * ∑ α, η α ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcs : (ζ ⬝ᵥ η) ^ 2 ≤ (∑ i, ζ i ^ 2) * ∑ α, η α ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hc₁ := mul_le_mul_of_nonneg_right (hc.trans (min_le_left _ _)) hs
    have hc₂ := mul_le_mul_of_nonneg_right (hc.trans (min_le_right _ _)) hs
    rcases le_total 0 (lam + mu) with h | h
    · nlinarith [mul_nonneg h (sq_nonneg (ζ ⬝ᵥ η))]
    · nlinarith [mul_le_mul_of_nonpos_left hcs h]

/-- For `d ≥ 2` the isotropic tensor satisfies the **Legendre–Hadamard condition** with some
positive constant exactly when `μ > 0` and `λ + 2μ > 0`. -/
theorem exists_pos_legendreHadamard_isotropicTensor_iff [Nontrivial ι] {lam mu : R} :
    (∃ c, 0 < c ∧ ∀ ζ η : ι → R, c * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : ι × ι => ζ q.1 * η q.2) ⬝ᵥ
        (isotropicTensor lam mu *ᵥ fun q : ι × ι => ζ q.1 * η q.2)) ↔
      0 < mu ∧ 0 < lam + 2 * mu := by
  simp only [legendreHadamard_isotropicTensor_iff, ← lt_min_iff]
  exact ⟨fun ⟨c, hc, h⟩ ↦ hc.trans_le h, fun h ↦ ⟨_, h, le_rfl⟩⟩

/-- For `d ≥ 2` the isotropic tensor satisfies the **Legendre condition** with no positive
constant: its form vanishes on the antisymmetric matrix `e_{ab} − e_{ba}`, `a ≠ b`. -/
theorem nonpos_of_legendre_isotropicTensor [Nontrivial ι] {lam mu c : R}
    (h : ∀ ξ : ι × ι → R, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ)) : c ≤ 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let ξ : ι × ι → R := Pi.single (a, b) 1 - Pi.single (b, a) 1
  have hξ (q : ι × ι) : ξ q.swap = -ξ q := by
    simp only [ξ, Pi.sub_apply, Pi.single_apply, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
    split_ifs <;> simp_all
  have hpos : 0 < ξ ⬝ᵥ ξ := by
    refine (Fintype.sum_nonneg fun q ↦ mul_self_nonneg (ξ q)).lt_of_ne' fun h0 ↦ ?_
    have := congrFun (dotProduct_self_eq_zero.mp h0) (a, b)
    simp [ξ, Prod.ext_iff, hab] at this
  have hform : ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ) = 0 := by
    have hdiag (i : ι) : ξ (i, i) = 0 := by
      have := hξ (i, i)
      rw [Prod.swap_prod_mk] at this
      linarith
    simp [dotProduct_isotropicTensor_mulVec, hdiag, hξ]
  exact nonpos_of_mul_nonpos_left ((h ξ).trans_eq hform) hpos

/-- In one variable the isotropic tensor has `A ξ : ξ = (λ + 2μ) ξ²`, and satisfies the
**Legendre condition** with constant `c` exactly when `c ≤ λ + 2μ`. By
`TauCeti.PDE.legendre_iff_legendreHadamard_of_subsingleton_right` the same holds for the
Legendre–Hadamard condition. -/
theorem legendre_isotropicTensor_iff_of_unique [Unique ι] {lam mu c : R} :
    (∀ ξ : ι × ι → R, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ)) ↔
      c ≤ lam + 2 * mu := by
  have hform (ξ : ι × ι → R) :
      ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ) = (lam + 2 * mu) * (ξ ⬝ᵥ ξ) := by
    have hsum (f : ι × ι → R) : ∑ q, f q = f (default, default) :=
      Fintype.sum_eq_single _ fun q hq ↦ absurd (Subsingleton.elim q _) hq
    rw [dotProduct_isotropicTensor_mulVec]
    simp only [dotProduct, hsum, Fintype.sum_unique, Prod.swap_prod_mk]
    ring
  simp only [hform]
  refine ⟨fun h ↦ ?_, fun h ξ ↦ mul_le_mul_of_nonneg_right h ?_⟩
  · simpa [dotProduct] using h 1
  · simpa [dotProduct, ← sq] using Finset.sum_nonneg fun q _ ↦ sq_nonneg (ξ q)

end LinearOrderedField

end TauCeti.PDE
