/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Finite image and diagonal translation witnesses for representations of `SL₂(ℤ)`

Three properties of a representation `ρ` of `SL₂(ℤ)` are related by forward implications:
if the principal congruence subgroup `Γ(L)` lies in the kernel of `ρ`, then `ρ` has finite image
(`TauCeti.Modular.finite_range_of_gamma_le_ker`), and then every `ρ g`, in particular the image
of the translation `T`, has finite order (`TauCeti.Modular.isOfFinOrder_of_finite_range`).

A complex matrix `B` with `B ^ N = 1` for some `N ≥ 1` has a *diagonal translation witness*: an
invertible matrix `E` with `E⁻¹ B E = diag(exp(2πi a_j / N))` for natural numbers `a_j < N`
(`TauCeti.Modular.exists_inv_mul_mul_eq_diagonal_exp`). An exponent `r` of a nonzero eigenvalue
`λ = exp(2πi r)` is determined modulo `ℤ`, and it has a unique representative with real part in
`[0, 1)` (`TauCeti.Modular.existsUnique_re_mem_Ico_exp_eq`).

## Main results

* `TauCeti.Modular.finite_range_of_gamma_le_ker`: `Γ(L) ≤ ker ρ` gives finite image.
* `TauCeti.Modular.isOfFinOrder_of_finite_range`: finite image gives elements of finite order.
* `Module.End.exists_basis_apply_eq_exp_smul`: an endomorphism `f` with `f ^ N = 1` is diagonal
  in a basis, with eigenvalues `exp(2πi a_j / N)`.
* `TauCeti.Modular.exists_inv_mul_mul_eq_diagonal_exp`: the diagonal translation witness.
* `TauCeti.Modular.exists_inv_mul_mul_eq_diagonal_exp_of_gamma_le_ker`: kernel containment gives
  a diagonal translation witness for `ρ(T)`.
* `TauCeti.Modular.existsUnique_re_mem_Ico_exp_eq`: the normalized exponent.

## References

* K. Conrad, *SL(2, Z)*, Theorem 3.2 and Corollary 3.4.
-/

public section

open Complex Matrix Module Real CongruenceSubgroup

open scoped MatrixGroups

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Endomorphisms of finite order are diagonal with root-of-unity eigenvalues**: if
`f ^ N = 1` with `N ≠ 0`, some basis diagonalizes `f` with eigenvalues `exp(2πi a_j / N)`, where
`a_j < N` are natural numbers. -/
theorem exists_basis_apply_eq_exp_smul {f : End ℂ V} {N : ℕ} (hN : N ≠ 0) (hf : f ^ N = 1) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ℕ), (∀ j, a j < N) ∧
      ∀ j, f (b j) = exp (2 * π * I * (a j / N)) • b j := by
  have := NeZero.mk hN
  have hζ := isPrimitiveRoot_exp N hN
  obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul_of_pow_eq_one hζ hf
  choose a ha had using fun j ↦ hζ.eq_pow_of_pow_eq_one (hd j)
  refine ⟨b, a, ha, fun j ↦ ?_⟩
  rw [hb, ← had, ← Complex.exp_natCast_mul]
  congr 2
  ring

end Module.End

namespace TauCeti.Modular

/-- **Kernel containment gives finite image.** If the principal congruence subgroup `Γ(L)`, with
`L ≥ 1`, lies in the kernel of a homomorphism `ρ` from `SL₂(ℤ)`, then `ρ` has finite image:
the kernel of `ρ` has finite index, as `Γ(L)` does. -/
theorem finite_range_of_gamma_le_ker {G : Type*} [Group G] {L : ℕ} [NeZero L]
    (ρ : SL(2, ℤ) →* G) (h : Gamma L ≤ ρ.ker) : (Set.range ρ).Finite := by
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le h
  have : Finite ρ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  rw [← MonoidHom.coe_range]
  exact Set.toFinite _

/-- **Finite image gives finite order**: every element of a finite image of a group has finite
order. -/
theorem isOfFinOrder_of_finite_range {G H : Type*} [Group G] [Group H] (ρ : G →* H)
    (h : (Set.range ρ).Finite) (g : G) : IsOfFinOrder (ρ g) := by
  have : Finite ρ.range := h.to_subtype
  exact ρ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (ρ.rangeRestrict g))

/-- **The diagonal translation witness.** A complex matrix `B` with `B ^ N = 1` for some `N ≥ 1`
has an invertible eigenbasis matrix `E` with `E⁻¹ B E = diag(exp(2πi a_j / N))`, for natural
numbers `a_j < N`. -/
theorem exists_inv_mul_mul_eq_diagonal_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {N : ℕ} (hN : N ≠ 0) (hB : B ^ N = 1) :
    ∃ (E : GL ι ℂ) (a : ι → ℕ), (∀ j, a j < N) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * B * E = diagonal fun j ↦ exp (2 * π * I * (a j / N)) := by
  have hf : B.mulVecLin ^ N = 1 := by rw [← mulVecLin_pow, hB, mulVecLin_one, End.one_eq_id]
  obtain ⟨b₀, a₀, ha₀, hb₀⟩ := End.exists_basis_apply_eq_exp_smul hN hf
  -- Index the eigenbasis by `ι`.
  let e : Fin (finrank ℂ (ι → ℂ)) ≃ ι :=
    (Fintype.equivFinOfCardEq (finrank_fintype_fun_eq_card ℂ).symm).symm
  let b := b₀.reindex e
  set s := Pi.basisFun ℂ ι
  refine ⟨⟨s.toMatrix b, b.toMatrix s, s.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip s⟩, fun j ↦ a₀ (e.symm j), fun j ↦ ha₀ _, ?_⟩
  have hdiag : LinearMap.toMatrix b b (B.mulVecLin) =
      diagonal fun j ↦ exp (2 * π * I * (a₀ (e.symm j) / N)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.reindex_apply, hb₀, ← Basis.reindex_apply, map_smul,
      Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, diagonal_apply]
    split_ifs with h h' h' <;> simp_all [eq_comm]
  have key := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b) (b' := s)
    (c := b) (c' := s) (B.mulVecLin)
  rwa [LinearMap.toMatrix_eq_toMatrix', toMatrix'_mulVecLin, hdiag] at key

/-- **A translation witness from kernel containment.** If `Γ(L) ≤ ker ρ` for a matrix
representation `ρ` of `SL₂(ℤ)` and some `L ≥ 1`, then the translation `ρ(T)` has finite order
`N ≥ 1` and a diagonal translation witness `E⁻¹ ρ(T) E = diag(exp(2πi a_j / N))`, `a_j < N`. -/
theorem exists_inv_mul_mul_eq_diagonal_exp_of_gamma_le_ker {ι : Type*} [Fintype ι]
    [DecidableEq ι] {L : ℕ} [NeZero L] (ρ : SL(2, ℤ) →* GL ι ℂ) (h : Gamma L ≤ ρ.ker) :
    ∃ N ≠ 0, ∃ (E : GL ι ℂ) (a : ι → ℕ), (∀ j, a j < N) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * (E : Matrix ι ι ℂ) =
        diagonal fun j ↦ exp (2 * π * I * (a j / N)) := by
  obtain ⟨N, hN, hpow⟩ := (isOfFinOrder_of_finite_range ρ (finite_range_of_gamma_le_ker ρ h)
    ModularGroup.T).exists_pow_eq_one
  refine ⟨N, hN.ne', exists_inv_mul_mul_eq_diagonal_exp hN.ne' ?_⟩
  rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]

/-- **The normalized exponent.** A nonzero complex number `λ` is `exp(2πi r)` for a unique
complex `r` with real part in `[0, 1)`; the other exponents are its translates by integers. -/
theorem existsUnique_re_mem_Ico_exp_eq {z : ℂ} (hz : z ≠ 0) :
    ∃! r : ℂ, r.re ∈ Set.Ico 0 1 ∧ exp (2 * π * I * r) = z := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  set r₀ := log z / (2 * π * I)
  refine ⟨r₀ - ⌊r₀.re⌋, ⟨?_, ?_⟩, fun r ⟨hr, hrz⟩ ↦ ?_⟩
  · simp only [sub_re, intCast_re]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rw [mul_sub, Complex.exp_sub, mul_div_cancel₀ _ hπ, exp_log hz, mul_comm _ (⌊r₀.re⌋ : ℂ),
      exp_int_mul_two_pi_mul_I, div_one]
  -- Two exponents of `z` differ by an integer `n`, and their real parts lie in `[0, 1)`.
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hrz.trans (by
    rw [mul_div_cancel₀ _ hπ, exp_log hz] : z = exp (2 * π * I * r₀)))
  have hr' : r = r₀ + n := by
    apply mul_left_cancel₀ hπ
    rw [hn]
    ring
  rw [hr'] at hr ⊢
  simp only [add_re, intCast_re] at hr
  have : ⌊r₀.re⌋ = -n := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hr.1, hr.2]
  rw [this]
  push_cast
  ring

end TauCeti.Modular
