/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.MonomialRelations
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.JacobianMinor
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.NumberTheory.Height.Arakelov.BombieriVaaler
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Covolume

/-!
# Short integer equations satisfied by a tuple of a number field

Let `K` be a number field of degree `n` and `κ : σ → 𝓞 K` a tuple of algebraic integers, with `σ`
finite of cardinality `r`, all of house at most `C ≥ 1`. Suppose that every element of `K` is the
value at `κ` of a rational polynomial of total degree at most `d`. The integer polynomials of total
degree at most `d` vanishing at `κ` then form, in the coordinates given by their coefficients at
the `M = (d + r choose r)` monomials of degree at most `d`, a lattice `L` of rank `ℓ = M - n`.
Its covolume is at most `√((M (C ^ d) ^ 2) ^ n) / √|disc K|`
(`TauCeti.NumberField.covolume_intLattice_monomialRelations_le`).

Minkowski's second theorem for the sup norm, which by Vaaler's cube-slicing inequality loses no
constant, gives `ℓ` linearly independent vectors of `L` whose sup norms (largest absolute
coefficients) have product at most this covolume
(`Submodule.exists_linearIndependent_intPoints_prod_norm_le`); we order them by sup norm
(`TauCeti.NumberField.exists_linearIndependent_intPoints_monomialRelations_prod_norm_le`). Every
nonzero integer vector has sup norm at least `1`, so the `i`-th of them, raised to the power
`ℓ - i`, is at most the product. Keeping the first `ℓ + 1 - n` of them, for which `ℓ - i ≥ n`,
gives `ℓ + 1 - n` linearly independent integer polynomials of total degree at most `d` vanishing
at `κ`, all of whose coefficients have absolute value at most `√M · C ^ d`
(`TauCeti.NumberField.exists_linearIndependent_aeval_eq_zero_abs_coeff_le`). Integer vectors
independent over `ℤ` stay independent over `ℂ`, and the complex span of `L` is the space of complex
polynomials of total degree at most `d` vanishing at every conjugate of `κ`
(`TauCeti.NumberField.span_intPoints_monomialRelations_eq_ker`), of dimension `ℓ`. So when
`ℓ + 1 ≥ n` the relations kept span a subspace of codimension `n - 1` in it. Suppose the
conjugate points of `κ` are well poised in degree `d`. Then this whole space of complex
relations maps onto the joint gradients at all conjugate points; the relations kept need not,
but since their span has codimension smaller than `n`, some `r` of them have a common Jacobian
minor nonzero at every conjugate of `κ`
(`TauCeti.NumberField.exists_aeval_jacobian_comp_ne_zero_of_wellPoised`). This gives `r` integer
equations of total degree at most `d` with coefficients at most `√M · C ^ d`, vanishing at `κ`
and with Jacobian determinant nonzero at `κ`
(`TauCeti.NumberField.exists_aeval_eq_zero_aeval_jacobian_ne_zero_abs_coeff_le`): the equations
of Couveignes' small model of `K`.

Couveignes measures the relations with the Euclidean norm of their coefficients and obtains the
coefficient bound `ℓ ^ (ℓ / (2n)) · √M · C ^ d`; the sup-norm form of Minkowski's second theorem
removes the factor `ℓ ^ (ℓ / (2n))`.

For example, for `κ = √5` in `ℚ(√5)` and `d = 2`, `M = 3` and `ℓ = 1`, and `ℓ + 1 - n = 0`: no
relation is kept. For `d = 3` the lattice `L` has rank `2`, and one relation is kept, with
coefficients at most `2 · 5 ^ (3 / 2)`; `X ^ 2 - 5` is such a relation.

## Main results

* `TauCeti.NumberField.exists_linearIndependent_intPoints_monomialRelations_prod_norm_le`: `ℓ`
  linearly independent integer relations of total degree at most `d`, in coefficient coordinates,
  ordered by sup norm, with product of sup norms at most `√((M (C ^ d) ^ 2) ^ n) / √|disc K|`.
* `TauCeti.NumberField.exists_linearIndependent_aeval_eq_zero_abs_coeff_le`: `ℓ + 1 - n`
  linearly independent integer polynomials of total degree at most `d` vanishing at `κ`, with
  coefficients at most `√M · C ^ d` in absolute value.
* `TauCeti.NumberField.exists_aeval_eq_zero_aeval_jacobian_ne_zero_abs_coeff_le`: when the
  conjugate points of `κ` are well poised in degree `d`, `r` such integer polynomials, with
  Jacobian determinant nonzero at `κ`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3,
  pp. 494–495.
* E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11–32.
-/

public section

open Module MvPolynomial NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {κ : σ → 𝓞 K} {d : ℕ} {C : ℝ}

/-- **Independent short relations.** Let `κ` be a tuple of algebraic integers of house at most
`C ≥ 1` such that every element of `K` is the value at `κ` of a rational polynomial of total degree
at most `d`, and let `M = (d + |σ| choose |σ|)`. Then there are `M - [K : ℚ]` linearly independent
coefficient vectors of integer polynomials of total degree at most `d` vanishing at `κ`, with
nondecreasing sup norms (largest absolute coefficient) whose product is at most
`√((M (C ^ d) ^ 2) ^ [K : ℚ]) / √|disc K|`. They need not form a `ℤ`-basis of the lattice of all
such relations. -/
theorem exists_linearIndependent_intPoints_monomialRelations_prod_norm_le (hC : 1 ≤ C)
    (hκ : ∀ j, house (κ j : K) ≤ C)
    (h : (restrictTotalDegree σ ℚ d).map (aeval fun j ↦ (κ j : K)).toLinearMap = ⊤) :
    ∃ z : Fin ((d + Fintype.card σ).choose (Fintype.card σ) - finrank ℚ K) →
        {s : σ →₀ ℕ // s.degree ≤ d} → ℤ,
      (∀ i, z i ∈ (monomialRelations (fun j ↦ (κ j : K)) d).intPoints) ∧
      LinearIndependent ℤ z ∧ Monotone (fun i ↦ ‖z i‖) ∧
      ∏ i, ‖z i‖ ≤
        √(((d + Fintype.card σ).choose (Fintype.card σ) * (C ^ d) ^ 2) ^ finrank ℚ K) /
          √|(discr K : ℝ)| := by
  rw [← finrank_monomialRelations h]
  -- The height of a subspace of `ℚ^ι` is defined through an ordering of `ι`; any one will do.
  let : LinearOrder {s : σ →₀ ℕ // s.degree ≤ d} :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  set V := monomialRelations (fun j ↦ (κ j : K)) d
  obtain ⟨z, hz, hzV, -, hzle⟩ := V.exists_linearIndependent_intPoints_prod_norm_le
  -- Sort the relations by sup norm.
  let e := Tuple.sort fun i ↦ ‖z i‖
  refine ⟨z ∘ e, fun i ↦ hzV _, hz.comp e e.injective, Tuple.monotone_sort fun i ↦ ‖z i‖, ?_⟩
  calc ∏ i, ‖(z ∘ e) i‖ = ∏ i, ‖z i‖ := Equiv.prod_comp e fun i ↦ ‖z i‖
    _ ≤ V.subspaceHeight := hzle
    _ = ZLattice.covolume V.intLattice := (V.covolume_intLattice).symm
    _ ≤ _ := covolume_intLattice_monomialRelations_le hC hκ h

omit [DecidableEq σ] in
/-- **Short equations for a tuple of a number field** (Couveignes). Let `κ` be a tuple of
algebraic integers of house at most `C ≥ 1` such that every element of `K` is the value at `κ` of a
rational polynomial of total degree at most `d`. Put `n = [K : ℚ]`, `M = (d + |σ| choose |σ|)` and
`ℓ = M - n`. Then there are `ℓ + 1 - n` linearly independent integer polynomials of total degree at
most `d` vanishing at `κ`, all of whose coefficients have absolute value at most `√M * C ^ d`. -/
theorem exists_linearIndependent_aeval_eq_zero_abs_coeff_le (hC : 1 ≤ C)
    (hκ : ∀ j, house (κ j : K) ≤ C)
    (h : (restrictTotalDegree σ ℚ d).map (aeval fun j ↦ (κ j : K)).toLinearMap = ⊤) :
    ∃ E : Fin ((d + Fintype.card σ).choose (Fintype.card σ) - finrank ℚ K + 1 - finrank ℚ K) →
        MvPolynomial σ ℤ,
      LinearIndependent ℤ E ∧ (∀ i, (E i).totalDegree ≤ d) ∧
      (∀ i, aeval (fun j ↦ (κ j : K)) (E i) = 0) ∧
      ∀ i s, |((E i).coeff s : ℝ)| ≤
        √((d + Fintype.card σ).choose (Fintype.card σ)) * C ^ d := by
  classical
  set n := finrank ℚ K
  set M := (d + Fintype.card σ).choose (Fintype.card σ)
  obtain ⟨z, hzV, hz, hmono, hprod⟩ :=
    exists_linearIndependent_intPoints_monomialRelations_prod_norm_le hC hκ h
  have hn : 0 < n := finrank_pos
  have hk : M - n + 1 - n ≤ M - n := by omega
  have hB : 0 ≤ √(M : ℝ) * C ^ d := by positivity
  -- The product of the sup norms is at most `(√M * C ^ d) ^ n`, so the relations kept, each
  -- starting a tail of at least `n` relations, have sup norm at most `√M * C ^ d`.
  have hprod' : ∏ j, ‖z j‖ ≤ (√(M : ℝ) * C ^ d) ^ n := by
    have hdisc : 1 ≤ √|(discr K : ℝ)| := by
      rw [Real.one_le_sqrt, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero K)
    have hpow : ((M : ℝ) * (C ^ d) ^ 2) ^ n = ((√(M : ℝ) * C ^ d) ^ n) ^ 2 := by
      conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)]
      ring
    calc ∏ j, ‖z j‖ ≤ √(((M : ℝ) * (C ^ d) ^ 2) ^ n) / √|(discr K : ℝ)| := hprod
      _ ≤ √(((M : ℝ) * (C ^ d) ^ 2) ^ n) := div_le_self (Real.sqrt_nonneg _) hdisc
      _ = (√(M : ℝ) * C ^ d) ^ n := by rw [hpow, Real.sqrt_sq (by positivity)]
  have hshort (i : Fin (M - n + 1 - n)) : ‖z (Fin.castLE hk i)‖ ≤ √(M : ℝ) * C ^ d :=
    Fin.le_of_prod_le_pow_of_monotone (fun i ↦ TauCeti.one_le_pi_norm_iff_ne_zero.2 (hz.ne_zero i))
      hmono hB hn.ne' hprod' (by simp only [Fin.val_castLE]; omega)
  -- The polynomial with coefficient vector `y`.
  let P (y : {s : σ →₀ ℕ // s.degree ≤ d} → ℤ) : restrictTotalDegree σ ℤ d :=
    (basisRestrictTotalDegree σ ℤ d).equivFun.symm y
  have hcoeff (y) (s : {s : σ →₀ ℕ // s.degree ≤ d}) : (P y : MvPolynomial σ ℤ).coeff s = y s :=
    coeff_basisRestrictTotalDegree_equivFun_symm d y s
  refine ⟨fun i ↦ P (z (Fin.castLE hk i)), ?_, fun i ↦ ?_, fun i ↦ ?_, fun i s ↦ ?_⟩
  · exact (hz.comp _ (Fin.castLE_injective hk)).map'
      ((restrictTotalDegree σ ℤ d).subtype ∘ₗ (basisRestrictTotalDegree σ ℤ d).equivFun.symm)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp (LinearEquiv.injective _)))
  · exact (mem_restrictTotalDegree σ d _).1 (P _).property
  · exact (mem_intPoints_monomialRelations_iff _ d (P _)).1 (by simpa only [hcoeff] using hzV _)
  · by_cases hs : s.degree ≤ d
    · have hle := norm_le_pi_norm (z (Fin.castLE hk i)) ⟨s, hs⟩
      rw [Int.norm_eq_abs, ← hcoeff (z (Fin.castLE hk i)) ⟨s, hs⟩] at hle
      exact hle.trans (hshort i)
    · rw [coeff_eq_zero_of_mem_restrictTotalDegree (P _).property (not_le.1 hs), Int.cast_zero,
        abs_zero]
      exact hB

/-- **Short equations with a nonzero Jacobian** (Couveignes). Let `κ` be a tuple of algebraic
integers of house at most `C ≥ 1`, indexed by a finite type `σ`, whose conjugate points
`(τ (κ j))_j`, `τ : K →+* ℂ`, are well poised in degree `d`: values and first partial derivatives at
them can be prescribed by complex polynomials of total degree at most `d`. Then there are `|σ|`
integer polynomials `E j` in the variables `σ`, of total degree at most `d` and with all
coefficients at most `√M * C ^ d` in absolute value, where `M = (d + |σ| choose |σ|)`, which vanish
at `κ` and whose Jacobian determinant `det (∂(E i)/∂X_j)` is nonzero at `κ`. Its image under every
embedding `K →+* ℂ` is then nonzero too. -/
theorem exists_aeval_eq_zero_aeval_jacobian_ne_zero_abs_coeff_le (hC : 1 ≤ C)
    (hκ : ∀ j, house (κ j : K) ≤ C) (h : WellPoised (fun (τ : K →+* ℂ) j ↦ τ (κ j : K)) d) :
    ∃ E : σ → MvPolynomial σ ℤ,
      (∀ i, (E i).totalDegree ≤ d) ∧ (∀ i, aeval (fun j ↦ (κ j : K)) (E i) = 0) ∧
      (∀ i s, |((E i).coeff s : ℝ)| ≤
        √((d + Fintype.card σ).choose (Fintype.card σ)) * C ^ d) ∧
      aeval (fun j ↦ (κ j : K)) (jacobian E) ≠ 0 := by
  -- Keep `ℓ + 1 - n` short relations, where `ℓ = M - n`; they span a subspace of codimension
  -- `min ℓ (n - 1) < n` in the space of all relations.
  obtain ⟨F, hFli, hFdeg, hFzero, hFcoeff⟩ := exists_linearIndependent_aeval_eq_zero_abs_coeff_le
    hC hκ (map_aeval_restrictTotalDegree_eq_top_of_wellPoised h)
  obtain ⟨e, he⟩ := exists_aeval_jacobian_comp_ne_zero_of_wellPoised h hFli hFdeg hFzero (by
    have : 0 < finrank ℚ K := finrank_pos
    simp only [Fintype.card_fin]
    omega)
  exact ⟨F ∘ e, fun i ↦ hFdeg _, fun i ↦ hFzero _, fun i ↦ hFcoeff _, he⟩

end TauCeti.NumberField
