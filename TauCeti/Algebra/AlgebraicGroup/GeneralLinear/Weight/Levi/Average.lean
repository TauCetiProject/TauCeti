/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Conjugation

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
import TauCeti.RepresentationTheory.Subrepresentation.TraceCongruence
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.JetPairing.Multinomial

/-!
# An invariant average on polynomials in the entries of a matrix

Let `ι : W → O` be a ring homomorphism from a local ring to a valuation domain of characteristic
zero in which the prime `p` is not a unit, and let `τ` label the indices of `n × n` matrices. The
Levi subgroup `L_τ(W)` acts on the polynomials `ψ` in the entries of the generic matrix `X` over
`O` by conjugation, `ψ ↦ ψ(ι(g)⁻¹ * X * ι(g))`. Weigh the indices by `ρ` and call a monomial
*bad* if its row weight `∑ γ (i, j) • ρ i` exceeds a threshold `t`.

`TauCeti.GeneralLinear.exists_invariantAverage` constructs, when `D < p ^ f` and the residue field
of `W` has at least `D + Fintype.card n` elements, a linear form `I` on these polynomials that is
invariant under the conjugation action, vanishes on the bad monomials, and agrees modulo an ideal
`J` with `p ^ ((Fintype.card n)² f)` times evaluation at the identity matrix on every polynomial
of degree at most `D` all of whose conjugates have their bad coefficients in `J`. The scaled
evaluation at the identity is invariant but does not vanish on the bad monomials; the form `I`
trades exact agreement with it for this vanishing.

## Implementation notes

The multinomial adjoint weights `w` of `Nat.Prime.exists_multinomial_adjoint_weights` turn a
polynomial `ψ` of degree `d` into the form `φ ↦ ⟨ψ, φ⟩_w`, whose block Schur map
`TauCeti.GeneralLinear.blockSchurMap`, transposed, is an operator `ψ♯` on the `d`-th tensor power
`U` of `O ^ n`. For `d ≤ D` its trace is `p ^ ((card n)² f)` times the value at the identity matrix
of the part of degree `d` of `ψ`, and by adjointness conjugating `ψ` by `g` conjugates `ψ♯` by the
Kronecker power of `ι(g)`. In degree `d ≤ D` the form `I` is the trace of `ψ♯` on `U` minus its
trace on the submodule `U₊` generated under the Schur algebra by the basis tensors of large weight.
Since the Kronecker powers of the points of `L_τ(W)` span the Schur algebra
(`TauCeti.GeneralLinear.span_kroneckerPower_leviSubgroup_eq_range`), `U₊` is stable under these
powers and under every `ψ♯`, which gives the invariance; a bad monomial `γ` has `γ♯` with image in
`U₊`, so `I` vanishes on it; and if all conjugates of `ψ` have their bad coefficients in `J`, then
`ψ♯` maps `U₊` into `J • U₊`, so its trace there lies in `J`
(`Subrepresentation.exists_trace_restrict_mem_of_forall_conj_apply_mem`). Over a valuation
domain `U₊`, finitely generated and torsion-free, is free, so these traces behave as expected.

## References

This follows `New.Average.exists_isAverage` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(Apache 2.0, Copyright 2026 Anthropic, PBC), where `U₊` is generated under the Schur algebra in
the same way. The Schur algebra of a general linear group is due to Green, *Polynomial
representations of `GL_n`* (1980); that the group points span it in low degree is in Benson and
Doty, *Schur–Weyl duality over finite fields* (2009).
-/

public section

open Matrix MvPolynomial Module Finset

namespace TauCeti.GeneralLinear

noncomputable section

variable {n α O : Type*} [DecidableEq α] [CommRing O] (τ : n → α)

/-! ### The operators `ψ♯` -/

section Sharp

variable (w : (n × n →₀ ℕ) → O) (d : ℕ)

/-- The operator `ψ♯` on the `d`-th tensor power of `O ^ n`: the transposed block Schur map of
the form `φ ↦ ⟨ψ, φ⟩_w` on the polynomials of degree `d`. -/
private def sharp : MvPolynomial (n × n) O →ₗ[O] Matrix (Fin d → n) (Fin d → n) O :=
  (transposeLinearEquiv _ _ O O).toLinearMap ∘ₗ blockSchurMap τ d ∘ₗ
    (homogeneousSubmodule (n × n) O d).subtype.dualMap ∘ₗ monomialDiagonalPairing w

private theorem sharp_eq (ψ : MvPolynomial (n × n) O) :
    sharp τ w d ψ =
      (blockSchurMap τ d (monomialDiagonalPairing w ψ ∘ₗ
        (homogeneousSubmodule (n × n) O d).subtype))ᵀ := (rfl)

/-- The entry `(a, b)` of `ψ♯` is `⟨ψ, ∏ k, X (b k, a k)⟩_w` when each pair lies in a block. -/
private theorem sharp_apply (ψ : MvPolynomial (n × n) O) (a b : Fin d → n) :
    sharp τ w d ψ a b = if ∀ k, τ (b k) = τ (a k) then
      w (∑ k, Finsupp.single (b k, a k) 1) * ψ.coeff (∑ k, Finsupp.single (b k, a k) 1)
      else 0 := by
  rw [sharp_eq, transpose_apply, blockSchurMap_comp_subtype_apply,
    monomialDiagonalPairing_monomial_right, one_mul]

variable [Fintype n] [DecidableEq n]

/-- The column of `(c X^γ)♯` at the basis tensor `b` vanishes unless the row weight of the
monomial `γ` is the weight of `b`. -/
private theorem sharp_monomial_mulVec_single_eq_zero {M : Type*} [AddCommMonoid M] (ρ : n → M)
    {γ : n × n →₀ ℕ} (c : O) {b : Fin d → n}
    (hγ : Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ ≠ ∑ k, ρ (b k)) :
    sharp τ w d (monomial γ c) *ᵥ Pi.single b 1 = 0 := by
  ext a
  rw [mulVec_single_one, col_apply, sharp_apply, Pi.zero_apply, coeff_monomial]
  split_ifs with _ h
  · subst h
    exact (hγ (by simp [map_sum, Finsupp.weight_single])).elim
  · rw [mul_zero]
  · rfl

omit [DecidableEq n] in
/-- The trace of `ψ♯` is `⟨ψ, (∑ i, X (i, i)) ^ d⟩_w`. -/
private theorem trace_sharp (ψ : MvPolynomial (n × n) O) :
    (sharp τ w d ψ).trace = monomialDiagonalPairing w ψ ((∑ i, X (i, i)) ^ d) := by
  rw [sharp_eq, trace_transpose, trace_blockSchurMap_comp_subtype]

/-- If the weight of each monomial of degree at most `D` times its multinomial coefficient is `c`,
the traces of `ψ♯` in the degrees `d ≤ D` add up to `c` times the value of `ψ` at the identity
matrix, for every `ψ` of degree at most `D`. -/
private theorem sum_trace_sharp {c : O} {D : ℕ}
    (hw : ∀ γ : n × n →₀ ℕ, γ.degree ≤ D → (Nat.multinomial univ γ : O) * w γ = c)
    {ψ : MvPolynomial (n × n) O} (hψ : ψ.totalDegree ≤ D) :
    ∑ d ∈ range (D + 1), (sharp τ w d ψ).trace =
      c * eval (fun ij : n × n ↦ (1 : Matrix n n O) ij.1 ij.2) ψ := by
  have htr : (∑ i, X (i, i) : MvPolynomial (n × n) O) =
      ∑ ij : n × n, (1 : Matrix n n O) ij.1 ij.2 • X ij := by
    simp [Fintype.sum_prod_type, Matrix.one_apply, ite_smul]
  -- On a monomial only the degree `d = γ.degree` contributes, by the multinomial theorem.
  have hmono (γ : n × n →₀ ℕ) (a : O) (hγ : γ.degree ≤ D) :
      ∑ d ∈ range (D + 1), (sharp τ w d (monomial γ a)).trace =
        c * eval (fun ij : n × n ↦ (1 : Matrix n n O) ij.1 ij.2) (monomial γ a) := by
    simp only [trace_sharp, monomialDiagonalPairing_monomial_left, htr,
      coeff_linearCombination_X_pow_of_fintype, eval_monomial]
    have hsum : γ.sum (fun _ m ↦ m) = γ.degree := (Finsupp.degree_eq_sum γ).symm ▸ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [Finset.sum_eq_single_of_mem γ.degree (mem_range.2 (Nat.lt_succ_of_le hγ))
      (fun d _ hd ↦ by simp [hsum, Ne.symm hd])]
    simp only [hsum, ↓reduceIte]
    rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _), ← hw γ hγ]
    ring
  conv_lhs => rw [ψ.as_sum]
  conv_rhs => rw [ψ.as_sum]
  simp only [map_sum, Matrix.trace_sum, mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ hγ ↦ hmono γ _ ((le_totalDegree hγ).trans hψ)

/-- If the substitutions by a matrix and by its transpose are adjoint for `⟨·, ·⟩_w`, conjugating
`ψ` by a Levi element `g`, `ψ ↦ ψ(g⁻¹ * X * g)`, conjugates `ψ♯` by the Kronecker power of `g`. -/
private theorem sharp_mvPolynomialMatrixRep
    (hw : ∀ (A : Matrix (n × n) (n × n) O) (P Q : MvPolynomial (n × n) O),
      monomialDiagonalPairing w P (linearSubst A Q) =
        monomialDiagonalPairing w (linearSubst Aᵀ P) Q)
    {g : GL n O} (hg : g ∈ leviSubgroup τ O) (ψ : MvPolynomial (n × n) O) :
    sharp τ w d (mvPolynomialMatrixRep O n (g, g) ψ) =
      (g : Matrix n n O).kroneckerPower (Fin d) * sharp τ w d ψ *
        (↑g⁻¹ : Matrix n n O).kroneckerPower (Fin d) := by
  set h : GL n O := (GeneralLinearGroup.transposeMulEquiv n g).unop
  have hcoe : (h : Matrix n n O) = (g : Matrix n n O)ᵀ := by simp [h]
  have hcoe' : (↑h⁻¹ : Matrix n n O) = (↑g⁻¹ : Matrix n n O)ᵀ := by
    simp [h, Matrix.transpose_nonsing_inv]
  -- Adjointness moves the conjugation by `g` to the conjugation by `gᵀ` on the other side.
  have hpair : monomialDiagonalPairing w (mvPolynomialMatrixRep O n (g, g) ψ) =
      monomialDiagonalPairing w ψ ∘ₗ mvPolynomialMatrixRep O n (h, h) := by
    refine LinearMap.ext fun φ ↦ ?_
    rw [LinearMap.comp_apply, mvPolynomialMatrixRep_apply, mvPolynomialMatrixRep_apply,
      mvPolynomialSubst_eq_linearSubst, mvPolynomialSubst_eq_linearSubst, hw, hcoe, hcoe',
      ← kroneckerMap_transpose, transpose_transpose, transpose_transpose]
  rw [sharp_eq, sharp_eq, hpair, LinearMap.comp_assoc,
    blockSchurMap_comp_mvPolynomialMatrixRep τ (transpose_mem_leviSubgroup hg), transpose_mul,
    transpose_mul, transpose_kroneckerPower, transpose_kroneckerPower, hcoe, hcoe',
    transpose_transpose, transpose_transpose, Matrix.mul_assoc]

end Sharp

/-! ### The submodule generated by the basis tensors of large weight -/

section LargeWeight

variable [Fintype n] [DecidableEq n] {M : Type*} [AddCommMonoid M] [LT M] (ρ : n → M) (t : M)
  (d : ℕ)

/-- The column at the basis tensor `b` of the transpose of a matrix, that is, its row `b`. -/
private def transposeCol (b : Fin d → n) :
    Matrix (Fin d → n) (Fin d → n) O →ₗ[O] (Fin d → n) → O where
  toFun A := Aᵀ *ᵥ Pi.single b 1
  map_add' A B := by rw [transpose_add, add_mulVec]
  map_smul' c A := by rw [transpose_smul, smul_mulVec, RingHom.id_apply]

variable (O) in
/-- The submodule `U₊` of the `d`-th tensor power of `O ^ n` generated under the transposed Schur
algebra of the Levi subgroup of `τ` by the basis tensors `b` of weight `∑ k, ρ (b k) > t`. -/
private def largeWeightSubmodule : Submodule O ((Fin d → n) → O) :=
  ⨆ b : {b : Fin d → n // t < ∑ k, ρ (b k)},
    (LinearMap.range (blockSchurMap (R := O) τ d)).map (transposeCol d b)

private instance : Module.Finite O (largeWeightSubmodule O τ ρ t d) :=
  Module.Finite.iff_fg.2 <| Submodule.fg_iSup _ fun _ ↦ by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top.map _).map _

/-- Over a valuation domain `U₊`, finitely generated and torsion-free, is free. -/
private theorem free_largeWeightSubmodule [IsDomain O] [ValuationRing O] :
    Module.Free O (largeWeightSubmodule O τ ρ t d) :=
  have : Module.Flat O (largeWeightSubmodule O τ ρ t d) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
      (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  Module.free_of_flat_of_isLocalRing

private theorem transposeCol_apply (b : Fin d → n) (A : Matrix (Fin d → n) (Fin d → n) O) :
    transposeCol d b A = Aᵀ *ᵥ Pi.single b 1 := (rfl)

variable {τ ρ t d}

/-- The transposed element `Aᵀ` of the Schur algebra maps a basis tensor of large weight into
`U₊`. -/
private theorem transpose_mulVec_single_mem_largeWeightSubmodule
    {A : Matrix (Fin d → n) (Fin d → n) O} (hA : A ∈ LinearMap.range (blockSchurMap τ d))
    {b : Fin d → n} (hb : t < ∑ k, ρ (b k)) :
    Aᵀ *ᵥ Pi.single b 1 ∈ largeWeightSubmodule O τ ρ t d :=
  Submodule.mem_iSup_of_mem (⟨b, hb⟩ : {b : Fin d → n // t < ∑ k, ρ (b k)})
    (Submodule.mem_map_of_mem (f := transposeCol d b) hA)

/-- If the bad coefficients of `ψ` lie in the ideal `J`, then `ψ♯` maps every basis tensor of large
weight into `J • U₊`. -/
private theorem sharp_mulVec_single_mem_smul {w : (n × n →₀ ℕ) → O} {J : Ideal O}
    {ψ : MvPolynomial (n × n) O}
    (hψ : ∀ γ : n × n →₀ ℕ, t < Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ → ψ.coeff γ ∈ J)
    {b : Fin d → n} (hb : t < ∑ k, ρ (b k)) :
    sharp τ w d ψ *ᵥ Pi.single b 1 ∈ J • largeWeightSubmodule O τ ρ t d := by
  rw [ψ.as_sum, map_sum, sum_mulVec]
  refine Submodule.sum_mem _ fun γ _ ↦ ?_
  by_cases hγ : t < Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ
  · rw [← mul_one (ψ.coeff γ), ← smul_eq_mul, ← smul_monomial, map_smul, smul_mulVec]
    refine Submodule.smul_mem_smul (hψ γ hγ) ?_
    rw [sharp_eq]
    exact transpose_mulVec_single_mem_largeWeightSubmodule (LinearMap.mem_range_self _ _) hb
  · rw [sharp_monomial_mulVec_single_eq_zero τ w d ρ _ fun h ↦ hγ (h ▸ hb)]
    exact zero_mem _

variable {W : Type*} [CommRing W] [IsLocalRing W]

/-- If the residue field of `W` is large, the Schur algebra is spanned by the Kronecker powers of
the Levi elements over `O` that come from `W`. -/
private theorem range_blockSchurMap_eq_span (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W)) :
    LinearMap.range (blockSchurMap (R := O) τ d) = Submodule.span O
      ((fun g : GL n W ↦ (↑(GeneralLinearGroup.map ι g) : Matrix n n O).kroneckerPower (Fin d)) ''
        leviSubgroup τ W) := by
  rw [← span_kroneckerPower_leviSubgroup_eq_range τ ι hcard]
  congr 1
  ext A
  simp [Set.mem_image]

omit [DecidableEq n] in
/-- If the residue field of `W` is large, the Schur algebra is closed under multiplication. -/
private theorem mul_mem_range_blockSchurMap (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    {A B : Matrix (Fin d → n) (Fin d → n) O} (hA : A ∈ LinearMap.range (blockSchurMap τ d))
    (hB : B ∈ LinearMap.range (blockSchurMap τ d)) :
    A * B ∈ LinearMap.range (blockSchurMap τ d) := by
  classical
  rw [range_blockSchurMap_eq_span ι hcard] at hA hB ⊢
  -- Products of Kronecker powers of Levi elements are Kronecker powers of their products.
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨h, hh, rfl⟩ := hB
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨g, hg, rfl⟩ := hA
      exact Submodule.subset_span ⟨g * h, mul_mem hg hh, by
        simp only [map_mul, Units.val_mul, kroneckerPower_mul]⟩
    | zero => rw [Matrix.zero_mul]; exact zero_mem _
    | add A A' _ _ hA hA' => rw [Matrix.add_mul]; exact add_mem hA hA'
    | smul c A _ hA => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hA
  | zero => rw [Matrix.mul_zero]; exact zero_mem _
  | add B B' _ _ hB hB' => rw [Matrix.mul_add]; exact add_mem hB hB'
  | smul c B _ hB => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hB

omit [IsLocalRing W] in
/-- The Kronecker power of `ι(gᵀ)` is the transpose of that of `ι(g)`. -/
private theorem kroneckerPower_map_transpose (ι : W →+* O) (g : GL n W) :
    (↑(GeneralLinearGroup.map ι (GeneralLinearGroup.transposeMulEquiv n g).unop) :
      Matrix n n O).kroneckerPower (Fin d) =
      ((↑(GeneralLinearGroup.map ι g) : Matrix n n O).kroneckerPower (Fin d))ᵀ := by
  simp [transpose_map]

/-- If the residue field of `W` is large, the transpose of every element of the Schur algebra
keeps `U₊`. -/
private theorem transpose_mulVec_mem_largeWeightSubmodule (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    {B : Matrix (Fin d → n) (Fin d → n) O} (hB : B ∈ LinearMap.range (blockSchurMap τ d))
    {v : (Fin d → n) → O} (hv : v ∈ largeWeightSubmodule O τ ρ t d) :
    Bᵀ *ᵥ v ∈ largeWeightSubmodule O τ ρ t d := by
  refine (iSup_le fun b ↦ Submodule.map_le_iff_le_comap.2 fun A hA ↦ ?_ :
    largeWeightSubmodule O τ ρ t d ≤ (largeWeightSubmodule O τ ρ t d).comap Bᵀ.mulVecLin) hv
  rw [Submodule.mem_comap, transposeCol_apply, Submodule.mem_comap, mulVecLin_apply,
    mulVec_mulVec, ← transpose_mul]
  exact transpose_mulVec_single_mem_largeWeightSubmodule
    (mul_mem_range_blockSchurMap ι hcard hA hB) b.property

/-- If the residue field of `W` is large, the Kronecker powers of the Levi elements keep `U₊`. -/
private theorem kroneckerPower_mulVec_mem_largeWeightSubmodule (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    {g : GL n W} (hg : g ∈ leviSubgroup τ W) {v : (Fin d → n) → O}
    (hv : v ∈ largeWeightSubmodule O τ ρ t d) :
    (↑(GeneralLinearGroup.map ι g) : Matrix n n O).kroneckerPower (Fin d) *ᵥ v ∈
      largeWeightSubmodule O τ ρ t d := by
  have hB : (↑(GeneralLinearGroup.map ι (GeneralLinearGroup.transposeMulEquiv n g).unop) :
      Matrix n n O).kroneckerPower (Fin d) ∈ LinearMap.range (blockSchurMap τ d) := by
    rw [range_blockSchurMap_eq_span ι hcard]
    exact Submodule.subset_span ⟨_, transpose_mem_leviSubgroup hg, rfl⟩
  simpa only [kroneckerPower_map_transpose ι, transpose_transpose] using
    transpose_mulVec_mem_largeWeightSubmodule ι hcard hB hv

/-- If the residue field of `W` is large, `U₊` is spanned by the images of the basis tensors of
large weight under the Kronecker powers of the Levi elements: it lies in every submodule that
contains them. -/
private theorem largeWeightSubmodule_le (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    {N : Submodule O ((Fin d → n) → O)}
    (hN : ∀ g ∈ leviSubgroup τ W, ∀ b : Fin d → n, t < ∑ k, ρ (b k) →
      (↑(GeneralLinearGroup.map ι g) : Matrix n n O).kroneckerPower (Fin d) *ᵥ Pi.single b 1 ∈ N) :
    largeWeightSubmodule O τ ρ t d ≤ N := by
  refine iSup_le fun b ↦ Submodule.map_le_iff_le_comap.2 ?_
  rw [range_blockSchurMap_eq_span ι hcard, Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  simpa only [SetLike.mem_coe, Submodule.mem_comap, transposeCol_apply,
    ← kroneckerPower_map_transpose ι] using hN _ (transpose_mem_leviSubgroup hg) b b.property

omit [IsLocalRing W] in
/-- The Kronecker powers of `ι(g⁻¹)` and `ι(g)` are inverse. -/
private theorem kroneckerPower_inv_mul_kroneckerPower (ι : W →+* O) (g : GL n W) :
    (↑(GeneralLinearGroup.map ι g⁻¹) : Matrix n n O).kroneckerPower (Fin d) *
      (↑(GeneralLinearGroup.map ι g) : Matrix n n O).kroneckerPower (Fin d) = 1 := by
  rw [← kroneckerPower_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    kroneckerPower_one]

variable (τ d) in
omit [IsLocalRing W] in
/-- The Levi subgroup of `τ` acts on the `d`-th tensor power of `O ^ n` through the Kronecker
powers of the images of its elements under `ι`. -/
private def leviRep (ι : W →+* O) : Representation O (leviSubgroup τ W) ((Fin d → n) → O) where
  toFun g := ((↑(GeneralLinearGroup.map ι (g : GL n W)) : Matrix n n O).kroneckerPower
    (Fin d)).mulVecLin
  map_one' := by
    ext v
    simp [kroneckerPower_one]
  map_mul' g h := by
    ext v
    simp [kroneckerPower_mul]

variable (τ ρ t) in
/-- If the residue field of `W` is large, `U₊` is a subrepresentation of the action of the Levi
subgroup. -/
private def largeWeightSubrep (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W)) :
    Subrepresentation (leviRep τ d ι) where
  toSubmodule := largeWeightSubmodule O τ ρ t d
  apply_mem_toSubmodule g _ hv :=
    kroneckerPower_mulVec_mem_largeWeightSubmodule ι hcard g.property hv

/-- If the residue field of `W` is large, `U₊` is spanned by the translates of the basis tensors
of large weight under the Levi subgroup. -/
private theorem span_leviRep_eq_largeWeightSubmodule (ι : W →+* O)
    (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W)) :
    Submodule.span O (Set.range fun x : leviSubgroup τ W ×
        {v : (Fin d → n) → O | ∃ b : Fin d → n, t < ∑ k, ρ (b k) ∧ Pi.single b 1 = v} ↦
      leviRep τ d ι x.1 x.2) = largeWeightSubmodule O τ ρ t d := by
  refine le_antisymm (Submodule.span_le.2 ?_) (largeWeightSubmodule_le ι hcard fun g hg b hb ↦ ?_)
  · rintro _ ⟨⟨g, _, b, hb, rfl⟩, rfl⟩
    have h1 : (1 : Matrix (Fin d → n) (Fin d → n) O) ∈ LinearMap.range (blockSchurMap τ d) := by
      rw [range_blockSchurMap_eq_span ι hcard]
      exact Submodule.subset_span ⟨1, one_mem _, by simp [kroneckerPower_one]⟩
    refine kroneckerPower_mulVec_mem_largeWeightSubmodule ι hcard g.property ?_
    simpa only [transpose_one, one_mulVec] using
      transpose_mulVec_single_mem_largeWeightSubmodule h1 hb
  · exact Submodule.subset_span ⟨(⟨g, hg⟩, ⟨_, b, hb, rfl⟩), rfl⟩

end LargeWeight

/-! ### The average in one degree -/

section Average

variable [Fintype n] [DecidableEq n] {M : Type*} [AddCommMonoid M] [LT M] (ρ : n → M) (t : M)
  (w : (n × n →₀ ℕ) → O) {d : ℕ} {W : Type*} [CommRing W] [IsLocalRing W] (ι : W →+* O)
  (hcard : ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))

/-- The endomorphism of `U₊` given by a matrix that keeps it. -/
private def restrictMulVec (A : Matrix (Fin d → n) (Fin d → n) O)
    (hA : ∀ v ∈ largeWeightSubmodule O τ ρ t d, A *ᵥ v ∈ largeWeightSubmodule O τ ρ t d) :
    Module.End O (largeWeightSubmodule O τ ρ t d) :=
  A.mulVecLin.restrict fun v hv ↦ by
    rw [mulVecLin_apply]
    exact hA v hv

private theorem coe_restrictMulVec_apply (A : Matrix (Fin d → n) (Fin d → n) O)
    (hA : ∀ v ∈ largeWeightSubmodule O τ ρ t d, A *ᵥ v ∈ largeWeightSubmodule O τ ρ t d)
    (v : largeWeightSubmodule O τ ρ t d) :
    (restrictMulVec τ ρ t A hA v : (Fin d → n) → O) = A *ᵥ v := (rfl)

include ι hcard

/-- `ψ♯` keeps `U₊`, as the transpose of an element of the Schur algebra. -/
private theorem sharp_mulVec_mem_largeWeightSubmodule (ψ : MvPolynomial (n × n) O)
    {v : (Fin d → n) → O} (hv : v ∈ largeWeightSubmodule O τ ρ t d) :
    sharp τ w d ψ *ᵥ v ∈ largeWeightSubmodule O τ ρ t d := by
  rw [sharp_eq]
  exact transpose_mulVec_mem_largeWeightSubmodule ι hcard (LinearMap.mem_range_self _ _) hv

/-- The restriction of `ψ♯` to `U₊`. -/
private def sharpRestrict :
    MvPolynomial (n × n) O →ₗ[O] Module.End O (largeWeightSubmodule O τ ρ t d) where
  toFun ψ := restrictMulVec τ ρ t (sharp τ w d ψ) fun _ hv ↦
    sharp_mulVec_mem_largeWeightSubmodule τ ρ t w ι hcard ψ hv
  map_add' ψ ψ' := by
    ext v
    simp [coe_restrictMulVec_apply, add_mulVec]
  map_smul' c ψ := by
    ext v
    simp [coe_restrictMulVec_apply, smul_mulVec]

private theorem coe_sharpRestrict_apply (ψ : MvPolynomial (n × n) O)
    (v : largeWeightSubmodule O τ ρ t d) :
    (sharpRestrict τ ρ t w ι hcard ψ v : (Fin d → n) → O) = sharp τ w d ψ *ᵥ v := (rfl)

/-- The part of degree `d` of the average: the trace of `ψ♯` minus its trace on `U₊`. -/
private def averagePart : Module.Dual O (MvPolynomial (n × n) O) :=
  traceLinearMap (Fin d → n) O O ∘ₗ sharp τ w d -
    LinearMap.trace O (largeWeightSubmodule O τ ρ t d) ∘ₗ sharpRestrict τ ρ t w ι hcard

private theorem averagePart_apply (ψ : MvPolynomial (n × n) O) :
    averagePart τ ρ t w ι hcard ψ = (sharp τ w d ψ).trace -
      LinearMap.trace O (largeWeightSubmodule O τ ρ t d) (sharpRestrict τ ρ t w ι hcard ψ) :=
  (rfl)

variable {τ ρ t w ι hcard} in
/-- The average in degree `d` is invariant under conjugation by the Levi subgroup. -/
private theorem averagePart_mvPolynomialMatrixRep
    (hw : ∀ (A : Matrix (n × n) (n × n) O) (P Q : MvPolynomial (n × n) O),
      monomialDiagonalPairing w P (linearSubst A Q) =
        monomialDiagonalPairing w (linearSubst Aᵀ P) Q)
    {g : GL n W} (hg : g ∈ leviSubgroup τ W) (ψ : MvPolynomial (n × n) O) :
    averagePart τ ρ t w ι hcard (mvPolynomialMatrixRep O n
      (GeneralLinearGroup.map ι g, GeneralLinearGroup.map ι g) ψ) =
        averagePart τ ρ t w ι hcard ψ := by
  set K := (↑(GeneralLinearGroup.map ι g) : Matrix n n O).kroneckerPower (Fin d)
  set K' := (↑(GeneralLinearGroup.map ι g⁻¹) : Matrix n n O).kroneckerPower (Fin d)
  have hK : K' * K = 1 := kroneckerPower_inv_mul_kroneckerPower ι g
  have hmap : GeneralLinearGroup.map ι g ∈ leviSubgroup τ O :=
    (mem_leviSubgroup τ).2 fun i j hij ↦ by simp [(mem_leviSubgroup τ).1 hg i j hij]
  have hsharp : sharp τ w d (mvPolynomialMatrixRep O n
      (GeneralLinearGroup.map ι g, GeneralLinearGroup.map ι g) ψ) = K * sharp τ w d ψ * K' := by
    rw [sharp_mvPolynomialMatrixRep τ w d hw hmap, ← map_inv]
  -- `K` and `K'` act on `U₊` by mutually inverse endomorphisms, which conjugate `ψ♯`.
  let u := restrictMulVec τ ρ t K fun _ hv ↦
    kroneckerPower_mulVec_mem_largeWeightSubmodule ι hcard hg hv
  let u' := restrictMulVec τ ρ t K' fun _ hv ↦
    kroneckerPower_mulVec_mem_largeWeightSubmodule ι hcard (inv_mem hg) hv
  have hu : u' * u = 1 := by
    ext v
    simp [u, u', coe_restrictMulVec_apply, mulVec_mulVec, hK]
  have hrestrict : sharpRestrict τ ρ t w ι hcard (mvPolynomialMatrixRep O n
      (GeneralLinearGroup.map ι g, GeneralLinearGroup.map ι g) ψ) =
        u * sharpRestrict τ ρ t w ι hcard ψ * u' := by
    ext v
    simp [u, u', coe_restrictMulVec_apply, coe_sharpRestrict_apply, hsharp, mulVec_mulVec,
      Matrix.mul_assoc]
  rw [averagePart_apply, averagePart_apply, hrestrict, LinearMap.trace_mul_cycle, hu, one_mul,
    hsharp, Matrix.trace_mul_cycle, hK, Matrix.one_mul]

variable {τ ρ t w ι hcard} in
/-- The average in degree `d` vanishes on the bad monomials, since `γ♯` has its image in `U₊`. -/
private theorem averagePart_monomial_eq_zero [IsDomain O] [ValuationRing O]
    {γ : n × n →₀ ℕ} (hγ : t < Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ) :
    averagePart τ ρ t w ι hcard (monomial γ 1) = 0 := by
  have := free_largeWeightSubmodule (O := O) τ ρ t d
  set U := largeWeightSubmodule O τ ρ t d
  set A := sharp τ w d (monomial γ 1)
  -- Every column of `γ♯` lies in `U₊`: those of small weight vanish.
  have hcol (b : Fin d → n) : A *ᵥ Pi.single b 1 ∈ U := by
    by_cases hb : t < ∑ k, ρ (b k)
    · rw [show A = _ from sharp_eq τ w d (monomial γ 1)]
      exact transpose_mulVec_single_mem_largeWeightSubmodule (LinearMap.mem_range_self _ _) hb
    · rw [sharp_monomial_mulVec_single_eq_zero τ w d ρ _ fun h ↦ hb (h ▸ hγ)]
      exact zero_mem _
  have hrange : LinearMap.range A.mulVecLin ≤ U := by
    rw [range_mulVecLin, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [← mulVec_single_one]
    exact hcol b
  have hrestrict : sharpRestrict τ ρ t w ι hcard (monomial γ 1) =
      A.mulVecLin.codRestrict U (fun v ↦ hrange (LinearMap.mem_range_self _ v)) ∘ₗ U.subtype :=
    LinearMap.ext fun _ ↦ Subtype.ext (coe_sharpRestrict_apply ..)
  rw [averagePart_apply, sub_eq_zero, hrestrict, LinearMap.trace_comp_comm',
    LinearMap.subtype_comp_codRestrict, trace_mulVecLin_eq]

variable {τ ρ t w ι hcard} in
/-- If all conjugates of `ψ` by the Levi subgroup have their bad coefficients in the ideal `J`,
then `ψ♯` maps `U₊` into `J • U₊`, so its trace on `U₊` lies in `J`: by
`Subrepresentation.exists_trace_restrict_mem_of_forall_conj_apply_mem` it suffices to test the
conjugates of `ψ♯` on the basis tensors of large weight. -/
private theorem trace_sharpRestrict_mem
    (hw : ∀ (A : Matrix (n × n) (n × n) O) (P Q : MvPolynomial (n × n) O),
      monomialDiagonalPairing w P (linearSubst A Q) =
        monomialDiagonalPairing w (linearSubst Aᵀ P) Q)
    {J : Ideal O} {ψ : MvPolynomial (n × n) O}
    (hψ : ∀ g ∈ leviSubgroup τ W, ∀ γ : n × n →₀ ℕ,
      t < Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ →
        (mvPolynomialMatrixRep O n (GeneralLinearGroup.map ι g, GeneralLinearGroup.map ι g)
          ψ).coeff γ ∈ J) :
    LinearMap.trace O (largeWeightSubmodule O τ ρ t d) (sharpRestrict τ ρ t w ι hcard ψ) ∈ J := by
  refine ((largeWeightSubrep τ ρ t ι hcard).exists_trace_restrict_mem_of_forall_conj_apply_mem _
    (span_leviRep_eq_largeWeightSubmodule ι hcard) (sharp τ w d ψ).mulVecLin J ?_).choose_spec
  rintro g _ ⟨b, hb, rfl⟩
  have hmap : GeneralLinearGroup.map ι (g : GL n W)⁻¹ ∈ leviSubgroup τ O := by
    rw [map_inv]
    exact inv_mem <| (mem_leviSubgroup τ).2 fun i j hij ↦ by
      simp [(mem_leviSubgroup τ).1 g.property i j hij]
  -- Conjugating `ψ♯` by the Kronecker power of `ι(g)` gives `φ♯` for the conjugate `φ` of `ψ`
  -- by `g⁻¹`, whose bad coefficients lie in `J`.
  have hconj := sharp_mvPolynomialMatrixRep τ w d hw hmap ψ
  rw [← map_inv, inv_inv] at hconj
  change (↑(GeneralLinearGroup.map ι (g : GL n W)⁻¹) : Matrix n n O).kroneckerPower (Fin d) *ᵥ
    (sharp τ w d ψ *ᵥ (↑(GeneralLinearGroup.map ι (g : GL n W)) : Matrix n n O).kroneckerPower
      (Fin d) *ᵥ Pi.single b 1) ∈ J • largeWeightSubmodule O τ ρ t d
  rw [mulVec_mulVec, mulVec_mulVec, ← hconj]
  exact sharp_mulVec_single_mem_smul (hψ _ (inv_mem g.property)) hb

end Average

/-! ### The invariant average -/

omit [DecidableEq α] in
/-- **An invariant average on polynomials in the entries of a matrix.** Let `ι : W → O` be a ring
homomorphism from a local ring to a valuation domain of characteristic zero in which the prime
`p` is not a unit, let `D < p ^ f`, and let the residue field of `W` have at least
`D + Fintype.card n` elements. Let the Levi subgroup of the labelling `τ` act on the polynomials
`ψ` in the entries of an `n × n` matrix `X` by `ψ ↦ ψ(ι(g)⁻¹ * X * ι(g))`, and call a monomial
`γ` bad if its row weight `∑ γ (i, j) • ρ i` exceeds `t`. Then there is a linear form `I` on
these polynomials that
* is invariant under this action,
* vanishes on the bad monomials, and
* for every ideal `J` and every `ψ` of total degree at most `D` all of whose conjugates have their
  bad coefficients in `J`, agrees modulo `J` with `p ^ ((Fintype.card n)² f)` times the value of
  `ψ` at the identity matrix. -/
theorem exists_invariantAverage {M W : Type*} [AddCommMonoid M] [LT M] [Fintype n] [DecidableEq n]
    [CommRing W] [IsLocalRing W] [IsDomain O] [ValuationRing O] [CharZero O] (ι : W →+* O)
    {p : ℕ} (hp : p.Prime) (hpO : ¬IsUnit (p : O)) {f D : ℕ} (hD : D < p ^ f)
    (hcard : ((D + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W))
    (ρ : n → M) (t : M) :
    ∃ I : Module.Dual O (MvPolynomial (n × n) O),
      (∀ g ∈ leviSubgroup τ W, ∀ ψ : MvPolynomial (n × n) O,
        I (mvPolynomialMatrixRep O n (GeneralLinearGroup.map ι g, GeneralLinearGroup.map ι g) ψ) =
          I ψ) ∧
      (∀ γ : n × n →₀ ℕ, t < Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ →
        I (monomial γ 1) = 0) ∧
      ∀ (J : Ideal O) (ψ : MvPolynomial (n × n) O), ψ.totalDegree ≤ D →
        (∀ g ∈ leviSubgroup τ W, ∀ γ : n × n →₀ ℕ,
          t < Finsupp.weight (fun ij : n × n ↦ ρ ij.1) γ →
            (mvPolynomialMatrixRep O n (GeneralLinearGroup.map ι g, GeneralLinearGroup.map ι g)
              ψ).coeff γ ∈ J) →
        I ψ - (p : O) ^ (Fintype.card n ^ 2 * f) *
          eval (fun ij : n × n ↦ (1 : Matrix n n O) ij.1 ij.2) ψ ∈ J := by
  classical
  -- `I` is the sum of the parts of degree `d ≤ D`, for the weights
  -- `w γ = p ^ ((card n)² f) / multinomial γ`.
  obtain ⟨w, hnorm, -, hadj⟩ := hp.exists_multinomial_adjoint_weights (σ := n × n) hpO f
  have hcard' (d : Fin (D + 1)) :
      ((d + Fintype.card n : ℕ) : Cardinal) ≤ Cardinal.mk (IsLocalRing.ResidueField W) :=
    (Nat.cast_le.2 (by omega)).trans hcard
  refine ⟨∑ d : Fin (D + 1), averagePart τ ρ t w ι (hcard' d), fun g hg ψ ↦ ?_, fun γ hγ ↦ ?_,
    fun J ψ hψ hJ ↦ ?_⟩
  · simp only [LinearMap.sum_apply, averagePart_mvPolynomialMatrixRep hadj hg]
  · simp only [LinearMap.sum_apply, averagePart_monomial_eq_zero hγ,
      Finset.sum_const_zero]
  · have hsum := sum_trace_sharp τ w (c := (p : O) ^ (Fintype.card n ^ 2 * f))
      (fun γ hγ ↦ by rw [hnorm γ (hγ.trans hD.le), Fintype.card_prod, sq]) hψ
    rw [← Fin.sum_univ_eq_sum_range (fun d ↦ (sharp τ w d ψ).trace)] at hsum
    simp only [LinearMap.sum_apply, averagePart_apply, Finset.sum_sub_distrib,
      hsum, sub_sub_cancel_left]
    exact neg_mem (sum_mem fun d _ ↦ trace_sharpRestrict_mem hadj hJ)

end

end TauCeti.GeneralLinear
