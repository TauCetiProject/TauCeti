/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.Control.TransferFunction
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Lyapunov

/-!
# Transfer error in balanced truncation

At imaginary frequencies where the full and reduced pencils are invertible, discarding states
associated with a single Hankel singular value `σ` changes the transfer matrix by at most
`2 * σ` in the Euclidean operator norm, regardless of multiplicity. For the error `L` and a
residual pairing `U`, the two Lyapunov equations give

* `Lᴴ * L = Uᴴ + U`,
* `Uᴴ * U = σ ^ 2 • (Lᴴ * L)`.

Thus `‖L‖² ≤ 2 ‖U‖ = 2 σ ‖L‖`, even for singular Gramians.
`Matrix.norm_transferFunction_sub_reducedTransfer_le` uses the trial and test spaces of
`Matrix.reducedTransfer`; its test map is the ordinary transpose.

In balanced coordinates, `Matrix.norm_transferFunction_sub_transferFunction_submatrix_castLE_le`
adds these bounds one coordinate at a time. An intermediate pencil can be singular at the
desired frequency. The proof works off the finite set of poles and takes a limit using only
the two endpoint transfer functions.

## References

* P. Benner, S. Gugercin and K. Willcox, *A survey of projection-based model reduction
  methods for parametric dynamical systems*, SIAM Review 57 (2015), p. 501.
* L. Grüne, *Complexity Reduction in Control*, University of Bayreuth lecture notes,
  summer semester 2021, Theorem 4.12, p. 30. Grüne sums over distinct discarded
  singular values at a cut between blocks. Here the residual identities give a
  pointwise estimate, and the coordinate sum allows a cut within a block.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
namespace Matrix

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p]
  {A P Q K : Matrix n n ℂ} {B X Y T R : Matrix n m ℂ} {C : Matrix p n ℂ}
  {s : ℂ} {σ : ℝ}

omit [Fintype m] in
private theorem output_energy (hQ : Q.IsHermitian) (ho : Kᴴ * Q + Q * K = Cᴴ * C)
    (hd : K * (X - Y) = R) (he : Yᴴ * Q * R = 0) :
    (C * (X - Y))ᴴ * (C * (X - Y)) = (Xᴴ * Q * R)ᴴ + Xᴴ * Q * R := by
  have h : (X - Y)ᴴ * Q * (K * (X - Y)) = Xᴴ * Q * R := by
    rw [hd, conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, he, sub_zero]
  have h' := congrArg (fun Z : Matrix n n ℂ => (X - Y)ᴴ * Z * (X - Y)) ho.symm
  conv_rhs => rw [← h]
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, conjTranspose_mul,
    conjTranspose_conjTranspose, hQ.eq] using h'

private theorem dual_energy (hP : P.IsHermitian) (hc : K * P + P * Kᴴ = B * Bᴴ)
    (ht : P * (Kᴴ * T) = σ ^ 2 • R) :
    (Bᴴ * T)ᴴ * (Bᴴ * T) = σ ^ 2 • ((Rᴴ * T)ᴴ + Rᴴ * T) := by
  have h := congrArg (fun Z : Matrix n n ℂ => Tᴴ * Z * T) hc.symm
  have he : (Bᴴ * T)ᴴ * (Bᴴ * T) =
      Tᴴ * (P * (Kᴴ * T)) + (Tᴴ * (P * (Kᴴ * T)))ᴴ := by
    rw [add_comm (K * P)] at h
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, conjTranspose_mul,
      conjTranspose_conjTranspose, hP.eq] using h
  rw [he, ht]
  simp only [Matrix.mul_smul, conjTranspose_smul, star_trivial, smul_add,
    conjTranspose_mul, conjTranspose_conjTranspose]

variable [DecidableEq m]

private theorem norm_le_of_energy {L : Matrix p m ℂ} {U : Matrix m m ℂ} (hσ : 0 ≤ σ)
    (h : Lᴴ * L = Uᴴ + U ∧ Uᴴ * U = σ ^ 2 • (Lᴴ * L)) :
    ‖L‖ ≤ 2 * σ := by
  have he := congrArg (fun M : Matrix m m ℂ => ‖M‖) h.2
  rw [l2_opNorm_conjTranspose_mul_self, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    l2_opNorm_conjTranspose_mul_self] at he
  have hn : ‖U‖ = σ * ‖L‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hσ (norm_nonneg _))).mp
    nlinarith
  have hl := norm_add_le Uᴴ U
  rw [← h.1, l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose, hn] at hl
  nlinarith [norm_nonneg L]

variable [DecidableEq n]

private theorem norm_le_of_residual (hσ : 0 ≤ σ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hp : K * P + P * Kᴴ = B * Bᴴ) (hq : Kᴴ * Q + Q * K = Cᴴ * C)
    (hK : IsUnit K.det) (hr : P * Q * (B - K * Y) = σ ^ 2 • (B - K * Y))
    (he : Yᴴ * Q * (B - K * Y) = 0) :
    ‖C * (K⁻¹ * B - Y)‖ ≤ 2 * σ := by
  let X := K⁻¹ * B
  let R := B - K * Y
  let T := (K⁻¹)ᴴ * (Q * R)
  have hx : K * X = B := by
    unfold X
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hK, Matrix.one_mul]
  have hd : K * (X - Y) = R := by rw [Matrix.mul_sub, hx]
  have ht : Kᴴ * T = Q * R := by
    unfold T
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, nonsing_inv_mul _ hK,
      conjTranspose_one, Matrix.one_mul]
  -- Restate the residual hypotheses with the local abbreviation R, so the same expression
  -- occurs in the primal and dual identities before rewriting.
  have hσR : P * Q * R = σ ^ 2 • R := hr
  have hYR : Yᴴ * Q * R = 0 := he
  have h₁ := output_energy hQ hq hd hYR
  have h₂ := dual_energy hP hp (T := T)
    (show P * (Kᴴ * T) = σ ^ 2 • R by rw [ht, ← Matrix.mul_assoc, hσR])
  have hb : Bᴴ * T = Xᴴ * Q * R := by
    rw [← hx, conjTranspose_mul, Matrix.mul_assoc, ht, Matrix.mul_assoc]
  have hr' : Rᴴ * T = Xᴴ * Q * R := by
    conv_lhs => rw [← hd, conjTranspose_mul, Matrix.mul_assoc, ht, ← Matrix.mul_assoc]
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, hYR, sub_zero]
  rw [hb, hr', ← h₁] at h₂
  exact norm_le_of_energy (L := C * (X - Y)) (U := Xᴴ * Q * R) hσ ⟨h₁, h₂⟩

variable [Fintype r] [DecidableEq r] {V W : Matrix n r ℂ}

/-- **Single-value truncation bound.** At a regular imaginary frequency the transfer
error is at most twice the discarded value `σ`. The test kernel is a subspace on which
`P Q` acts by `σ²`, orthogonal to the trial space for the `Q` form. -/
theorem norm_transferFunction_sub_reducedTransfer_le (hs : star s = -s) (hσ : 0 ≤ σ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hc : A * P + P * Aᴴ + B * Bᴴ = 0) (ho : Aᴴ * Q + Q * A + Cᴴ * C = 0)
    (hK : IsUnit (s • (1 : Matrix n n ℂ) - A).det)
    (hKr : IsUnit (Wᵀ * (s • (1 : Matrix n n ℂ) - A) * V).det)
    (hker : ∀ x : n → ℂ, Wᵀ *ᵥ x = 0 →
      (P * Q) *ᵥ x = σ ^ 2 • x ∧ (Vᴴ * Q) *ᵥ x = 0) :
    ‖transferFunction 1 A B C s - reducedTransfer V W 1 A B C s‖ ≤ 2 * σ := by
  let K := s • (1 : Matrix n n ℂ) - A
  let J := (Wᵀ * K * V)⁻¹ * (Wᵀ * B)
  let Y := V * J
  let R := B - K * Y
  have hR : Wᵀ * R = 0 := by
    have hj : Wᵀ * K * V * J = Wᵀ * B := by
      unfold J
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hKr, Matrix.one_mul]
    simpa only [R, Y, Matrix.mul_sub, Matrix.mul_assoc, sub_eq_zero] using hj.symm
  have hu (j : m) := hker (R.col j) (by
    rw [← col_mul_eq_mulVec_col, hR, col_zero, Pi.zero_apply])
  have hr : (P * Q) * R = σ ^ 2 • R := by
    apply ext_col
    intro j
    rw [col_mul_eq_mulVec_col, col_smul, Pi.smul_apply]
    exact (hu j).1
  have he : Yᴴ * Q * R = 0 := by
    have ha : Vᴴ * Q * R = 0 := by
      apply ext_col
      intro j
      rw [col_mul_eq_mulVec_col, col_zero, Pi.zero_apply]
      exact (hu j).2
    simpa only [Y, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_zero] using
      congrArg (fun Z => Jᴴ * Z) ha
  obtain ⟨hp, hq⟩ := lyapunov_smul_one_sub_of_star_eq_neg hs hc ho
  simpa only [transferFunction_def, reducedTransfer_eq, Y, J, K, Matrix.mul_sub,
    Matrix.mul_assoc] using norm_le_of_residual (Y := Y) hσ hP hQ hp hq hK hr he

omit [Fintype r] [DecidableEq r] in
private theorem select_mulVec (e : r → n) (x : n → ℂ) (i : r) :
    (((1 : Matrix n n ℂ).submatrix e id) *ᵥ x) i = x (e i) := by
  simpa using congrFun (submatrix_mulVec_equiv (1 : Matrix n n ℂ) x e (Equiv.refl n)) i

omit [Fintype r] [DecidableEq r] in
private theorem diagonal_kernel (e : r → n) {η : n → ℝ}
    (hσ : ∀ j, j ∉ Set.range e → η j = σ)
    (x : n → ℂ) (hx : (1 : Matrix n n ℂ).submatrix e id *ᵥ x = 0) :
    let S := diagonal fun i => (η i : ℂ)
    (S * S) *ᵥ x = σ ^ 2 • x ∧ ((1 : Matrix n n ℂ).submatrix e id * S) *ᵥ x = 0 := by
  have he (i : r) : x (e i) = 0 := by
    rw [← select_mulVec e x, hx, Pi.zero_apply]
  simp only [← mulVec_mulVec]
  constructor
  · funext j
    rw [mulVec_diagonal, mulVec_diagonal, Pi.smul_apply]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [he i]
    · rw [hσ j hj, Complex.real_smul, Complex.ofReal_pow, sq, mul_assoc]
  · funext i
    rw [select_mulVec, mulVec_diagonal, he, mul_zero, Pi.zero_apply]

/-- At an imaginary frequency `s` where the full and retained pencils are invertible,
discarding coordinates of common diagonal value `σ` changes the transfer matrix by at
most `2 * σ` in the Euclidean operator norm, regardless of multiplicity. -/
theorem norm_transferFunction_sub_transferFunction_submatrix_le (e : r → n)
    (hinj : Function.Injective e)
    {η : n → ℝ} (hs : star s = -s) (hσ : 0 ≤ σ) (hdisc : ∀ j, j ∉ Set.range e → η j = σ)
    (hc : A * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * Aᴴ + B * Bᴴ = 0)
    (ho : Aᴴ * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * A + Cᴴ * C = 0)
    (hK : IsUnit (s • (1 : Matrix n n ℂ) - A).det)
    (hKr : IsUnit (s • (1 : Matrix r r ℂ) - A.submatrix e e).det) :
    ‖transferFunction 1 A B C s -
      transferFunction 1 (A.submatrix e e) (B.submatrix e id) (C.submatrix id e) s‖ ≤ 2 * σ := by
  let V := (1 : Matrix n n ℂ).submatrix id e
  have hv : Vᵀ = (1 : Matrix n n ℂ).submatrix e id := by
    unfold V
    rw [transpose_submatrix, transpose_one]
  have hv' : Vᴴ = (1 : Matrix n n ℂ).submatrix e id := by
    unfold V
    rw [conjTranspose_submatrix, conjTranspose_one]
  have hL : Vᵀ * B = B.submatrix e id := by
    rw [hv]
    exact one_submatrix_mul e (Equiv.refl n) B
  have hR : C * V = C.submatrix id e := mul_submatrix_one (Equiv.refl n) e C
  have hE (M : Matrix n n ℂ) : Vᵀ * M * V = M.submatrix e e := by
    have h : Vᵀ * M = M.submatrix e id := by
      rw [hv]
      exact one_submatrix_mul e (Equiv.refl n) M
    rw [h]
    exact mul_submatrix_one (Equiv.refl n) e (M.submatrix e id)
  have hS : (diagonal (fun i => (η i : ℂ))).IsHermitian := by
    simp [isHermitian_diagonal_iff, IsSelfAdjoint]
  have h := norm_transferFunction_sub_reducedTransfer_le (V := V) (W := V) hs hσ hS hS hc ho hK
  have hk : (s • (1 : Matrix n n ℂ) - A).submatrix e e =
      s • (1 : Matrix r r ℂ) - A.submatrix e e := by
    rw [submatrix_sub, submatrix_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, submatrix_one e hinj]
  rw [hE, hk, hv', hv] at h
  specialize h hKr (diagonal_kernel e hdisc)
  rw [reducedTransfer_def, hE, submatrix_one e hinj, hE, hL, hR] at h
  exact h

open Filter Topology

private theorem regular_eventually (A : Matrix n n ℂ) (ω : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] ω, IsUnit ((t * Complex.I) • (1 : Matrix n n ℂ) - A).det := by
  have hi : Function.Injective (fun t : ℝ => (t : ℂ) * Complex.I) :=
    fun _ _ h => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  exact (hi.tendsto_cofinite.mono_left (nhdsNE_le_cofinite ω)).eventually
    A.eventually_isUnit_det_smul_one_sub

omit [Fintype m] [Fintype p] [DecidableEq m] in
private theorem transfer_continuous_at (B : Matrix n m ℂ) (C : Matrix p n ℂ) {ω : ℝ}
    (hk : IsUnit ((ω * Complex.I) • (1 : Matrix n n ℂ) - A).det) :
    ContinuousAt (fun t : ℝ => transferFunction 1 A B C (t * Complex.I)) ω := by
  have hi : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
  exact (continuousAt_transferFunction B C hk).comp
    (f := fun t : ℝ => (t : ℂ) * Complex.I) hi.continuousAt

/-- **Balanced truncation error bound.** At any regular imaginary frequency, dropping
the last coordinates costs at most twice the sum of the discarded diagonal values in
the Euclidean operator norm. Only the full and final pencils must be regular there.
The values need not be ordered, strictly positive or distinct. -/
theorem norm_transferFunction_sub_transferFunction_submatrix_castLE_le {N k : ℕ} (hk : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin N) m ℂ} {C : Matrix p (Fin N) ℂ}
    {η : Fin N → ℝ} (hη : ∀ j : Fin N, k ≤ j.val → 0 ≤ η j)
    (hc : A * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * Aᴴ + B * Bᴴ = 0)
    (ho : Aᴴ * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * A + Cᴴ * C = 0)
    (ω : ℝ) (hK : IsUnit ((ω * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det)
    (hKr : IsUnit ((ω * Complex.I) • (1 : Matrix (Fin k) (Fin k) ℂ) -
      A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) :
    ‖transferFunction 1 A B C (ω * Complex.I) -
      transferFunction 1 (A.submatrix (Fin.castLE hk) (Fin.castLE hk))
        (B.submatrix (Fin.castLE hk) id) (C.submatrix id (Fin.castLE hk)) (ω * Complex.I)‖ ≤
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val), η j := by
  induction N, hk using Nat.le_induction generalizing ω with
  | base =>
    simp [show ∀ i : Fin k, ¬k ≤ i.val from fun i => not_le.mpr i.isLt]
  | succ l hl ih =>
    let e := @Fin.castSucc l
    let f := Fin.castLE (Nat.le.step hl)
    obtain ⟨hp, hq⟩ := lyapunov_submatrix_of_diagonal e hc ho
    have hlast (j : Fin (l + 1)) (hj : j ∉ Set.range e) : η j = η (Fin.last l) := by
      simp only [e, Fin.range_castSucc, Set.mem_ofPred_eq] at hj
      rw [Fin.eq_last_of_not_lt hj]
    have hf := transfer_continuous_at B C hK
    have hg := transfer_continuous_at (B.submatrix f id) (C.submatrix id f) hKr
    refine le_of_tendsto ((hf.sub hg).norm.tendsto.mono_left
      (show 𝓝[≠] ω ≤ 𝓝 ω from nhdsWithin_le_nhds)) ?_
    filter_upwards [regular_eventually A ω, regular_eventually (A.submatrix e e) ω,
      regular_eventually (A.submatrix f f) ω] with t ht hu hv
    have h₁ := norm_transferFunction_sub_transferFunction_submatrix_le e (Fin.castSucc_injective l)
      (s := t * Complex.I) (by simp) (hη (Fin.last l) hl) hlast hc ho ht hu
    have h₂ := ih (η := η ∘ e) (fun i hi => hη (e i) hi) hp hq t hu hv
    rw [Pi.sub_apply]
    rw [← dist_eq_norm] at h₁ h₂ ⊢
    refine (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_last, ite_eq_left hl,
      Fin.val_castSucc, Function.comp_apply, e]
    exact le_of_eq (by ring)

end Matrix
