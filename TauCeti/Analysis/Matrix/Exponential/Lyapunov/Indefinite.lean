/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PositivelyStable
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Criteria
import TauCeti.LinearAlgebra.Charpoly.Spectral.Split
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# An indefinite Lyapunov equation

Let `A` be a real square matrix with a complex eigenvalue of positive real part. Then there are a
symmetric matrix `P`, a real `c > 0` and a positive definite matrix `Q` with
`Aᵀ * P + P * A = c • P + Q`, and `P` is positive at some vector
(`Matrix.exists_lyapunov_eq_smul_add_of_re_pos`). The quadratic form of `P` is the function used
to prove instability from the linearization: along solutions of `x' = A x` its derivative is
`c` times its value plus a positive definite form.

The proof follows Sontag. Choose `s > 0` below every positive real part of an eigenvalue of `A`.
The real space splits into two invariant subspaces `U` and `W`, on which the eigenvalues of `A`
are those with positive real part and those with nonpositive real part
(`LinearMap.exists_isCompl_restrict_aroots_of_conj_invariant`). Coordinates on `U` along `W`, and
on `W` along `U`, give matrices `M₁`, `M₂` intertwining `A` with matrices `D₁`, `D₂`
(`M₁ * A = D₁ * M₁`), where `D₁ - s • 1` is positively stable and `D₂ - s • 1` is Hurwitz.
Lyapunov's theorem for Hurwitz matrices (`Matrix.isHurwitz_iff_forall_posDef_exists_posDef`)
gives positive definite `P₁`, `P₂` with `(D₁ - s • 1)ᵀ * P₁ + P₁ * (D₁ - s • 1) = 1` and
`(D₂ - s • 1)ᵀ * P₂ + P₂ * (D₂ - s • 1) = -1`. Then `P = M₁ᵀ * P₁ * M₁ - M₂ᵀ * P₂ * M₂`,
`c = 2 * s` and `Q = M₁ᵀ * M₁ + M₂ᵀ * M₂` work, by the transport of the Lyapunov equation along
an intertwining matrix (`Matrix.transpose_mul_add_mul_eq_of_mul_eq_mul`).

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Proposition 5.8.5.
-/

public section

open Polynomial Module Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The Lyapunov operator `X ↦ Bᵀ * X + X * B` transported along a matrix `M` intertwining `B`
with `D`: if `M * B = D * M`, then congruence by `M` carries `Dᵀ * R + R * D` to
`Bᵀ * (Mᵀ * R * M) + (Mᵀ * R * M) * B`. -/
theorem transpose_mul_add_mul_eq_of_mul_eq_mul {m α : Type*} [Fintype m] [CommSemiring α]
    {B : Matrix n n α} {D R : Matrix m m α} {M : Matrix m n α} (h : M * B = D * M) :
    Bᵀ * (Mᵀ * R * M) + Mᵀ * R * M * B = Mᵀ * (Dᵀ * R + R * D) * M := by
  have h₁ : Bᵀ * Mᵀ = Mᵀ * Dᵀ := by rw [← transpose_mul, h, transpose_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᵀ, h₁, h, Matrix.mul_assoc]

/-- A complex number `μ` is an eigenvalue of `D - s • 1` exactly when `μ + s` is an eigenvalue of
`D`. -/
private theorem mem_spectrum_map_sub_smul_one_iff {m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℝ) (s : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((D - s • 1).map (algebraMap ℝ ℂ)) ↔
      μ + s ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  have he : (D - s • 1).map (algebraMap ℝ ℂ) =
      -algebraMap ℂ (Matrix m m ℂ) (s : ℂ) + D.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Matrix.algebraMap_matrix_apply, sub_eq_neg_add]
  rw [he, ← spectrum.add_mem_iff]

/-- The complex eigenvalues of the matrix of an endomorphism are its characteristic roots. -/
private theorem mem_spectrum_map_toMatrix_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {m : Type*} [Fintype m] [DecidableEq m] (b : Basis m ℝ V)
    (g : Module.End ℝ V) (μ : ℂ) :
    μ ∈ spectrum ℂ ((LinearMap.toMatrix b b g).map (algebraMap ℝ ℂ)) ↔
      μ ∈ g.charpoly.aroots ℂ := by
  rw [mem_spectrum_iff_isRoot_charpoly, ← mem_roots (charpoly_monic _).ne_zero,
    roots_charpoly_map_eq_aroots, LinearMap.charpoly_toMatrix]

/-- Coordinates on an invariant summand `U` of `n → ℝ`, along an invariant complement `W`: a
matrix `M` with kernel `W` intertwining `A` with a matrix `D` whose complex eigenvalues are the
characteristic roots of `A` on `U`. -/
private theorem exists_mul_eq_mul_of_isCompl (A : Matrix n n ℝ) {U W : Submodule ℝ (n → ℝ)}
    (hUW : IsCompl U W) (hU : ∀ x ∈ U, mulVecLin A x ∈ U) (hW : ∀ x ∈ W, mulVecLin A x ∈ W) :
    ∃ (d : ℕ) (M : Matrix (Fin d) n ℝ) (D : Matrix (Fin d) (Fin d) ℝ), M * A = D * M ∧
      (∀ μ, μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) ↔
        μ ∈ ((mulVecLin A).restrict hU).charpoly.aroots ℂ) ∧
      ∀ x, M *ᵥ x = 0 ↔ x ∈ W := by
  classical
  let b := Module.finBasis ℝ U
  let c : (n → ℝ) →ₗ[ℝ] Fin (finrank ℝ U) → ℝ :=
    b.equivFun.toLinearMap ∘ₗ U.projectionOnto W hUW
  have hπ (x : n → ℝ) : U.projectionOnto W hUW (mulVecLin A x) =
      (mulVecLin A).restrict hU (U.projectionOnto W hUW x) := by
    have hx := Submodule.projection_add_projection_eq_self hUW x
    set u := U.projectionOnto W hUW x
    set w := W.projectionOnto U hUW.symm x
    rw [Submodule.projection_apply, Submodule.projection_apply] at hx
    rw [← hx, map_add, map_add, Submodule.projectionOnto_apply_of_mem_left hUW (hU _ u.property),
      (Submodule.projectionOnto_apply_eq_zero_iff hUW).2 (hW _ w.property), add_zero]
    rfl
  refine ⟨finrank ℝ U, LinearMap.toMatrix' c, LinearMap.toMatrix b b ((mulVecLin A).restrict hU),
    ?_, fun μ ↦ mem_spectrum_map_toMatrix_iff b _ μ, fun x ↦ ?_⟩
  · refine ext_iff_mulVec.2 fun x ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [c, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      Basis.equivFun_apply]
    rw [← mulVecLin_apply, hπ, LinearMap.toMatrix_mulVec_repr]
  · rw [LinearMap.toMatrix'_mulVec]
    simp [c, Submodule.projectionOnto_apply_eq_zero_iff]

/-- The quadratic form of a congruence `Mᵀ * R * M` at `x` is the quadratic form of `R` at
`M *ᵥ x`. -/
private theorem dotProduct_transpose_mul_mul_mulVec {m : Type*} [Fintype m] (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Mᵀ * R * M) *ᵥ x = M *ᵥ x ⬝ᵥ R *ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Some `s > 0` lies below the real part of every element of a finite multiset of complex
numbers that has positive real part. -/
private theorem exists_pos_lt_re (m : Multiset ℂ) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ m, 0 < z.re → s < z.re := by
  classical
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ m.toFinset, 0 < z.re → s < z.re :=
    (eventually_all_finset _).2 fun z _ ↦ by
      by_cases hz : 0 < z.re
      · exact ((eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hz
  obtain ⟨s, h₁, h₂⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨s, h₂, fun z hz ↦ h₁ z (Multiset.mem_toFinset.2 hz)⟩

/-- Sontag's splitting: for a real matrix `A` with an eigenvalue of positive real part there are
`s > 0` and matrices `M₁`, `M₂`, jointly injective, intertwining `A` with matrices `D₁`, `D₂` such
that `D₁ - s • 1` is positively stable and `D₂ - s • 1` is Hurwitz; moreover some vector is killed
by `M₂` but not by `M₁`. -/
private theorem exists_intertwining_of_re_pos [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ s : ℝ, 0 < s ∧ ∃ (d₁ d₂ : ℕ) (M₁ : Matrix (Fin d₁) n ℝ) (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
      (M₂ : Matrix (Fin d₂) n ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ),
      M₁ * A = D₁ * M₁ ∧ M₂ * A = D₂ * M₂ ∧ (-(D₁ - s • 1)).IsHurwitz ∧
      (D₂ - s • 1).IsHurwitz ∧ (∀ y, M₁ *ᵥ y = 0 → M₂ *ᵥ y = 0 → y = 0) ∧
      ∃ x, M₁ *ᵥ x ≠ 0 ∧ M₂ *ᵥ x = 0 := by
  classical
  obtain ⟨μ, hμ, hμre⟩ := hA
  obtain ⟨U, W, hUW, hU, hW, hrU, hrW⟩ :=
    (mulVecLin A).exists_isCompl_restrict_aroots_of_conj_invariant (fun z ↦ 0 < z.re)
      (fun z _ ↦ by simp)
  obtain ⟨s, hs, hsr⟩ := exists_pos_lt_re ((mulVecLin A).charpoly.aroots ℂ)
  obtain ⟨d₁, M₁, D₁, hM₁, hD₁, hK₁⟩ := exists_mul_eq_mul_of_isCompl A hUW hU hW
  obtain ⟨d₂, M₂, D₂, hM₂, hD₂, hK₂⟩ := exists_mul_eq_mul_of_isCompl A hUW.symm hW hU
  have hdisj (y : n → ℝ) (h₁ : M₁ *ᵥ y = 0) (h₂ : M₂ *ᵥ y = 0) : y = 0 :=
    Submodule.disjoint_def.1 hUW.disjoint y ((hK₂ y).1 h₂) ((hK₁ y).1 h₁)
  have hUne : U ≠ ⊥ := by
    intro hU0
    have hc := LinearMap.card_aroots_charpoly ((mulVecLin A).restrict hU) ℂ
    rw [Submodule.finrank_eq_zero.2 hU0, Multiset.card_eq_zero, hrU] at hc
    have hmem : μ ∈ Multiset.filter (fun z : ℂ ↦ 0 < z.re) ((mulVecLin A).charpoly.aroots ℂ) :=
      Multiset.mem_filter.2 ⟨by
        rwa [charpoly_mulVecLin, ← roots_charpoly_map_eq_aroots,
          mem_roots (charpoly_monic _).ne_zero, ← mem_spectrum_iff_isRoot_charpoly], hμre⟩
    rw [hc] at hmem
    simp at hmem
  obtain ⟨x, hxU, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
  refine ⟨s, hs, d₁, d₂, M₁, D₁, M₂, D₂, hM₁, hM₂, ?_, ?_, hdisj, x,
    fun hx₁ ↦ hx (hdisj x hx₁ ((hK₂ x).2 hxU)), (hK₂ x).2 hxU⟩
  · rw [isHurwitz_neg_iff, isPositivelyStable_iff]
    intro ν hν
    rw [mem_spectrum_map_sub_smul_one_iff, hD₁, hrU, Multiset.mem_filter] at hν
    have := hsr _ hν.1 hν.2
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  · rw [isHurwitz_iff]
    intro ν hν
    rw [mem_spectrum_map_sub_smul_one_iff, hD₂, hrW, Multiset.mem_filter] at hν
    have := not_lt.1 hν.2
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith

/-- Sontag's construction from a splitting: if jointly injective matrices `M₁`, `M₂` intertwine
`A` with `D₁`, `D₂`, where `D₁ - s • 1` is positively stable and `D₂ - s • 1` is Hurwitz, then
`P = M₁ᵀ * P₁ * M₁ - M₂ᵀ * P₂ * M₂` and `Q = M₁ᵀ * M₁ + M₂ᵀ * M₂` satisfy
`Aᵀ * P + P * A = (2 * s) • P + Q` for suitable positive definite `P₁`, `P₂`, and `P` is positive
at every vector killed by `M₂` but not by `M₁`. -/
private theorem exists_lyapunov_of_intertwining {m₁ m₂ : Type*} [Fintype m₁]
    [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] {A : Matrix n n ℝ} {s : ℝ}
    {M₁ : Matrix m₁ n ℝ} {D₁ : Matrix m₁ m₁ ℝ} {M₂ : Matrix m₂ n ℝ} {D₂ : Matrix m₂ m₂ ℝ}
    (hM₁ : M₁ * A = D₁ * M₁) (hM₂ : M₂ * A = D₂ * M₂) (h₁ : (-(D₁ - s • 1)).IsHurwitz)
    (h₂ : (D₂ - s • 1).IsHurwitz) (hdisj : ∀ y, M₁ *ᵥ y = 0 → M₂ *ᵥ y = 0 → y = 0) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef ∧
      Aᵀ * P + P * A = (2 * s) • P + (M₁ᵀ * M₁ + M₂ᵀ * M₂) ∧
      ∀ x, M₁ *ᵥ x ≠ 0 → M₂ *ᵥ x = 0 → 0 < x ⬝ᵥ P *ᵥ x := by
  classical
  obtain ⟨P₁, hP₁, hL₁⟩ := (isHurwitz_iff_forall_posDef_exists_posDef _).1 h₁ 1 PosDef.one
  obtain ⟨P₂, hP₂, hL₂⟩ := (isHurwitz_iff_forall_posDef_exists_posDef _).1 h₂ 1 PosDef.one
  rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, neg_inj] at hL₁
  have hN₁ : M₁ * (A - s • 1) = (D₁ - s • 1) * M₁ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hM₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hN₂ : M₂ * (A - s • 1) = (D₂ - s • 1) * M₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hM₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hT₁ := transpose_mul_add_mul_eq_of_mul_eq_mul (R := P₁) hN₁
  have hT₂ := transpose_mul_add_mul_eq_of_mul_eq_mul (R := P₂) hN₂
  rw [hL₁, Matrix.mul_one] at hT₁
  rw [hL₂, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one] at hT₂
  refine ⟨M₁ᵀ * P₁ * M₁ - M₂ᵀ * P₂ * M₂, ?_, ?_, ?_, fun x hx₁ hx₂ ↦ ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_mul, transpose_transpose,
      hP₁.isHermitian.isSymm.eq, hP₂.isHermitian.isSymm.eq, Matrix.mul_assoc]
  · have hinj : Function.Injective (fromRows M₁ M₂).mulVec := fun y z h ↦ by
      rw [fromRows_mulVec, fromRows_mulVec] at h
      have e₁ : M₁ *ᵥ y = M₁ *ᵥ z := funext fun i ↦ congrFun h (Sum.inl i)
      have e₂ : M₂ *ᵥ y = M₂ *ᵥ z := funext fun i ↦ congrFun h (Sum.inr i)
      rw [← sub_eq_zero]
      exact hdisj _ (by rw [mulVec_sub, e₁, sub_self]) (by rw [mulVec_sub, e₂, sub_self])
    have h := PosDef.conjTranspose_mul_self _ hinj
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, fromCols_mul_fromRows] at h
  · have key : (A - s • 1)ᵀ * (M₁ᵀ * P₁ * M₁ - M₂ᵀ * P₂ * M₂) +
        (M₁ᵀ * P₁ * M₁ - M₂ᵀ * P₂ * M₂) * (A - s • 1) = M₁ᵀ * M₁ + M₂ᵀ * M₂ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hT₁, hT₂, sub_neg_eq_add]
    rw [← key]
    simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  · rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mul_mul_mulVec,
      dotProduct_transpose_mul_mul_mulVec, hx₂, mulVec_zero, dotProduct_zero, sub_zero]
    simpa only [star_trivial] using hP₁.dotProduct_mulVec_pos hx₁

/-- **An indefinite Lyapunov equation.** If the real matrix `A` has a complex eigenvalue with
positive real part, then there are a symmetric matrix `P`, a real `c > 0` and a positive definite
matrix `Q` with `Aᵀ * P + P * A = c • P + Q`, and `P` is positive at some vector. -/
theorem exists_lyapunov_eq_smul_add_of_re_pos [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ (P : Matrix n n ℝ) (c : ℝ) (Q : Matrix n n ℝ), P.IsSymm ∧ 0 < c ∧ Q.PosDef ∧
      Aᵀ * P + P * A = c • P + Q ∧ ∃ x, 0 < x ⬝ᵥ P *ᵥ x := by
  obtain ⟨s, hs, d₁, d₂, M₁, D₁, M₂, D₂, hM₁, hM₂, h₁, h₂, hdisj, x, hx₁, hx₂⟩ :=
    exists_intertwining_of_re_pos A hA
  obtain ⟨P, hP, hQ, he, hpos⟩ := exists_lyapunov_of_intertwining hM₁ hM₂ h₁ h₂ hdisj
  exact ⟨P, 2 * s, _, hP, by positivity, hQ, he, x, hpos x hx₁ hx₂⟩

end Matrix
