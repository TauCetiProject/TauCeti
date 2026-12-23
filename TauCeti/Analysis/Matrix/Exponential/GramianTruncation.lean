/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian
public import TauCeti.LinearAlgebra.Matrix.Control.Lyapunov
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stability of balanced truncation

Suppose a stable system has block diagonal controllability and observability Gramians
`diag(P, R)` and `diag(Q, S)`. Keep the first state block `D` and discard the second.

* `Matrix.stable_truncation_of_disjoint_spectra` proves that the retained system is stable,
  controllable and observable if `P` and `Q` are positive definite and the spectra of
  `P Q` and `R S` are disjoint.
* `Matrix.stable_balanced_truncation` specializes this to balanced coordinates with
  disjoint lists of retained and discarded Hankel singular values.
* `Matrix.stable_submatrix_of_diagonal_lyapunov` keeps an arbitrary set of balanced
  coordinates, given as the range of an injective map, instead of a first block.

## Proof

The stability proof adapts the eigenspace argument of Zhou, Doyle and Glover
(Theorem 7.1). Their squared balanced Gramians `Σ₁²` and `Σ₂²` become the products
`P Q` and `R S` here. We use one common eigenvector rather than a basis of the eigenspace.

Dissipation puts the spectrum of `D` in the closed left half-plane. On an eigenspace
on the imaginary axis the two diagonal Lyapunov equations force zero output and
invariance under `P Q`. The two off-diagonal equations show that the coupling `F` into
the discarded block intertwines `P Q` and `R S` on that eigenspace. A common eigenvector
of `D` and `P Q` must therefore lie in the kernel of `F`, since the two products have no
common eigenvalue. Extending this vector by zero contradicts stability of the full system.

## References

* L. Pernebo and L. M. Silverman, *Model reduction via balanced state space representations*,
  IEEE Transactions on Automatic Control 27 (1982), 382–387.
* K. Zhou, J. C. Doyle and K. Glover, *Robust and Optimal Control*, Prentice Hall (1996),
  §7.1, proof of Theorem 7.1, equations (7.9)–(7.12).
* P. Benner, S. Gugercin and K. Willcox, *A survey of projection-based model reduction
  methods for parametric dynamical systems*, SIAM Review 57 (2015), p. 501.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n k m p : Type*} [Fintype n] [Fintype k] [Fintype m] [Fintype p]
  {D P Q : Matrix n n ℂ} {E : Matrix n k ℂ} {F : Matrix k n ℂ} {H : Matrix k k ℂ}
  {B : Matrix n m ℂ} {B₂ : Matrix k m ℂ} {C : Matrix p n ℂ} {C₂ : Matrix p k ℂ}
  {R S : Matrix k k ℂ} {μ : ℂ} {v : n → ℂ}

private theorem coupled_eigenspace
    (hp : D * P + P * Dᴴ + B * Bᴴ = 0) (hq : Dᴴ * Q + Q * D + Cᴴ * C = 0)
    (hr : F * P + R * Eᴴ + B₂ * Bᴴ = 0) (hs : Eᴴ * Q + S * F + C₂ᴴ * C = 0)
    (hm : μ.re = 0) (hv : D *ᵥ v = μ • v) :
    D *ᵥ ((P * Q) *ᵥ v) = μ • ((P * Q) *ᵥ v) ∧
      F *ᵥ ((P * Q) *ᵥ v) = (R * S) *ᵥ (F *ᵥ v) := by
  have hc := mulVec_eq_zero_of_lyapunov_of_re_eq_zero hq hm hv
  have hx := conjTranspose_mulVec_mulVec_eq_neg_smul_of_lyapunov_of_re_eq_zero hq hm hv
  have hp' : Dᴴᴴ * P + P * Dᴴ + Bᴴᴴ * Bᴴ = 0 := by simpa using hp
  have hm' : (-μ).re = 0 := by simp [hm]
  have hb := mulVec_eq_zero_of_lyapunov_of_re_eq_zero hp' hm' hx
  have hy := conjTranspose_mulVec_mulVec_eq_neg_smul_of_lyapunov_of_re_eq_zero hp' hm' hx
  simp only [conjTranspose_conjTranspose, neg_neg] at hy
  refine ⟨by rw [← mulVec_mulVec]; exact hy, ?_⟩
  have he := congrArg (fun M : Matrix k n ℂ => M *ᵥ v) hs
  have hf := congrArg (fun M : Matrix k n ℂ => M *ᵥ (Q *ᵥ v)) hr
  simp only [add_mulVec, ← mulVec_mulVec, hc, hb, mulVec_zero, add_zero, zero_mulVec] at he hf
  rw [eq_neg_of_add_eq_zero_left he, mulVec_neg, ← sub_eq_add_neg, sub_eq_zero] at hf
  simp only [← mulVec_mulVec]
  exact hf

variable [DecidableEq n] [DecidableEq k]

private theorem no_axis_of_disjoint (hA : ∀ z ∈ spectrum ℂ (fromBlocks D E F H), z.re < 0)
    (hgap : Disjoint (spectrum ℂ P) (spectrum ℂ R))
    (h : ∀ w, D *ᵥ w = μ • w → D *ᵥ (P *ᵥ w) = μ • (P *ᵥ w) ∧
      F *ᵥ (P *ᵥ w) = R *ᵥ (F *ᵥ w)) (hμ : μ ∈ spectrum ℂ D) :
    μ.re < 0 := by
  obtain ⟨w, hw, hwμ, c, hc⟩ := exists_common_eigenvector hμ fun v hv => (h v hv).1
  have hFw : F *ᵥ w = 0 := by
    by_contra hne
    have hF := (h w hwμ).2.symm
    rw [hc, mulVec_smul] at hF
    exact Set.disjoint_left.mp hgap
      (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw, hc⟩)
      (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hne, hF⟩)
  apply hA μ
  rw [mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨Sum.elim w (0 : k → ℂ), fun h0 => hw (funext fun i => congrFun h0 (.inl i)), ?_⟩
  rw [fromBlocks_mulVec]
  ext i : 1
  cases i <;> simp [hwμ, hFw]

private theorem stable_retained_block
    (hA : ∀ z ∈ spectrum ℂ (fromBlocks D E F H), z.re < 0)
    (hQ : Q.PosDef)
    (hp : D * P + P * Dᴴ + B * Bᴴ = 0) (hq : Dᴴ * Q + Q * D + Cᴴ * C = 0)
    (hr : F * P + R * Eᴴ + B₂ * Bᴴ = 0) (hs : Eᴴ * Q + S * F + C₂ᴴ * C = 0)
    (hgap : Disjoint (spectrum ℂ (P * Q)) (spectrum ℂ (R * S))) :
    ∀ μ ∈ spectrum ℂ D, μ.re < 0 := by
  intro μ hμ
  obtain ⟨v, hv, hev⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have he := two_mul_re_mul_re_dotProduct_add_re_dotProduct_eq_zero_of_lyapunov hq hev
  have ht := (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hv)).1
  have hu := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (C *ᵥ v))).1
  have hle : μ.re ≤ 0 := by
    by_contra! hpos
    linarith [mul_pos hpos ht]
  rcases hle.eq_or_lt with hm | hm
  · exact no_axis_of_disjoint hA hgap
      (fun _ hw => coupled_eigenspace hp hq hr hs hm hw) hμ
  exact hm

/-- **Stability under Gramian block truncation.** Suppose the two full Lyapunov equations
have block diagonal solutions, with positive definite retained blocks. If the two products
of corresponding blocks have disjoint spectra, then the retained subsystem of a stable
system is stable, controllable and observable. The two Gramians need not coincide. -/
theorem stable_truncation_of_disjoint_spectra
    (hA : ∀ z ∈ spectrum ℂ (fromBlocks D E F H), z.re < 0)
    (hc : fromBlocks D E F H * fromBlocks P 0 0 R +
      fromBlocks P 0 0 R * (fromBlocks D E F H)ᴴ +
      fromRows B B₂ * (fromRows B B₂)ᴴ = 0)
    (ho : (fromBlocks D E F H)ᴴ * fromBlocks Q 0 0 S +
      fromBlocks Q 0 0 S * fromBlocks D E F H +
      (fromCols C C₂)ᴴ * fromCols C C₂ = 0)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hgap : Disjoint (spectrum ℂ (P * Q)) (spectrum ℂ (R * S))) :
    (∀ z ∈ spectrum ℂ D, z.re < 0) ∧ IsControllable D B ∧ IsObservable D C := by
  simp only [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromBlocks_multiply, fromRows_mul_fromCols,
    fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hc ho
  rw [← fromBlocks_zero, fromBlocks_inj] at hc ho
  have hD := stable_retained_block hA hQ hc.1 ho.1 hc.2.2.1 ho.2.2.1 hgap
  refine ⟨hD, (posDef_reachabilityGramian_iff hD B).mp ?_,
    isObservable_of_lyapunov_of_re_ne_zero (fun z hz ↦ (hD z hz).ne) hQ ho.1⟩
  rwa [← (reachabilityGramian_spec hD B).2.2 P hc.1]

/-- **Stability and minimality of balanced truncation.** In balanced coordinates
`s` and `t` list the retained and discarded Hankel singular values. Repetitions within
either list are allowed. The discarded values are automatically nonnegative since
stability makes the full reachability Gramian positive semidefinite. -/
theorem stable_balanced_truncation {s : n → ℝ} {t : k → ℝ}
    (hs : ∀ i, 0 < s i) (hgap : ∀ i j, s i ≠ t j)
    (hA : ∀ z ∈ spectrum ℂ (fromBlocks D E F H), z.re < 0)
    (hc : let W := fromBlocks (diagonal fun i => (s i : ℂ)) 0 0 (diagonal fun j => (t j : ℂ));
      fromBlocks D E F H * W + W * (fromBlocks D E F H)ᴴ +
        fromRows B B₂ * (fromRows B B₂)ᴴ = 0)
    (ho : let W := fromBlocks (diagonal fun i => (s i : ℂ)) 0 0 (diagonal fun j => (t j : ℂ));
      (fromBlocks D E F H)ᴴ * W + W * fromBlocks D E F H +
        (fromCols C C₂)ᴴ * fromCols C C₂ = 0) :
    (∀ z ∈ spectrum ℂ D, z.re < 0) ∧ IsControllable D B ∧ IsObservable D C := by
  have h : (diagonal fun i => (s i : ℂ)).PosDef :=
    posDef_diagonal_iff.mpr fun i => by exact_mod_cast hs i
  refine stable_truncation_of_disjoint_spectra hA hc ho h h ?_
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, spectrum_diagonal, spectrum_diagonal]
  rw [Set.disjoint_left]
  rintro z ⟨i, rfl⟩ ⟨j, he⟩
  have ht : 0 ≤ t j := by
    let W := fromBlocks (diagonal fun i => (s i : ℂ)) 0 0 (diagonal fun j => (t j : ℂ))
    have spec := reachabilityGramian_spec hA (fromRows B B₂)
    have hW : W.PosSemidef := by
      rw [spec.2.2 W hc]
      exact spec.1
    simpa [W] using (Complex.nonneg_iff.mp (hW.diag_nonneg (i := Sum.inr j))).1
  -- Each range witness applies a lambda to its index, hiding the product from rewrites.
  -- Beta-reduce these applications to expose both products before casting back to ℝ.
  change (t j : ℂ) * t j = (s i : ℂ) * s i at he
  have he' : t j * t j = s i * s i := by exact_mod_cast he
  have heq : (s i - t j) * (s i + t j) = 0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.mpr (hgap i j)) (add_pos_of_pos_of_nonneg (hs i) ht).ne') heq

/-- **Stability and minimality of balanced truncation, by coordinates.** Suppose both
Lyapunov equations of a stable system are solved by the diagonal matrix of the values `η`, and
keep the coordinates in the range of an injective map `e`. If every retained value is positive
and differs from every discarded value, the retained subsystem is stable, controllable and
observable. Discarded values may repeat, vanish, or coincide with each other. -/
theorem stable_submatrix_of_diagonal_lyapunov {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix n n ℂ} {η : n → ℝ} {e : r → n} (he : Function.Injective e)
    (hpos : ∀ i, 0 < η (e i)) (hgap : ∀ i, ∀ j ∉ Set.range e, η j ≠ η (e i))
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0)
    (hc : A * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * Aᴴ + B * Bᴴ = 0)
    (ho : Aᴴ * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * A + Cᴴ * C = 0) :
    (∀ z ∈ spectrum ℂ (A.submatrix e e), z.re < 0) ∧
      IsControllable (A.submatrix e e) (B.submatrix e id) ∧
      IsObservable (A.submatrix e e) (C.submatrix id e) := by
  classical
  let σ : r ⊕ {j // j ∉ Set.range e} ≃ n :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  have hσl : ∀ i, σ (Sum.inl i) = e i := fun i => rfl
  have hσr : ∀ j, σ (Sum.inr j) = j.val := fun j => rfl
  have hAσ : A.submatrix σ σ = fromBlocks (A.submatrix e e) (A.submatrix e Subtype.val)
      (A.submatrix Subtype.val e) (A.submatrix Subtype.val Subtype.val) := by
    ext (i | i) (j | j) <;> simp [hσl, hσr]
  have hBσ : B.submatrix σ id = fromRows (B.submatrix e id) (B.submatrix Subtype.val id) := by
    ext (i | i) j <;> simp [hσl, hσr]
  have hCσ : C.submatrix id σ = fromCols (C.submatrix id e) (C.submatrix id Subtype.val) := by
    ext i (j | j) <;> simp [hσl, hσr]
  have hDσ : (diagonal fun i => (η i : ℂ)).submatrix σ σ =
      fromBlocks (diagonal fun i => (η (e i) : ℂ)) 0 0
        (diagonal fun j : {j // j ∉ Set.range e} => (η j : ℂ)) := by
    rw [submatrix_diagonal_equiv]
    ext (i | i) (j | j) <;> simp [diagonal_apply, hσl, hσr]
  let ρ := reindexAlgEquiv ℂ ℂ σ.symm
  have hρ : ∀ X, ρ X = X.submatrix σ σ := fun X => by
    simp only [ρ, coe_reindexAlgEquiv, reindex_apply, Equiv.symm_symm]
  have hspec : spectrum ℂ (A.submatrix σ σ) = spectrum ℂ A := by
    rw [← hρ, AlgEquiv.spectrum_eq]
  have hc' := congrArg ρ hc
  have ho' := congrArg ρ ho
  simp only [map_add, map_mul, map_zero] at hc' ho'
  simp only [hρ, submatrix_mul _ _ σ id σ Function.bijective_id, ← conjTranspose_submatrix]
    at hc' ho'
  rw [hAσ, hBσ, hDσ] at hc'
  rw [hAσ, hCσ, hDσ] at ho'
  rw [← hspec, hAσ] at hA
  exact stable_balanced_truncation hpos (fun i j => (hgap i j.val j.property).symm) hA hc' ho'

end Matrix
