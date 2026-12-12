/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Stability of balanced truncation

Suppose a stable system has block diagonal controllability and observability Gramians
`diag(P, R)` and `diag(Q, S)`. Keep the first state block `D` and discard the second.

* `Matrix.stable_truncation_of_disjoint_spectra` proves that the retained system is stable,
  controllable and observable if `P` and `Q` are positive definite and the spectra of
  `P Q` and `R S` are disjoint.
* `Matrix.stable_balanced_truncation` specializes this to balanced coordinates with
  disjoint lists of retained and discarded Hankel singular values.

## Proof

Dissipation puts the spectrum of `D` in the closed left half-plane. On an eigenspace
on the imaginary axis the two diagonal Lyapunov equations force zero output and
invariance under `P Q`. The two off-diagonal equations show that the coupling `F` into
the discarded block intertwines `P Q` and `R S` on that eigenspace. A common eigenvector
of `D` and `P Q` must therefore lie in the kernel of `F`, since the two products have no
common eigenvalue. Extending this vector by zero contradicts stability of the full system.

## References

* L. Pernebo and L. M. Silverman, *Model reduction via balanced state space representations*,
  IEEE Transactions on Automatic Control 27 (1982), 382–387.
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

private theorem dissipative_eigenvector (hQ : Q.PosDef)
    (h : Dᴴ * Q + Q * D + Cᴴ * C = 0) (hv : D *ᵥ v = μ • v) :
    2 * μ.re * (star v ⬝ᵥ Q *ᵥ v).re + (star (C *ᵥ v) ⬝ᵥ C *ᵥ v).re = 0 := by
  have he : Dᴴ * Q + Q * D = Q * D + (Q * D)ᴴ := by
    rw [conjTranspose_mul, hQ.isHermitian.eq, add_comm]
  have e := congrArg (fun M : Matrix n n ℂ => (star v ⬝ᵥ M *ᵥ v).re) h
  have him := (Complex.nonneg_iff.mp (hQ.posSemidef.dotProduct_mulVec_nonneg v)).2
  rw [he, add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mul_mulVec,
    star_dotProduct_add_conjTranspose_mulVec, ← mulVec_mulVec, hv, mulVec_smul,
    dotProduct_smul, smul_eq_mul, zero_mulVec, dotProduct_zero, Complex.zero_re,
    Complex.add_re, Complex.star_def, Complex.add_re, Complex.conj_re,
    Complex.mul_re, ← him] at e
  linarith

private theorem eigenspace_on_axis (hQ : Q.PosDef)
    (h : Dᴴ * Q + Q * D + Cᴴ * C = 0) (hm : μ.re = 0) (hv : D *ᵥ v = μ • v) :
    C *ᵥ v = 0 ∧ Dᴴ *ᵥ (Q *ᵥ v) = -μ • (Q *ᵥ v) := by
  have hz : C *ᵥ v = 0 := by
    by_contra hne
    have he := dissipative_eigenvector hQ h hv
    rw [hm] at he
    linarith [(Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hne)).1]
  have he := congrArg (fun M : Matrix n n ℂ => M *ᵥ v) h
  simp only [add_mulVec, ← mulVec_mulVec, hv, hz, mulVec_zero, add_zero, zero_mulVec,
    mulVec_smul] at he
  exact ⟨hz, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left he⟩

private theorem coupled_eigenspace (hP : P.PosDef) (hQ : Q.PosDef)
    (hp : D * P + P * Dᴴ + B * Bᴴ = 0) (hq : Dᴴ * Q + Q * D + Cᴴ * C = 0)
    (hr : F * P + R * Eᴴ + B₂ * Bᴴ = 0) (hs : Eᴴ * Q + S * F + C₂ᴴ * C = 0)
    (hm : μ.re = 0) (hv : D *ᵥ v = μ • v) :
    D *ᵥ ((P * Q) *ᵥ v) = μ • ((P * Q) *ᵥ v) ∧
      F *ᵥ ((P * Q) *ᵥ v) = (R * S) *ᵥ (F *ᵥ v) := by
  obtain ⟨hc, hx⟩ := eigenspace_on_axis hQ hq hm hv
  have hp' : Dᴴᴴ * P + P * Dᴴ + Bᴴᴴ * Bᴴ = 0 := by simpa using hp
  obtain ⟨hb, hy⟩ := eigenspace_on_axis hP hp' (by simp [hm] : (-μ).re = 0) hx
  simp only [conjTranspose_conjTranspose, neg_neg] at hy
  refine ⟨by rw [← mulVec_mulVec]; exact hy, ?_⟩
  have he := congrArg (fun M : Matrix k n ℂ => M *ᵥ v) hs
  have hf := congrArg (fun M : Matrix k n ℂ => M *ᵥ (Q *ᵥ v)) hr
  simp only [add_mulVec, ← mulVec_mulVec, hc, hb, mulVec_zero, add_zero, zero_mulVec] at he hf
  rw [eq_neg_of_add_eq_zero_left he, mulVec_neg, ← sub_eq_add_neg, sub_eq_zero] at hf
  simp only [← mulVec_mulVec]
  exact hf

variable [DecidableEq n] [DecidableEq k]

private theorem exists_common_eigenvector (hμ : μ ∈ spectrum ℂ D)
    (h : ∀ w, D *ᵥ w = μ • w → D *ᵥ (P *ᵥ w) = μ • (P *ᵥ w)) :
    ∃ w : n → ℂ, w ≠ 0 ∧ D *ᵥ w = μ • w ∧ ∃ c : ℂ, P *ᵥ w = c • w := by
  let W := Module.End.eigenspace D.mulVecLin μ
  have he (w : n → ℂ) : w ∈ W ↔ D *ᵥ w = μ • w := by
    simp only [W, Module.End.mem_eigenspace_iff, mulVecLin_apply]
  obtain ⟨v, hv, hvμ⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have : Nontrivial W := ⟨⟨⟨v, (he v).mpr hvμ⟩, 0, fun h0 => hv (congrArg Subtype.val h0)⟩⟩
  let L : Module.End ℂ W :=
    P.mulVecLin.restrict fun w hw => (he _).mpr (h w ((he w).mp hw))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  exact ⟨w, fun ew => hw.2 (Subtype.ext ew), (he w).mp w.property, c,
    congrArg Subtype.val hw.apply_eq_smul⟩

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
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hp : D * P + P * Dᴴ + B * Bᴴ = 0) (hq : Dᴴ * Q + Q * D + Cᴴ * C = 0)
    (hr : F * P + R * Eᴴ + B₂ * Bᴴ = 0) (hs : Eᴴ * Q + S * F + C₂ᴴ * C = 0)
    (hgap : Disjoint (spectrum ℂ (P * Q)) (spectrum ℂ (R * S))) :
    ∀ μ ∈ spectrum ℂ D, μ.re < 0 := by
  intro μ hμ
  obtain ⟨v, hv, hev⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have he := dissipative_eigenvector hQ hq hev
  have ht := (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hv)).1
  have hu := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (C *ᵥ v))).1
  have hle : μ.re ≤ 0 := by
    by_contra! hpos
    linarith [mul_pos hpos ht]
  rcases hle.eq_or_lt with hm | hm
  · exact no_axis_of_disjoint hA hgap
      (fun _ hw => coupled_eigenspace hP hQ hp hq hr hs hm hw) hμ
  exact hm

private theorem observable_of_stable_block (hD : ∀ z ∈ spectrum ℂ D, z.re < 0)
    (hQ : Q.PosDef) (hq : Dᴴ * Q + Q * D + Cᴴ * C = 0) : IsObservable D C := by
  rw [isObservable_iff_forall_mulVec_eq_smul]
  intro μ v hv hc
  by_contra hne
  have hn := hD μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hne, hv⟩)
  have he := dissipative_eigenvector hQ hq hv
  rw [hc, dotProduct_zero, Complex.zero_re] at he
  have ht := (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hne)).1
  linarith [mul_neg_of_neg_of_pos hn ht]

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
  have hD := stable_retained_block hA hP hQ hc.1 ho.1 hc.2.2.1 ho.2.2.1 hgap
  refine ⟨hD, (posDef_reachabilityGramian_iff hD B).mp ?_, observable_of_stable_block hD hQ ho.1⟩
  rwa [← (reachabilityGramian_spec hD B).2.2 P hc.1]

/-- **Stability and minimality of balanced truncation.** In balanced coordinates
`s` and `t` list the retained and discarded Hankel singular values. Repetitions within
either list are allowed; the lists need neither an ordering nor a positive lower
bound on the discarded values. -/
theorem stable_balanced_truncation {s : n → ℝ} {t : k → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ j, 0 ≤ t j) (hgap : ∀ i j, s i ≠ t j)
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
  change (t j : ℂ) * t j = (s i : ℂ) * s i at he
  have he' : t j * t j = s i * s i := by exact_mod_cast he
  have heq : (s i - t j) * (s i + t j) = 0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.mpr (hgap i j)) (add_pos_of_pos_of_nonneg (hs i) (ht j)).ne') heq

end Matrix
