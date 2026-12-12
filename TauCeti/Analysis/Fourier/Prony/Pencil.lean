/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mfweb
-/
module

public import TauCeti.Analysis.Fourier.Prony
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# The matrix pencil of an exponential sum

For samples `h n = ∑ j, c j * z j ^ n`, let `H s` have entries `h (s + i + k)`.
Multiplication on the right by the companion matrix of a monic polynomial vanishing at the nodes
advances the samples by one when the column count is its degree. For the square sections of size
`M`, the number of terms, this gives `det (ζ • H 0 - H 1) = det (H 0) * ∏ j, (ζ - z j)`.
Over an integral domain, with exactly `M` columns and at least `M` rows, the pencil recovers the
pairwise distinct nodes when each shifted weight `c j * z j ^ s` is nonzero. With more columns
the coefficient vector of the nodal polynomial lies in
the kernel of every section, so the pencil equation holds for every scalar.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, §10.2,
  Lemma 10.9 and equation (10.23).
-/

public section

open Finset Function Lagrange Matrix Polynomial

namespace TauCeti

/-- The rectangular Hankel matrix of exponential samples, starting at sample `s`. -/
def pronyHankel {R ι : Type*} [Semiring R] [Fintype ι] (z c : ι → R) (L K s : ℕ) :
    Matrix (Fin L) (Fin K) R :=
  Matrix.of fun i k ↦ ∑ j, c j * z j ^ (s + i.val + k.val)

@[simp]
theorem pronyHankel_apply {R ι : Type*} [Semiring R] [Fintype ι] (z c : ι → R) (L K s : ℕ)
    (i : Fin L) (k : Fin K) : pronyHankel z c L K s i k = ∑ j, c j * z j ^ (s + i.val + k.val) :=
  (rfl)

/-- Multiplying a sample matrix by the coefficient vector of a polynomial amounts to
multiplying each weight by the value of that polynomial at its node. -/
theorem pronyHankel_mulVec_degreeLTEquiv {R ι : Type*} [CommSemiring R] [Fintype ι]
    (z c : ι → R) (L K s : ℕ) (q : degreeLT R K) :
    pronyHankel z c L K s *ᵥ degreeLTEquiv R K q =
      fun i ↦ ∑ j, c j * z j ^ (s + i.val) * (q : R[X]).eval (z j) := by
  ext i
  simp only [mulVec, dotProduct, pronyHankel, of_apply, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_eq_sum_degreeLTEquiv q.property, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [pow_add]; ring

section CommRing

variable {R ι : Type*} [CommRing R] [Fintype ι] {z : ι → R} (c : ι → R)

/-- The companion matrix of any monic polynomial vanishing at the nodes advances the samples
in a Hankel section with as many columns as the degree of the polynomial. -/
theorem pronyHankel_mul_companion {p : R[X]} (hp : p.Monic) (hz : ∀ j, p.IsRoot (z j))
    (L s : ℕ) :
    pronyHankel z c L p.natDegree s * p.companion = pronyHankel z c L p.natDegree (s + 1) := by
  ext i k
  simp only [Matrix.mul_apply, pronyHankel, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hrow : ∑ b : Fin p.natDegree, z j ^ (b : ℕ) * p.companion b k = z j * z j ^ (k : ℕ) := by
    simpa only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congrFun (p.vecMul_companion_of_isRoot hp (hz j)) k
  calc ∑ b : Fin p.natDegree, c j * z j ^ (s + i.val + b.val) * p.companion b k
      = (c j * z j ^ (s + i.val)) * ∑ b : Fin p.natDegree, z j ^ (b : ℕ) * p.companion b k := by
        simp only [Finset.mul_sum, pow_add, mul_assoc]
    _ = _ := by rw [hrow]; simp [pow_add]; ring

end CommRing

/-- The determinant of the square Prony pencil factors over the nodes, including repeated nodes
and zero weights. -/
theorem det_smul_pronyHankel_sub {R : Type*} [CommRing R] {M : ℕ} (z c : Fin M → R) (ζ : R)
    (s : ℕ) :
    (ζ • pronyHankel z c M M s - pronyHankel z c M M (s + 1)).det =
      (pronyHankel z c M M s).det * ∏ j, (ζ - z j) := by
  nontriviality R
  let p := nodal univ z
  have hd : p.natDegree = M := by simp [p, natDegree_nodal]
  have hp : p.Monic := nodal_monic
  have hz (j) : p.IsRoot (z j) := eval_nodal_at_node (mem_univ j)
  let A := pronyHankel z c p.natDegree p.natDegree s
  have hfac : ζ • A - A * p.companion = A * (Matrix.scalar _ ζ - p.companion) := by
    simp [Matrix.mul_sub, Matrix.scalar_apply, ← smul_one_eq_diagonal]
  have hdet := congrArg Matrix.det hfac
  have heval : p.eval ζ = ∏ j, (ζ - z j) := eval_nodal (s := univ) (v := z)
  rw [det_mul, ← Matrix.eval_charpoly, p.charpoly_companion hp, heval] at hdet
  dsimp only [A] at hdet
  rwa [pronyHankel_mul_companion c hp hz, hd] at hdet

/-- When there are more columns than nodes, the coefficient vector of the nodal polynomial is
a nonzero common null vector for every choice of weights, every height and every shift. Thus
every scalar satisfies the generalized eigenvalue equation for the rectangular pencil. -/
theorem exists_forall_pronyHankel_mulVec_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {M K : ℕ} (z : Fin M → R) (hK : M < K) :
    ∃ v : Fin K → R, v ≠ 0 ∧ ∀ (c : Fin M → R) (L s : ℕ), pronyHankel z c L K s *ᵥ v = 0 := by
  let p := nodal univ z
  have hdeg : p ∈ degreeLT R K := by
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (p := p) nodal_monic.ne_zero).mp
    simpa [p, natDegree_nodal] using hK
  refine ⟨degreeLTEquiv R K ⟨p, hdeg⟩,
    fun h ↦ nodal_monic.ne_zero ((degreeLTEquiv_eq_zero_iff_eq_zero hdeg).mp h), ?_⟩
  intro c L s
  rw [pronyHankel_mulVec_degreeLTEquiv]
  ext i
  simp [p, eval_nodal_at_node (mem_univ _)]

/-- Each node is a generalized eigenvalue of the adjacent-sample pencil once there are at least
as many columns as terms. Neither distinct nodes nor nonzero weights are required. -/
theorem exists_pronyHankel_eigenvector {R : Type*} [CommRing R] [Nontrivial R] {M L K : ℕ}
    {z : Fin M → R} (c : Fin M → R) (hK : M ≤ K) (j : Fin M) (s : ℕ) :
    ∃ v : Fin K → R, v ≠ 0 ∧
      z j • (pronyHankel z c L K s *ᵥ v) = pronyHankel z c L K (s + 1) *ᵥ v := by
  let p := nodal (univ.erase j) z
  have hdeg : p ∈ degreeLT R K := by
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (p := p) nodal_monic.ne_zero).mp
    simp only [p, natDegree_nodal, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    have := j.pos
    omega
  refine ⟨degreeLTEquiv R K ⟨p, hdeg⟩,
    fun h ↦ nodal_monic.ne_zero ((degreeLTEquiv_eq_zero_iff_eq_zero hdeg).mp h), ?_⟩
  rw [pronyHankel_mulVec_degreeLTEquiv, pronyHankel_mulVec_degreeLTEquiv]
  ext l
  simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst i
    simp only [pow_add, pow_one]
    ring
  · simp [p, eval_nodal_at_node (mem_erase.mpr ⟨hij, mem_univ i⟩)]

/-- Taking the first `m` rows of a Prony matrix preserves its starting sample. -/
theorem pronyHankel_submatrix_castLE {R ι : Type*} [Semiring R] [Fintype ι] (z c : ι → R)
    {m L : ℕ} (hL : m ≤ L) (K s : ℕ) :
    (pronyHankel z c L K s).submatrix (Fin.castLE hL) id = pronyHankel z c m K s := by
  ext i k
  simp only [submatrix_apply, pronyHankel_apply, Fin.val_castLE, id_eq]

/-- Over an integral domain, suppose the nodes are pairwise distinct and every shifted weight
`c j * z j ^ s` is nonzero. With exactly as many columns as nodes and at least that many rows,
a nonzero vector solves the pencil equation exactly at a node. -/
theorem exists_pronyHankel_eigenvector_iff {R : Type*} [CommRing R] [IsDomain R] {M L : ℕ}
    {z : Fin M → R} (c : Fin M → R) (hL : M ≤ L) (hz : Injective z) (s : ℕ)
    (hc : ∀ j, c j * z j ^ s ≠ 0) (ζ : R) :
    (∃ v : Fin M → R, v ≠ 0 ∧ ζ • (pronyHankel z c L M s *ᵥ v) =
      pronyHankel z c L M (s + 1) *ᵥ v) ↔ ∃ j, ζ = z j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, heq⟩
    have hker : (ζ • pronyHankel z c M M s - pronyHankel z c M M (s + 1)) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, sub_eq_zero]
      have restrict (t : ℕ) : pronyHankel z c M M t *ᵥ v =
          (pronyHankel z c L M t *ᵥ v) ∘ Fin.castLE hL := by
        rw [← pronyHankel_submatrix_castLE z c hL]
        exact submatrix_mulVec_equiv _ v _ (Equiv.refl _)
      rw [restrict, restrict]
      exact congrArg (fun w ↦ w ∘ Fin.castLE hL) heq
    have hn := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
    rw [det_smul_pronyHankel_sub] at hn
    have hminor : pronyHankel z c M M s =
        hankelMatrix (fun k ↦ ∑ j, (c j * z j ^ s) * z j ^ k) M := by
      ext i k
      simp [pronyHankel, hankelMatrix_apply, pow_add, mul_assoc]
    rw [hminor, det_hankelMatrix] at hn
    have hdet := (prony z (fun j ↦ c j * z j ^ s) hz hc).2.1
    obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left hdet)
    exact ⟨j, sub_eq_zero.mp hj⟩
  · rintro ⟨j, rfl⟩
    exact exists_pronyHankel_eigenvector c le_rfl j s

end TauCeti
