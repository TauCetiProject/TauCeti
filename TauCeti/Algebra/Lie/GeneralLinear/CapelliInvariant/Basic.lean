/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.SpectralPolynomial
public import TauCeti.Algebra.Lie.UniversalEnveloping.CharacterTwist
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.GeneratorMatrix
import TauCeti.Algebra.Polynomial.Taylor

/-!
# The Capelli invariants of `gl n`

The **Capelli polynomial** of `gl n` is the column-ordered determinant

`A(u) = ∑ σ, sign σ • ∏ c, (E_{σ c, c} + δ_{σ c, c} (u - c)) ∈ U(gl n)[u]`,

where the columns `c = 0, …, n - 1` are multiplied from left to right. It is monic of
degree at most `n`, with equality over a nontrivial coefficient ring. Its coefficients are the
**Capelli invariants** `C_r` of `gl n`: `A(u) = ∑ r ≤ n, C_r u ^ (n - r)`, and `C_r = 0` for
`r > n`. They are central in `U(gl n)` over every commutative ring.

As for the Gelfand invariants (`TauCeti.gelfandInvariant`), an injection of index sets induces an
embedding of general linear Lie algebras, and the images in `U(gl n)` of the invariants of the
upper-left corners `gl 1 ⊆ ⋯ ⊆ gl n` pairwise commute. These images are the **Capelli
generators** `TauCeti.capelliGenerator`.

For a scalar `t`, the automorphism of `U(gl n)` with `X ↦ X + t tr X` on `gl n` describes the twist
of a `gl n`-module by the Lie character `t tr`, which for an integer `t` is the differential of the
`t`-th power of the determinant. It translates the Capelli polynomial by `t`.

## Main definitions

* `TauCeti.capelliPolynomial`: the Capelli polynomial `A(u)`.
* `TauCeti.capelliInvariant`: the Capelli invariant `C_r`, the coefficient of `u ^ (n - r)` in
  `A(u)` for `r ≤ n`, and zero for `r > n`.
* `TauCeti.capelliGenerator`: the image in `U(gl n)` of the Capelli invariant `C_r` of the
  upper-left corner `gl k`. It is zero for `r > k`.

## Main results

* `TauCeti.eval_capelliPolynomial`: the value of `A(u)` at a scalar is the full quantum minor of the
  matrix of generators.
* `TauCeti.capelliPolynomial_eq_sum`: `A(u) = ∑ r ≤ n, C_r u ^ (n - r)`.
* `TauCeti.capelliInvariant_mem_center`: the Capelli invariants are central.
* `Function.Embedding.map_glEmbedding_capelliInvariant`: the image of a Capelli invariant `C_r` of
  `gl k`, `r ≤ k`, along a corner embedding is the coefficient of `u ^ (k - r)` in the corresponding
  principal quantum minor.
* `TauCeti.commute_capelliGenerator`: the Capelli generators pairwise commute.
* `TauCeti.envelopingShift_traceLieCharacter_capelliPolynomial` and
  `TauCeti.envelopingShift_traceLieCharacter_capelliInvariant`: the determinant shift.

## References

* A. Molev, *Gelfand-Tsetlin bases for classical Lie algebras*, in Handbook of Algebra, Vol. 4
  (2006), 109–170, (2.21)–(2.22).
* A. Molev, M. Nazarov and G. Olshanski, *Yangians and classical Lie algebras*, Theorem 2.10 and
  Remark 2.11.
-/

public section

open Finset Matrix Polynomial UniversalEnvelopingAlgebra

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.isLieAbelian_of_commRing

variable (K : Type*) [CommRing K]

section Invariant

variable (n : ℕ)

local notation "Ugl" => UniversalEnvelopingAlgebra K (Matrix (Fin n) (Fin n) K)

/-- The **Capelli polynomial** `A(u)` of `gl n`: the column-ordered determinant of the matrix with
entries `Eᵢⱼ + δᵢⱼ (u - j)`, as a polynomial in `u` over `U(gl n)`. -/
noncomputable def capelliPolynomial : Ugl[X] :=
  (glGeneratorMatrix K (Fin n)).quantumMinorPoly id id

/-- The Capelli polynomial is the full quantum minor of the matrix of generators, as a polynomial
in the spectral parameter. -/
theorem capelliPolynomial_def :
    capelliPolynomial K n = (glGeneratorMatrix K (Fin n)).quantumMinorPoly id id :=
  (rfl)

/-- In rank zero the Capelli polynomial is one. -/
@[simp]
theorem capelliPolynomial_zero : capelliPolynomial K 0 = 1 := by
  rw [capelliPolynomial_def, quantumMinorPoly_fin_zero]

/-- The value of the Capelli polynomial at a scalar `u` is the full quantum minor at `u`. -/
@[simp]
theorem eval_capelliPolynomial (u : K) :
    (capelliPolynomial K n).eval (algebraMap K Ugl u) =
      (glGeneratorMatrix K (Fin n)).quantumMinor u id id := by
  rw [capelliPolynomial_def, eval_quantumMinorPoly]

/-- The Capelli polynomial of `gl n` is monic. -/
theorem monic_capelliPolynomial : (capelliPolynomial K n).Monic :=
  monic_quantumMinorPoly_self _ Function.injective_id

/-- The Capelli polynomial of `gl n` has degree at most `n`. -/
theorem natDegree_capelliPolynomial_le : (capelliPolynomial K n).natDegree ≤ n :=
  natDegree_quantumMinorPoly_le _ _ _

/-- The **Capelli invariant** `C_r` of degree `r` in `U(gl n)`: the coefficient of `u ^ (n - r)` in
the Capelli polynomial for `r ≤ n`, and zero for `r > n`. -/
noncomputable def capelliInvariant (r : ℕ) : Ugl :=
  if r ≤ n then (capelliPolynomial K n).coeff (n - r) else 0

/-- The Capelli invariant `C_r` is the coefficient of `u ^ (n - r)` in the Capelli polynomial for
`r ≤ n`, and zero for `r > n`. -/
theorem capelliInvariant_def (r : ℕ) :
    capelliInvariant K n r = if r ≤ n then (capelliPolynomial K n).coeff (n - r) else 0 :=
  (rfl)

variable {n}

/-- For `r ≤ n` the Capelli invariant `C_r` is the coefficient of `u ^ (n - r)`. -/
theorem capelliInvariant_of_le {r : ℕ} (hr : r ≤ n) :
    capelliInvariant K n r = (capelliPolynomial K n).coeff (n - r) :=
  ite_eq_left hr

/-- The Capelli invariants of `gl n` of degree larger than `n` vanish. -/
@[simp]
theorem capelliInvariant_of_lt {r : ℕ} (hr : n < r) : capelliInvariant K n r = 0 :=
  ite_eq_right hr.not_ge

/-- The coefficients of the Capelli polynomial are the Capelli invariants in reverse order. -/
theorem coeff_capelliPolynomial {k : ℕ} (hk : k ≤ n) :
    (capelliPolynomial K n).coeff k = capelliInvariant K n (n - k) := by
  rw [capelliInvariant_of_le K (Nat.sub_le n k), Nat.sub_sub_self hk]

variable (n)

/-- The Capelli invariant of degree zero is one. -/
@[simp]
theorem capelliInvariant_zero : capelliInvariant K n 0 = 1 := by
  rw [capelliInvariant_of_le K n.zero_le, Nat.sub_zero, capelliPolynomial_def,
    coeff_quantumMinorPoly_self _ Function.injective_id]

/-- **The Capelli polynomial in terms of the Capelli invariants**:
`A(u) = ∑ r ≤ n, C_r u ^ (n - r)`. -/
theorem capelliPolynomial_eq_sum :
    capelliPolynomial K n = ∑ r ∈ range (n + 1), C (capelliInvariant K n r) * X ^ (n - r) := by
  have hdeg := Nat.lt_succ_of_le (natDegree_capelliPolynomial_le K n)
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ hdeg, ← sum_range_reflect]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [show n + 1 - 1 - r = n - r by omega, capelliInvariant_of_le K hr']

/-- **The Capelli invariants are central** in the universal enveloping algebra of `gl n`. -/
theorem capelliInvariant_mem_center (r : ℕ) :
    capelliInvariant K n r ∈ Subalgebra.center K Ugl := by
  refine (mem_center_iff_forall_commute_glGeneratorMatrix K (Fin n)).mpr fun a b ↦ ?_
  rcases le_or_gt r n with hr | hr
  · rw [capelliInvariant_of_le K hr, capelliPolynomial_def]
    exact commute_coeff_quantumMinorPoly_self _
      (hasMatrixUnitLieRelations_glGeneratorMatrix K (Fin n)) id (by simp) _
  · rw [capelliInvariant_of_lt K hr]
    exact Commute.zero_right _

/-- Any two Capelli invariants commute. -/
theorem commute_capelliInvariant (r s : ℕ) :
    Commute (capelliInvariant K n r) (capelliInvariant K n s) :=
  Subalgebra.mem_center_iff.mp (capelliInvariant_mem_center K n s) _

/-! ### The determinant shift -/

/-- **The determinant shift of the Capelli polynomial.** The automorphism `X ↦ X + t tr X` of
`U(gl n)` carries the Capelli polynomial `A(u)` to `A(u + t)`. -/
theorem envelopingShift_traceLieCharacter_capelliPolynomial (t : K) :
    (capelliPolynomial K n).map
        ((t • traceLieCharacter K (Fin n)).envelopingShift : Ugl →+* Ugl) =
      (capelliPolynomial K n).comp (X + C (algebraMap K Ugl t)) := by
  rw [capelliPolynomial_def, RingHom.map_quantumMinorPoly,
    ← quantumMinorPoly_add_diagonal _ _ _ fun _ _ ↦ (Algebra.commutes t _).symm]
  congr 1
  ext i j
  simp only [map_apply, Matrix.add_apply, glGeneratorMatrix_apply, RingHom.coe_coe,
    LieAlgebra.LieCharacter.envelopingShift_ι]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, trace_single_eq_of_ne]

/-- **The determinant shift of the Capelli invariants.** The automorphism `X ↦ X + t tr X` of
`U(gl n)` carries `C_r` to `∑ s ≤ r, (n - s).choose (r - s) t ^ (r - s) C_s`. -/
theorem envelopingShift_traceLieCharacter_capelliInvariant (t : K) (r : ℕ) :
    (t • traceLieCharacter K (Fin n)).envelopingShift (capelliInvariant K n r) =
      ∑ s ∈ range (r + 1),
        ((n - s).choose (r - s) * t ^ (r - s) : K) • capelliInvariant K n s := by
  rcases le_or_gt r n with hr | hr
  · have h := congrArg (fun p : Ugl[X] ↦ p.coeff (n - r))
      (envelopingShift_traceLieCharacter_capelliPolynomial K n t)
    simp only [coeff_map, ← capelliInvariant_of_le K hr] at h
    -- Expand the coefficient of `A(u + t)`, and drop the coefficients of `A` beyond its degree.
    have hdeg := natDegree_capelliPolynomial_le K n
    refine h.trans ?_
    rw [← taylor_apply, coeff_taylor_eq_sum (Nat.lt_succ_of_le hdeg),
      ← sum_subset (range_mono (Nat.succ_le_succ hr)) fun s _ hs ↦ ?_, ← sum_range_reflect]
    · refine sum_congr rfl fun s hs ↦ ?_
      have hs' : s ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hs)
      have hcomm : capelliInvariant K n s * algebraMap K Ugl t ^ (r - s) =
          t ^ (r - s) • capelliInvariant K n s := by
        rw [Algebra.smul_def, Algebra.commutes, map_pow]
      rw [show r + 1 - 1 - s = r - s by omega, show r - s + (n - r) = n - s by omega,
        ← capelliInvariant_of_le K (hs'.trans hr), hcomm, mul_smul, Nat.cast_smul_eq_nsmul,
        Nat.choose_symm_of_eq_add (show n - s = n - r + (r - s) by omega)]
    · rw [mem_range] at hs
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  · rw [capelliInvariant_of_lt K hr, map_zero]
    refine (sum_eq_zero fun s _ ↦ ?_).symm
    rcases le_or_gt s n with hs | hs
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_smul]
    · rw [capelliInvariant_of_lt K hs, smul_zero]

end Invariant

section Embedding

variable {K} {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The image of the Capelli polynomial of `gl k` along a corner embedding `f : Fin k ↪ ι` is the
principal quantum minor of the generators of `gl ι` on the tuple `f`. -/
theorem _root_.Function.Embedding.map_glEmbedding_capelliPolynomial (f : Fin k ↪ ι) :
    (capelliPolynomial K k).map
        (UniversalEnvelopingAlgebra.map K (glEmbedding K f) :
          UniversalEnvelopingAlgebra K (Matrix (Fin k) (Fin k) K) →+*
            UniversalEnvelopingAlgebra K (Matrix ι ι K)) =
      (glGeneratorMatrix K ι).quantumMinorPoly f f := by
  rw [capelliPolynomial_def, RingHom.map_quantumMinorPoly, AlgHom.coe_toRingHom,
    map_glEmbedding_glGeneratorMatrix, quantumMinorPoly_submatrix _ f.injective,
    Function.comp_id]

/-- The image of the Capelli invariant `C_r` of `gl k`, `r ≤ k`, along a corner embedding
`f : Fin k ↪ ι` is the coefficient of `u ^ (k - r)` in the principal quantum minor on the tuple
`f`. -/
theorem _root_.Function.Embedding.map_glEmbedding_capelliInvariant (f : Fin k ↪ ι) {r : ℕ}
    (hr : r ≤ k) :
    UniversalEnvelopingAlgebra.map K (glEmbedding K f) (capelliInvariant K k r) =
      ((glGeneratorMatrix K ι).quantumMinorPoly f f).coeff (k - r) := by
  rw [capelliInvariant_of_le K hr, ← f.map_glEmbedding_capelliPolynomial, coeff_map,
    AlgHom.coe_toRingHom]

end Embedding

section Chain

variable {k n : ℕ}

/-- The **Capelli generator** of degree `r` at level `k ≤ n`: the image in `U(gl n)` of the Capelli
invariant `C_r` of the upper-left corner `gl k`. It is zero for `r > k`. -/
noncomputable def capelliGenerator (hk : k ≤ n) (r : ℕ) :
    UniversalEnvelopingAlgebra K (Matrix (Fin n) (Fin n) K) :=
  UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb hk)) (capelliInvariant K k r)

/-- The Capelli generator is the image of a Capelli invariant along the corner embedding. -/
theorem capelliGenerator_def (hk : k ≤ n) (r : ℕ) :
    capelliGenerator K hk r =
      UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb hk))
        (capelliInvariant K k r) :=
  (rfl)

/-- At the top level the Capelli generators are the Capelli invariants of `gl n`. -/
@[simp]
theorem capelliGenerator_self (r : ℕ) :
    capelliGenerator K (le_refl n) r = capelliInvariant K n r := by
  rw [capelliGenerator_def, UniversalEnvelopingAlgebra.map_glEmbedding_castLEEmb_refl]

/-- The Capelli generators of degree zero are one. -/
@[simp]
theorem capelliGenerator_zero (hk : k ≤ n) : capelliGenerator K hk 0 = 1 := by
  rw [capelliGenerator_def, capelliInvariant_zero, map_one]

/-- The Capelli generators at level `k` of degree larger than `k` vanish. -/
@[simp]
theorem capelliGenerator_of_lt (hk : k ≤ n) {r : ℕ} (hr : k < r) :
    capelliGenerator K hk r = 0 := by
  rw [capelliGenerator_def, capelliInvariant_of_lt K hr, map_zero]

/-- The Capelli generators of `U(gl (n + 1))` below the top level are the images of those of
`U(gl n)` along the corner embedding. -/
theorem map_glEmbedding_castSuccEmb_capelliGenerator (hk : k ≤ n) (r : ℕ) :
    UniversalEnvelopingAlgebra.map K (glEmbedding K Fin.castSuccEmb) (capelliGenerator K hk r) =
      capelliGenerator K (hk.trans n.le_succ) r := by
  rw [capelliGenerator_def, map_glEmbedding_castSuccEmb_castLEEmb, capelliGenerator_def]

/-- A Capelli generator at level `k` commutes with the image of `U(gl k)`. -/
theorem commute_capelliGenerator_map_glEmbedding (hk : k ≤ n) (r : ℕ)
    (u : UniversalEnvelopingAlgebra K (Matrix (Fin k) (Fin k) K)) :
    Commute (capelliGenerator K hk r)
      (UniversalEnvelopingAlgebra.map K (glEmbedding K (Fin.castLEEmb hk)) u) :=
  (Commute.map (Subalgebra.mem_center_iff.mp (capelliInvariant_mem_center K k r) u) _).symm

/-- **The Capelli generators pairwise commute**, across all levels and degrees. -/
theorem commute_capelliGenerator {k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n) (r s : ℕ) :
    Commute (capelliGenerator K hk r) (capelliGenerator K hk' s) := by
  rw [capelliGenerator_def, capelliGenerator_def]
  exact commute_map_glEmbedding_castLEEmb_of_mem_center hk hk'
    (capelliInvariant_mem_center K k r) (capelliInvariant_mem_center K k' s)

end Chain

end TauCeti
