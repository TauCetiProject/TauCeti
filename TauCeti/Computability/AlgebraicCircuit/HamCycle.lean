/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.Computability.AlgebraicCircuit.Valiant
public import TauCeti.LinearAlgebra.Matrix.HamCycleSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# The Hamiltonian cycle family is in VNP

The `n`-th member of the Hamiltonian cycle family `TauCeti.hcFamily R` is the Hamiltonian cycle
sum `Matrix.hamCycleSum` of the generic `n × n` matrix, whose entry in row `i` and column `j` is
the variable `finProdFinEquiv (i, j)`, of value `n * i + j`, among `n * n` variables. It is `0`
for `n ≤ 1`, and for `n ≥ 3` its monomials are the directed Hamiltonian cycles of the complete
digraph on `n` vertices. Over every commutative ring this family is in Valiant's class `VNP R`
(`TauCeti.hcFamily_mem_VNP`).

The witness in `VP R` encodes a Hamiltonian cycle on `Fin n`, `n ≥ 2`, by a permutation matrix.
Add `n * n` variables `e_{a t}`, read "vertex `a` sits at position `t`", to the variables `x_{a b}`
of the generic matrix. The polynomial
`PM = ∏_a ∑_t e_{a t} ∏_{u ≠ t} (1 - e_{a u}) · ∏_t ∑_a e_{a t} ∏_{b ≠ a} (1 - e_{b t})` is, at
a `0`/`1` matrix, `1` if it is a permutation matrix and `0` otherwise
(`Finset.sum_ite_mem_mul_prod_erase_one_sub_ite_mem`, one row or column at a time). At the
permutation matrix of `τ`, the polynomial `e_{0 0} · ∏_t ∑_{a, b} e_{a t} e_{b, t + 1} x_{a b}` is
`∏_t x_{τ t, τ (t + 1)}` if `τ 0 = 0` and `0` otherwise, positions read modulo `n`. So the subset
sum of their product over the `e_{a t}` is the sum of `∏_t x_{τ t, τ (t + 1)}` over the
permutations `τ` fixing `0`, which is the Hamiltonian cycle sum by
`Matrix.hamCycleSum_eq_sum_finRotate`. For `n ≤ 1` the witness is `0`. The witness has
`2 n²` variables, total degree at most `2 n (n + 1) + 3 n + 1`, and a circuit with at most
`32 (n + 1) ^ 3` gates (counted with `Finset.computes_sum` and `Finset.computes_prod`), so the
bound `32 (X + 1) ^ 3` witnesses it in `VP R`.

## Main declarations

* `TauCeti.hcFamily`: the Hamiltonian cycle sums of the generic square matrices, as a family of
  polynomials.
* `TauCeti.hcFamily_mem_VNP`: over a commutative ring, the Hamiltonian cycle family is in
  `VNP R`.

## References

* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1
  (2024), §2.8, pp. 15–16, for the Hamilton cycle polynomials.
* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, version 9.0.3,
  Def. 3.2, p. 27, for `VNP`.
-/

public section

noncomputable section

open MvPolynomial Finset Equiv

namespace TauCeti

universe v

/-- The family of the Hamiltonian cycle sums of the generic square matrices: the `n`-th member is
`Matrix.hamCycleSum` of the generic `n × n` matrix, with its entry in row `i` and column `j`
renamed to the variable `finProdFinEquiv (i, j)`, of value `n * i + j`, among `n * n`
variables. -/
@[expose]
def hcFamily (R : Type v) [CommSemiring R] : PolyFamily R where
  nvars n := n * n
  poly n := rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).hamCycleSum

section CommSemiring

variable (R : Type v) [CommSemiring R]

@[simp]
theorem hcFamily_nvars (n : ℕ) : (hcFamily R).nvars n = n * n :=
  rfl

@[simp]
theorem hcFamily_poly (n : ℕ) :
    (hcFamily R).poly n =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).hamCycleSum :=
  rfl

end CommSemiring

section Indicator

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]

/-- The permutation-matrix indicator `∏_a ∑_t E a t ∏_{u ≠ t} (1 - E a u)` times the same product
over the columns: at a `0`/`1` matrix it is `1` exactly when every row and every column has a
single `1`. -/
private def permIndicator (E : ι → ι → A) : A :=
  (∏ a, ∑ t, E a t * ∏ u ∈ univ.erase t, (1 - E a u)) *
    ∏ t, ∑ a, E a t * ∏ b ∈ univ.erase a, (1 - E b t)

private theorem map_permIndicator {B F : Type*} [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (E : ι → ι → A) :
    f (permIndicator E) = permIndicator fun a t ↦ f (E a t) := by
  simp [permIndicator, map_prod, map_sum]

/-- At the indicator matrix of `T ⊆ ι × ι`, `permIndicator` is `1` when `T` is the graph
`{(τ t, t)}` of a permutation `τ`, and `0` otherwise. -/
private theorem permIndicator_ite_mem (T : Finset (ι × ι)) :
    permIndicator (fun a t ↦ if (a, t) ∈ T then (1 : A) else 0) =
      if ∃ τ : Perm ι, ∀ a t, (a, t) ∈ T ↔ a = τ t then 1 else 0 := by
  have hrow := fun a ↦ sum_ite_mem_mul_prod_erase_one_sub_ite_mem (R := A)
    {t | (a, t) ∈ T}
  have hcol := fun t ↦ sum_ite_mem_mul_prod_erase_one_sub_ite_mem (R := A)
    {a | (a, t) ∈ T}
  simp only [mem_filter, mem_univ, true_and] at hrow hcol
  rw [permIndicator]
  simp only [hrow, hcol, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one, card_eq_one]
  refine if_congr ⟨fun ⟨hr, hc⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ⟨fun a ↦ ⟨τ⁻¹ a, ?_⟩, fun t ↦ ⟨τ t, ?_⟩⟩⟩
    rfl rfl
  · choose f hf using hc
    have hmem : ∀ a t, (a, t) ∈ T ↔ a = f t := fun a t ↦ by
      simpa using congrArg (a ∈ ·) (hf t)
    have hinj : Function.Injective f := fun t₁ t₂ h ↦ by
      obtain ⟨u, hu⟩ := hr (f t₁)
      have h₁ : t₁ ∈ ({t | (f t₁, t) ∈ T} : Finset ι) := by simp [hmem]
      have h₂ : t₂ ∈ ({t | (f t₁, t) ∈ T} : Finset ι) := by simp [hmem, h]
      rw [hu, mem_singleton] at h₁ h₂
      rw [h₁, h₂]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun a t ↦ by
      simp [hmem]⟩
  · ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hτ, Perm.inv_def]
    exact ⟨fun h ↦ by rw [h, symm_apply_apply], fun h ↦ by rw [h, apply_symm_apply]⟩
  · ext a
    simp [hτ]

/-- Summing `permIndicator · G` over the `0`/`1` matrices keeps exactly the permutation
matrices: the sum is that of `G` at the permutation matrices `(a, t) ↦ [a = τ t]`. -/
private theorem sum_permIndicator_mul (G : (ι → ι → A) → A) :
    ∑ T : Finset (ι × ι), permIndicator (fun a t ↦ if (a, t) ∈ T then (1 : A) else 0) *
        G (fun a t ↦ if (a, t) ∈ T then 1 else 0) =
      ∑ τ : Perm ι, G fun a t ↦ if a = τ t then 1 else 0 := by
  let graph : Perm ι → Finset (ι × ι) := fun τ ↦ {p | p.1 = τ p.2}
  have hgraph : ∀ T : Finset (ι × ι),
      (∃ τ : Perm ι, ∀ a t, (a, t) ∈ T ↔ a = τ t) ↔ T ∈ univ.image graph := fun T ↦ by
    simp only [mem_image, mem_univ, true_and]
    refine exists_congr fun τ ↦ ⟨fun h ↦ ?_, fun h a t ↦ ?_⟩
    · ext ⟨a, t⟩
      simp [graph, h]
    · simp [← h, graph]
  have hinj : Function.Injective graph := fun τ₁ τ₂ h ↦ by
    ext t
    have hmem : (τ₁ t, t) ∈ graph τ₂ := by
      rw [← h]
      simp [graph]
    simpa [graph] using hmem
  simp only [permIndicator_ite_mem, hgraph, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image fun τ₁ _ τ₂ _ h ↦ hinj h]
  simp [graph]

end Indicator

section Witness

variable {A : Type*} [CommRing A] {k : ℕ}

/-- The Hamiltonian cycle witness `PM(E) · (E 0 0 · ∏_t ∑_{a, b} E a t · E b (t + 1) · x a b)`
on `k + 2` vertices, positions read modulo `k + 2`. -/
private def hcTerm (E x : Fin (k + 2) → Fin (k + 2) → A) : A :=
  permIndicator E * (E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b)

private theorem map_hcTerm {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (E x : Fin (k + 2) → Fin (k + 2) → A) :
    f (hcTerm E x) = hcTerm (fun a t ↦ f (E a t)) fun a b ↦ f (x a b) := by
  simp [hcTerm, map_permIndicator, map_prod, map_sum]

/-- Summed over the `0`/`1` matrices `E`, the witness is the Hamiltonian cycle sum of `x`. -/
private theorem sum_hcTerm (x : Fin (k + 2) → Fin (k + 2) → A) :
    ∑ T : Finset (Fin (k + 2) × Fin (k + 2)),
        hcTerm (fun a t ↦ if (a, t) ∈ T then (1 : A) else 0) x =
      Matrix.hamCycleSum (Matrix.of x) := by
  simp only [hcTerm]
  rw [sum_permIndicator_mul fun E ↦ E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) *
    x a b, Matrix.hamCycleSum_eq_sum_finRotate, sum_filter]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp [ite_mul, eq_comm]

variable {R : Type v} [CommRing R]

/-- The entry `1 - p` of `permIndicator` costs five gates over an input `p`. -/
private theorem computes_one_sub {V : Type*} {p : MvPolynomial V R} (hp : Computes p 1) :
    Computes (1 - p) 5 := by
  have h := (computes_C (V := V) (1 : R)).add ((computes_C (-1 : R)).mul hp)
  rwa [map_one, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at h

/-- One row or column factor `∑_t F t ∏_{u ≠ t} (1 - F u)` of `permIndicator`, over inputs
`F t`, is computed with `m (6 m + 4) + 1` gates. -/
private theorem computes_sum_mul_prod_erase_one_sub {V : Type*} {m : ℕ}
    {F : Fin m → MvPolynomial V R} (hF : ∀ t, Computes (F t) 1) :
    Computes (∑ t, F t * ∏ u ∈ univ.erase t, (1 - F u)) (m * (6 * m + 4) + 1) := by
  refine ((univ : Finset (Fin m)).computes_sum (t := fun _ ↦ 6 * m + 3) fun t _ ↦ ?_).mono
    (by simp)
  have hcard := card_le_univ (univ.erase t)
  rw [Fintype.card_fin] at hcard
  refine ((hF t).mul (((univ.erase t).computes_prod (t := fun _ ↦ 5) fun u _ ↦
    computes_one_sub (hF u)).mono (t := 6 * m + 1) ?_)).mono (by omega)
  simp only [sum_const, smul_eq_mul]
  omega

/-- A row or column factor of `permIndicator` has total degree at most `m + 1` when its inputs
have degree at most one. -/
private theorem totalDegree_sum_mul_prod_erase_one_sub_le {V : Type*} {m : ℕ}
    {F : Fin m → MvPolynomial V R} (hF : ∀ t, (F t).totalDegree ≤ 1) :
    (∑ t, F t * ∏ u ∈ univ.erase t, (1 - F u)).totalDegree ≤ m + 1 := by
  refine totalDegree_finsetSum_le fun t _ ↦ ?_
  have hprod : (∏ u ∈ univ.erase t, (1 - F u)).totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum (g := fun _ ↦ 1) fun u _ ↦ ?_).trans ?_)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (hF u))
    · simp
  have := (totalDegree_mul (F t) _).trans (add_le_add (hF t) hprod)
  omega

/-- The witness with input gates `E a t` and `x a b` is computed with `32 * (k + 3) ^ 3` gates. -/
private theorem computes_hcTerm {V : Type*} {E x : Fin (k + 2) → Fin (k + 2) → MvPolynomial V R}
    (hE : ∀ a t, Computes (E a t) 1) (hx : ∀ a b, Computes (x a b) 1) :
    Computes (hcTerm E x) (32 * (k + 3) ^ 3) := by
  -- The product of the row factors, and that of the column factors, of `permIndicator`.
  have hprod : ∀ F : Fin (k + 2) → Fin (k + 2) → MvPolynomial V R, (∀ a t, Computes (F a t) 1) →
      Computes (∏ a, ∑ t, F a t * ∏ u ∈ univ.erase t, (1 - F a u))
        ((k + 2) * ((k + 2) * (6 * (k + 2) + 4) + 2) + 1) := fun F hF ↦
    ((univ : Finset (Fin (k + 2))).computes_prod
      (t := fun _ ↦ (k + 2) * (6 * (k + 2) + 4) + 1) fun a _ ↦
        computes_sum_mul_prod_erase_one_sub (hF a)).mono (by simp)
  have hPM := (hprod E hE).mul (hprod (fun t a ↦ E a t) fun t a ↦ hE a t)
  have hcyc : Computes (E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b)
      ((k + 2) * ((k + 2) * (6 * (k + 2) + 2) + 2) + 3) := by
    refine ((hE 0 0).mul (((univ : Finset (Fin (k + 2))).computes_prod
      (t := fun _ ↦ (k + 2) * (6 * (k + 2) + 2) + 1) fun t _ ↦ ?_).mono
        (t := (k + 2) * ((k + 2) * (6 * (k + 2) + 2) + 2) + 1) (by simp))).mono (by omega)
    refine ((univ : Finset (Fin (k + 2))).computes_sum (t := fun _ ↦ 6 * (k + 2) + 1)
      fun a _ ↦ ?_).mono (by simp)
    exact ((univ : Finset (Fin (k + 2))).computes_sum (t := fun _ ↦ 5) fun b _ ↦
      (((hE a t).mul (hE b _)).mul (hx a b))).mono
        (by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)
  refine (hPM.mul hcyc).mono ?_
  nlinarith [sq_nonneg k, pow_pos (Nat.succ_pos k) 3]

/-- The witness has total degree at most `2 m (m + 1) + 3 m + 1` for `m = k + 2` vertices when its
inputs have degree at most one. -/
private theorem totalDegree_hcTerm_le {V : Type*}
    {E x : Fin (k + 2) → Fin (k + 2) → MvPolynomial V R}
    (hE : ∀ a t, (E a t).totalDegree ≤ 1) (hx : ∀ a b, (x a b).totalDegree ≤ 1) :
    (hcTerm E x).totalDegree ≤ 2 * (k + 2) * (k + 3) + 3 * (k + 2) + 1 := by
  have hprod : ∀ F : Fin (k + 2) → Fin (k + 2) → MvPolynomial V R,
      (∀ a t, (F a t).totalDegree ≤ 1) →
      (∏ a, ∑ t, F a t * ∏ u ∈ univ.erase t, (1 - F a u)).totalDegree ≤ (k + 2) * (k + 3) := by
    intro F hF
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun a _ ↦
      totalDegree_sum_mul_prod_erase_one_sub_le (hF a)).trans ?_)
    simp
  have hcyc : (E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b).totalDegree ≤
      1 + (k + 2) * 3 := by
    refine (totalDegree_mul _ _).trans (add_le_add (hE 0 0) ((totalDegree_finsetProd _ _).trans
      ((sum_le_sum (g := fun _ ↦ 3) fun t _ ↦ ?_).trans (by simp))))
    refine totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦ ?_
    exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (hE a t) (hE b _))) (hx a b))
  have hPM := (totalDegree_mul _ _).trans (add_le_add (hprod E hE) (hprod _ fun t a ↦ hE a t))
  exact (totalDegree_mul _ _).trans ((add_le_add hPM hcyc).trans (by nlinarith))

end Witness

section CommRing

variable {R : Type v} [CommRing R]

/-- The `VP` witness of the Hamiltonian cycle family: `0` for `n ≤ 1`, and `hcTerm` of the
variables `e_{a t}`, the last `n * n`, and `x_{a b}`, the first `n * n`, for `n ≥ 2`. -/
private def hcWitness : (n : ℕ) → MvPolynomial (Fin (n * n + n * n)) R
  | 0 | 1 => 0
  | k + 2 => hcTerm (fun a t ↦ X (Fin.natAdd ((k + 2) * (k + 2)) (finProdFinEquiv (a, t))))
      fun a b ↦ X (Fin.castAdd ((k + 2) * (k + 2)) (finProdFinEquiv (a, b)))

/-- The subset sum of the witness over the variables `e_{a t}` is the Hamiltonian cycle sum of
the generic matrix. -/
private theorem subsetSum_hcWitness (n : ℕ) :
    subsetSum (hcWitness (R := R) n) =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).hamCycleSum := by
  match n with
  | 0 | 1 =>
    rw [Matrix.hamCycleSum_eq_zero_of_card_le_one _ (by simp), map_zero, hcWitness, map_zero]
  | k + 2 =>
    -- Push the renaming into the entries of the generic matrix.
    have hren := (rename (R := R) (finProdFinEquiv (m := k + 2) (n := k + 2))).toRingHom
      |>.map_hamCycleSum (Matrix.mvPolynomialX (Fin (k + 2)) (Fin (k + 2)) R)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hren
    rw [hren, subsetSum_apply, hcWitness]
    simp only [map_hcTerm, aeval_X, Fin.append_left, Fin.append_right]
    rw [← (finProdFinEquiv.finsetCongr).sum_comp]
    simp only [Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_apply_apply]
    rw [sum_hcTerm]
    congr 1
    ext i j
    simp

/-- The witness has `2 n²` variables, total degree at most `32 (n + 1) ^ 3`, and a circuit with
`32 (n + 1) ^ 3` gates. -/
private theorem hcWitness_bounds (n : ℕ) :
    n * n + n * n ≤ 32 * (n + 1) ^ 3 ∧ (hcWitness (R := R) n).totalDegree ≤ 32 * (n + 1) ^ 3 ∧
      Computes (hcWitness (R := R) n) (32 * (n + 1) ^ 3) := by
  refine ⟨by nlinarith [sq_nonneg n], ?_⟩
  match n with
  | 0 | 1 =>
    refine ⟨by simp [hcWitness], ?_⟩
    simpa [hcWitness] using (computes_C (V := Fin _) (0 : R)).mono (by norm_num)
  | k + 2 =>
    refine ⟨(totalDegree_hcTerm_le (fun _ _ ↦ totalDegree_X_le _)
      fun _ _ ↦ totalDegree_X_le _).trans (by nlinarith [sq_nonneg k]), ?_⟩
    exact computes_hcTerm (fun _ _ ↦ computes_X _) fun _ _ ↦ computes_X _

/-- **The Hamiltonian cycle polynomial is in VNP**: over every commutative ring, the family of
the Hamiltonian cycle sums of the generic `n × n` matrices is in Valiant's class `VNP R`. -/
theorem hcFamily_mem_VNP : hcFamily R ∈ VNP R := by
  let w : PolyFamily R := ⟨fun n ↦ n * n + n * n, hcWitness⟩
  refine mem_VNP_iff.mpr ⟨w, mem_VP_iff.mpr ⟨32 * (Polynomial.X + 1) ^ 3, fun n ↦ ?_⟩,
    fun n ↦ ⟨n * n, rfl, ?_⟩⟩
  · simpa [w] using hcWitness_bounds n
  · -- The two variable counts agree by definition, so the transport is the identity renaming.
    have hid : rename (finCongr (rfl : n * n + n * n = n * n + n * n)) (hcWitness (R := R) n) =
        hcWitness n := by
      rw [finCongr_refl, Equiv.coe_refl, rename_id_apply]
    exact (subsetSum_hcWitness n).symm.trans (congrArg subsetSum hid.symm)

end CommRing

end TauCeti
