/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Combinatorics.Matroid.Graphic
public import TauCeti.Combinatorics.Matroid.TuttePolynomial
public import TauCeti.Combinatorics.SimpleGraph.Flow.NowhereZero
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The flow polynomial as a Tutte evaluation

For a finite simple graph `G` with `n` vertices, `m` edges, `c` connected components and cycle
matroid `M`, the flow polynomial of `G` is `(-1) ^ (m + c - n) * T_M(0, 1 - X)`. As the flow
polynomial counts nowhere-zero flows, the number of nowhere-zero flows with values in an abelian
group of finite order `k`, for instance in `ℤ/k`, is `(-1) ^ (m + c - n) * T_M(0, 1 - k)`.

This is dual to the formula for the chromatic polynomial,
`Matroid.IsGraphicMatroid.chromaticPolynomial_eq_tuttePolynomial`, which evaluates the Tutte
polynomial on the line `y = 0` in place of `x = 0`.

## References

* W. T. Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6
  (1954), 80–91.
* J. A. Ellis-Monaghan and C. Merino, *Graph polynomials and their applications I: the Tutte
  polynomial*, arXiv:0803.3079v2, Theorem 14.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562v2,
  §7.7.2.
-/

public section

open Finset Polynomial SimpleGraph

namespace Matroid.IsGraphicMatroid

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {M : Matroid (Sym2 V)}

/-- If `M` is the cycle matroid of a finite simple graph `G` with `n` vertices, `m` edges and `c`
connected components, then the flow polynomial of `G` is `(-1) ^ (m + c - n) * T_M(0, 1 - X)`. -/
theorem flowPolynomial_eq_tuttePolynomial [Finite V] (hM : M.IsGraphicMatroid G) :
    G.flowPolynomial = (-1) ^ (#G.edgeFinset + numComponents G.edgeSet - Nat.card V) *
      MvPolynomial.aeval ![0, 1 - X] M.tuttePolynomial := by
  have := hM.finite
  have hE := hM.toNat_eRk_add_numComponents hM.ground_eq.subset
  rw [M.eRk_ground, hM.ground_eq] at hE
  -- Identify the integer algebra in the generic evaluation formula with the one on `ℤ[X]`.
  have heval := M.aeval_tuttePolynomial ![0, 1 - (X : ℤ[X])]
  rw [Subsingleton.elim (Ring.toIntAlgebra ℤ[X]) inferInstance] at heval
  rw [flowPolynomial_def, heval, mul_sum]
  -- Compare the two expansions on the same edge set.
  symm
  have hground : M.ground_finite.toFinset = G.edgeFinset :=
    coe_injective (by rw [coe_edgeFinset, Set.Finite.coe_toFinset, hM.ground_eq])
  refine sum_congr (congrArg powerset hground) fun A hA ↦ ?_
  have hcard := card_le_card (mem_powerset.1 hA)
  simp only [mem_powerset, ← coe_subset, coe_edgeFinset] at hA
  have hr := hM.toNat_eRk_add_numComponents hA
  have hrank := M.toNat_eRk_le_toNat_eRank A
  have hrA := M.toNat_eRk_le_card A
  have hrE := M.toNat_eRk_le_card G.edgeFinset
  rw [coe_edgeFinset, ← hM.ground_eq, M.eRk_ground] at hrE
  have h₁ : #A + numComponents (A : Set (Sym2 V)) - Nat.card V = #A - (M.eRk A).toNat := by omega
  have h₂ : #G.edgeFinset + numComponents G.edgeSet - Nat.card V =
      #G.edgeFinset - M.eRank.toNat := by omega
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, sub_sub_cancel_left]
  rw [h₁, h₂, neg_pow (X : ℤ[X]), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg (· * X ^ _) (neg_one_pow_congr ?_)
  simp only [Nat.even_iff]
  omega

/-- **Nowhere-zero flows and the Tutte polynomial**: if `M` is the cycle matroid of a finite
simple graph `G` with `n` vertices, `m` edges and `c` connected components, and `Γ` is a finite
abelian group, then `G` has `(-1) ^ (m + c - n) * T_M(0, 1 - |Γ|)` nowhere-zero flows with values
in `Γ`. -/
theorem natCard_isNowhereZeroFlow [Fintype V] (hM : M.IsGraphicMatroid G) (Γ : Type*)
    [AddCommGroup Γ] [Finite Γ] :
    (Nat.card {f : V → V → Γ // G.IsNowhereZeroFlow f} : ℤ) =
      (-1) ^ (#G.edgeFinset + numComponents G.edgeSet - Nat.card V) *
        MvPolynomial.eval ![0, 1 - (Nat.card Γ : ℤ)] M.tuttePolynomial := by
  rw [← eval_flowPolynomial, hM.flowPolynomial_eq_tuttePolynomial, eval_mul, eval_pow,
    eval_neg, eval_one, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
    ← MvPolynomial.aeval_eq_eval]
  refine congrArg (fun v ↦ _ * MvPolynomial.aeval v M.tuttePolynomial) (_root_.funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- For `k ≥ 1`, a finite simple graph with `n` vertices, `m` edges, `c` connected components and
cycle matroid `M` has `(-1) ^ (m + c - n) * T_M(0, 1 - k)` nowhere-zero `ℤ/k`-flows. For `k = 0`
this fails: the triangle has infinitely many nowhere-zero integer flows. -/
theorem natCard_isNowhereZeroFlow_zmod [Fintype V] (hM : M.IsGraphicMatroid G) (k : ℕ)
    [NeZero k] :
    (Nat.card {f : V → V → ZMod k // G.IsNowhereZeroFlow f} : ℤ) =
      (-1) ^ (#G.edgeFinset + numComponents G.edgeSet - Nat.card V) *
        MvPolynomial.eval ![0, 1 - (k : ℤ)] M.tuttePolynomial := by
  simpa only [Nat.card_zmod] using hM.natCard_isNowhereZeroFlow (ZMod k)

end Matroid.IsGraphicMatroid
