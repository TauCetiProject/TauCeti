/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-- Based on Popov and Rastelli's Lean companion book, with Claude.
module

public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Vertex.Module.Basic
import Mathlib.Tactic

/-!
# Finite support of the opposite-coordinate Jacobi vector sums

The finite opposite-coordinate coefficient uses the native weak-module field and the
native Virasoro operator `L(1)`. Its descendant cutoff is explicit: a general bounded-below
VOA does not justify the nonnegative-grading cutoff for every integer weight.

Pointwise positive-mode truncation of each descendant gives an inclusive lower cutoff for
the opposite coefficient. The two transposed Jacobi vector sums then have distinct finite
support bounds: the composition side uses the inner opposite coefficients, whereas the
state-product side uses truncation of the original state product. Neither support proof
assumes a Jacobi residual equality or an ordinary decomposition of the module.

The formulas follow `ContragredientTransport.dualAdj_clean`, `starLHS_Mvec_fin`,
`starRHS_Mvec_fin` and the pairing step of `dualAdjResidualAt_of_mvec` in
`jcguu95/Lean_VOA`, revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
Fedor Popov and Leonardo Rastelli's companion book, with Claude, version 1.1,
§12.7, printed page 601 (PDF page 647), describes the FHL residual reduction.
Ordinary homogeneity is used by the source to eliminate projections; it is not needed
for these native finite-support and linear-map statements.
-/

public section

open scoped VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]
  (A : VertexOperatorAlgebraAxioms K V) (B : A.toFormalVertexAxioms.WeakModule M)

/-- A finite opposite-coordinate mode, with an explicit descendant cutoff. -/
noncomputable def finiteOppositeMode (J : ℕ) (d : ℤ) (u : V) (k : ℤ) : Module.End K M :=
  (-1 : K) ^ d • ∑ j ∈ Finset.range J,
    ((j.factorial : K)⁻¹) • (B.field ((A.L 1 ^ j) u))[[2 * d - k - 2 - j]]

/-- The finite opposite mode acts by the source's finite descendant formula. -/
theorem finiteOppositeMode_apply (J : ℕ) (d : ℤ) (u : V) (k : ℤ) (x : M) :
    A.finiteOppositeMode B J d u k x = (-1 : K) ^ d • ∑ j ∈ Finset.range J,
      ((j.factorial : K)⁻¹) • ((B.field ((A.L 1 ^ j) u))[[2 * d - k - 2 - j]]) x := by
  simp only [finiteOppositeMode, LinearMap.smul_apply, LinearMap.sum_apply]

/-- Every supplied bound on the descendant cutoffs gives the inclusive opposite-mode cutoff.
This also covers the empty descendant range. -/
theorem finiteOppositeMode_apply_eq_zero_of_le (J : ℕ) (d : ℤ) (u : V) (x : M)
    (N : ℕ → ℤ) (H : ℤ)
    (hN : ∀ j ∈ Finset.range J, ∀ s : ℤ, N j ≤ s →
      ((B.field ((A.L 1 ^ j) u))[[s]]) x = 0)
    (hH : ∀ j ∈ Finset.range J, N j + j ≤ H) {k : ℤ}
    (hk : k ≤ 2 * d - 2 - H) : A.finiteOppositeMode B J d u k x = 0 := by
  rw [finiteOppositeMode_apply]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j hj
  rw [hN j hj _ (by have := hH j hj; omega), smul_zero]

/-- Each vector has an inclusive lower cutoff for the finite opposite modes. -/
theorem finiteOppositeMode_eventually_zero_below (J : ℕ) (d : ℤ) (u : V) (x : M) :
    ∃ K : ℤ, ∀ k : ℤ, k ≤ K → A.finiteOppositeMode B J d u k x = 0 := by
  classical
  choose N hN using fun j : ℕ ↦
    (B.field ((A.L 1 ^ j) u)).exists_forall_ncoeff_apply_eq_zero x
  let H := (Finset.range J).sup fun j ↦ N j + j
  refine ⟨2 * d - 2 - H, fun k hk ↦
    A.finiteOppositeMode_apply_eq_zero_of_le B J d u x (fun j ↦ N j) H
      (fun j _ s hs ↦ hN j s hs) ?_ hk⟩
  intro j hj
  exact_mod_cast (Finset.le_sup (f := fun j ↦ N j + j) hj)

/-- The actual composition-side transposed Jacobi summand, zero-extended to negative indices. -/
noncomputable def oppositeJacobiLHS (J : ℤ → ℕ) (p q : ℤ) (u v : V)
    (ℓ m n : ℤ) (x : M) (i : ℤ) : M :=
  if 0 ≤ i then
    ((i.negOnePow : ℤ) * Ring.choose ℓ i.toNat) •
      (A.finiteOppositeMode B (J q) q v (n + i)
          (A.finiteOppositeMode B (J p) p u (ℓ + m - i) x) -
        (ℓ.negOnePow : ℤ) • A.finiteOppositeMode B (J p) p u (m + i)
          (A.finiteOppositeMode B (J q) q v (ℓ + n - i) x))
  else 0

/-- The actual state-product-side summand, retaining its index-dependent state degree. -/
noncomputable def oppositeJacobiRHS (J : ℤ → ℕ) (p q : ℤ) (u v : V)
    (ℓ m n : ℤ) (x : M) (i : ℤ) : M :=
  if 0 ≤ i then
    Ring.choose m i.toNat •
      A.finiteOppositeMode B (J (p + q - ℓ - i - 1)) (p + q - ℓ - i - 1)
        (((A.field u)[[ℓ + i]]) v) (m + n - i) x
  else 0

/-- Inclusive inner cutoffs give a half-open support bound, including the upper endpoint. -/
theorem support_oppositeJacobiLHS_subset (J : ℤ → ℕ) (p q : ℤ) (u v : V)
    (ℓ m n : ℤ) (x : M) (Ku Kv : ℤ)
    (hu : ∀ k : ℤ, k ≤ Ku → A.finiteOppositeMode B (J p) p u k x = 0)
    (hv : ∀ k : ℤ, k ≤ Kv → A.finiteOppositeMode B (J q) q v k x = 0) :
    Function.support (A.oppositeJacobiLHS B J p q u v ℓ m n x) ⊆
      Set.Ico 0 (max (ℓ + m - Ku) (ℓ + n - Kv)) := by
  intro i hi
  simp only [Function.mem_support, Set.mem_Ico] at *
  refine ⟨?_, ?_⟩
  · by_contra h
    simp [oppositeJacobiLHS, h] at hi
  · by_contra h
    have hku : ℓ + m - i ≤ Ku := by omega
    have hkv : ℓ + n - i ≤ Kv := by omega
    simp [oppositeJacobiLHS, hu _ hku, hv _ hkv] at hi

/-- The state-product upper cutoff gives a half-open support bound for the actual RHS. -/
theorem support_oppositeJacobiRHS_subset (J : ℤ → ℕ) (p q : ℤ) (u v : V)
    (ℓ m n : ℤ) (x : M) (Ns : ℤ)
    (hs : ∀ k : ℤ, Ns ≤ k → ((A.field u)[[k]]) v = 0) :
    Function.support (A.oppositeJacobiRHS B J p q u v ℓ m n x) ⊆ Set.Ico 0 (Ns - ℓ) := by
  intro i hi
  simp only [Function.mem_support, Set.mem_Ico] at *
  refine ⟨?_, ?_⟩
  · by_contra h
    simp [oppositeJacobiRHS, h] at hi
  · by_contra h
    have hsi : Ns ≤ ℓ + i := by omega
    simp [oppositeJacobiRHS, hs _ hsi, finiteOppositeMode] at hi

/-- The concrete composition-side summand has finite support for every weak module. -/
theorem hasFiniteSupport_oppositeJacobiLHS (J : ℤ → ℕ) (p q : ℤ) (u v : V)
    (ℓ m n : ℤ) (x : M) :
    Function.HasFiniteSupport (A.oppositeJacobiLHS B J p q u v ℓ m n x) := by
  obtain ⟨Ku, hu⟩ := A.finiteOppositeMode_eventually_zero_below B (J p) p u x
  obtain ⟨Kv, hv⟩ := A.finiteOppositeMode_eventually_zero_below B (J q) q v x
  exact (Set.finite_Ico 0 (max (ℓ + m - Ku) (ℓ + n - Kv))).subset
    (A.support_oppositeJacobiLHS_subset B J p q u v ℓ m n x Ku Kv hu hv)

/-- The concrete state-product-side summand has finite support by native state truncation. -/
theorem hasFiniteSupport_oppositeJacobiRHS (J : ℤ → ℕ) (p q : ℤ) (u v : V)
    (ℓ m n : ℤ) (x : M) :
    Function.HasFiniteSupport (A.oppositeJacobiRHS B J p q u v ℓ m n x) := by
  obtain ⟨Ns, hs⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  exact (Set.finite_Ico 0 ((Ns : ℤ) - ℓ)).subset
    (A.support_oppositeJacobiRHS_subset B J p q u v ℓ m n x Ns hs)

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Transport the actual LHS vector sum through a linear map, preserving signs and order. -/
theorem map_finsum_oppositeJacobiLHS (F : M →ₗ[K] W) (J : ℤ → ℕ) (p q : ℤ)
    (u v : V) (ℓ m n : ℤ) (x : M) :
    F (∑ᶠ i : ℤ, A.oppositeJacobiLHS B J p q u v ℓ m n x i) =
      ∑ᶠ i : ℤ, if 0 ≤ i then
        ((i.negOnePow : ℤ) * Ring.choose ℓ i.toNat) •
          (F (A.finiteOppositeMode B (J q) q v (n + i)
              (A.finiteOppositeMode B (J p) p u (ℓ + m - i) x)) -
            (ℓ.negOnePow : ℤ) • F (A.finiteOppositeMode B (J p) p u (m + i)
              (A.finiteOppositeMode B (J q) q v (ℓ + n - i) x)))
      else 0 := by
  rw [map_finsum F (A.hasFiniteSupport_oppositeJacobiLHS B J p q u v ℓ m n x)]
  apply finsum_congr
  intro i
  by_cases hi : 0 ≤ i <;> simp [oppositeJacobiLHS, hi]

/-- Transport the actual RHS vector sum, with its varying state degree, through a linear map. -/
theorem map_finsum_oppositeJacobiRHS (F : M →ₗ[K] W) (J : ℤ → ℕ) (p q : ℤ)
    (u v : V) (ℓ m n : ℤ) (x : M) :
    F (∑ᶠ i : ℤ, A.oppositeJacobiRHS B J p q u v ℓ m n x i) =
      ∑ᶠ i : ℤ, if 0 ≤ i then
        Ring.choose m i.toNat • F
          (A.finiteOppositeMode B (J (p + q - ℓ - i - 1)) (p + q - ℓ - i - 1)
            (((A.field u)[[ℓ + i]]) v) (m + n - i) x)
      else 0 := by
  rw [map_finsum F (A.hasFiniteSupport_oppositeJacobiRHS B J p q u v ℓ m n x)]
  apply finsum_congr
  intro i
  by_cases hi : 0 ≤ i <;> simp [oppositeJacobiRHS, hi]

end TauCeti.VertexOperatorAlgebraAxioms

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]

/-- On a homogeneous nonnegatively graded state, the maintained descendant range is stable
under enlargement: all additional native state modes vanish before acting on the module. -/
theorem finiteOppositeMode_range_stable (C : VertexOperatorAlgebraAxioms K V)
    (B : C.toFormalVertexAxioms.WeakModule M)
    (hneg : ∀ t : ℤ, t < 0 → C.grading t = ⊥) {d : ℤ} {u : V} (hu : u ∈ C.grading d)
    (k : ℤ) {J : ℕ} (hJ : d.toNat + 1 ≤ J) :
    C.finiteOppositeMode B J d u k =
      C.finiteOppositeMode B (d.toNat + 1) d u k := by
  classical
  unfold VertexOperatorAlgebraAxioms.finiteOppositeMode
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hJ)
  intro j _ hj
  have hdj : d < j := by simp only [Finset.mem_range] at hj; omega
  rw [C.L_one_pow_apply_eq_zero_of_grading_eq_bot hu (hneg _ (by omega))]
  simp

end TauCeti.VertexOperatorAlgebraAxioms
