/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, and Claude.
module

public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic

/-!
# Finite support of the contragredient Jacobi residual

For a complex vertex operator algebra acting on a weak module, this file defines the finite
opposite-coordinate coefficient

`(-1) ^ d • ∑ j ∈ range J, (j!)⁻¹ • Y_M(L(1)^j u)_[2d-k-2-j] x`.

Pointwise lower truncation supplies a lower cutoff in `k`. Applying that cutoff to the two nested
opposite coefficients in the Jacobi residual gives an explicit finite support for its left
summand. State-field truncation gives the corresponding support for the right summand. Both sums
can therefore be transported through any linear map without constructing a restricted dual.

The formulas and proof organization are adapted from `dualAdj_clean`,
`dualAdj_eventually_zero_below`, `starLHS_Mvec_fin`, `starRHS_Mvec_fin`, and
`dualAdjResidualAt_of_mvec` in Fedor K. Popov's maintained Lean VOA source, revision
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`. We deeply thank Fedor K. Popov and Leonardo
Rastelli for the original Lean VOA work. The companion source is by Fedor Popov and Leonardo
Rastelli, with Claude.

## References

* Fedor Popov and Leonardo Rastelli, with Claude, *Lean VOA companion book*, §12.7,
  printed page 600.
* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras
  and modules*.
-/

public section

noncomputable section

open scoped VertexOperator BigOperators

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  (A : VertexOperatorAlgebraAxioms ℂ V)
  (B : A.toFormalVertexAxioms.WeakModule M)

/-- The finite opposite-coordinate coefficient with an explicit cutoff on the `L(1)` tower. -/
def oppositeModeCoeff (J : ℕ) (d : ℤ) (u : V) (k : ℤ) (x : M) : M :=
  (d.negOnePow : ℂ) • ∑ j ∈ Finset.range J, ((j.factorial : ℂ)⁻¹) •
    ((B.field (((A.L 1) ^ j) u))[[2 * d - k - 2 - (j : ℤ)]]) x

/-- The opposite coefficient vanishes on the zero state. -/
@[simp]
theorem oppositeModeCoeff_zero_state (J : ℕ) (d k : ℤ) (x : M) :
    A.oppositeModeCoeff B J d 0 k x = 0 := by
  simp [oppositeModeCoeff]

/-- The opposite coefficient vanishes on the zero module vector. -/
@[simp]
theorem oppositeModeCoeff_zero_vector (J : ℕ) (d k : ℤ) (u : V) :
    A.oppositeModeCoeff B J d u k 0 = 0 := by
  simp [oppositeModeCoeff]

/-- A finite opposite coefficient vanishes below an explicit pointwise mode cutoff. -/
theorem exists_forall_oppositeModeCoeff_eq_zero (J : ℕ) (d : ℤ) (u : V) (x : M) :
    ∃ H : ℤ, ∀ k : ℤ, k ≤ 2 * d - 2 - H → A.oppositeModeCoeff B J d u k x = 0 := by
  classical
  have hcut : ∀ j : ℕ, ∃ N : ℕ, ∀ s : ℤ, (N : ℤ) ≤ s →
      ((B.field (((A.L 1) ^ j) u))[[s]]) x = 0 :=
    fun j ↦ (B.field (((A.L 1) ^ j) u)).exists_forall_ncoeff_apply_eq_zero x
  choose N hN using hcut
  by_cases hJ : J = 0
  · exact ⟨0, fun k _ ↦ by simp [oppositeModeCoeff, hJ]⟩
  · let H : ℤ := (Finset.range J).sup'
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hJ)⟩
      (fun j ↦ (N j : ℤ) + j)
    refine ⟨H, fun k hk ↦ ?_⟩
    rw [oppositeModeCoeff, Finset.sum_eq_zero (fun j hj ↦ ?_), smul_zero]
    rw [hN j (2 * d - k - 2 - (j : ℤ)) (by
      have := Finset.le_sup' (fun j ↦ (N j : ℤ) + j) hj
      dsimp only [H] at hk ⊢
      omega), smul_zero]

/-- The source cutoff for a state of nonnegative degree `d` is `d.toNat + 1`. -/
abbrev gradedOppositeModeCoeff (d : ℤ) (u : V) (k : ℤ) (x : M) : M :=
  A.oppositeModeCoeff B (d.toNat + 1) d u k x

/-- The native graded specialization has the maintained source's finite opposite-coordinate
formula, including the mode/exponent convention `mode k = coefficient (-k-1)`. -/
theorem gradedOppositeModeCoeff_eq (d : ℤ) (u : V) (k : ℤ) (x : M) :
    A.gradedOppositeModeCoeff B d u k x =
      (d.negOnePow : ℂ) • ∑ j ∈ Finset.range (d.toNat + 1), ((j.factorial : ℂ)⁻¹) •
        ((B.field (((A.L 1) ^ j) u))[[2 * d - k - 2 - (j : ℤ)]]) x := by
  rw [gradedOppositeModeCoeff, oppositeModeCoeff]

/-- Every graded opposite coefficient is pointwise lower truncated in its mode index. -/
theorem exists_forall_gradedOppositeModeCoeff_eq_zero (d : ℤ) (u : V) (x : M) :
    ∃ K : ℤ, ∀ k : ℤ, k ≤ K → A.gradedOppositeModeCoeff B d u k x = 0 := by
  obtain ⟨H, hH⟩ := A.exists_forall_oppositeModeCoeff_eq_zero B (d.toNat + 1) d u x
  exact ⟨2 * d - 2 - H, hH⟩

/-- The concrete left Jacobi summand for the two nested opposite coefficients. The entire summand
is zero-extended to negative indices before evaluating the integer binomial coefficient. -/
def contragredientLHS (p q ℓ m n i : ℤ) (u v : V) (x : M) : M :=
  if 0 ≤ i then
    ((i.negOnePow : ℂ) * ((Ring.choose ℓ i.toNat : ℤ) : ℂ)) •
      (A.gradedOppositeModeCoeff B q v (n + i)
          (A.gradedOppositeModeCoeff B p u (ℓ + m - i) x) -
        (ℓ.negOnePow : ℂ) • A.gradedOppositeModeCoeff B p u (m + i)
          (A.gradedOppositeModeCoeff B q v (ℓ + n - i) x))
  else 0

/-- Inclusive lower cutoffs for the two inner opposite modes give the exact half-open support
bound for the left Jacobi summand. -/
theorem support_contragredientLHS_subset_Ico (p q ℓ m n Ku Kv : ℤ) (u v : V) (x : M)
    (hKu : ∀ k : ℤ, k ≤ Ku → A.gradedOppositeModeCoeff B p u k x = 0)
    (hKv : ∀ k : ℤ, k ≤ Kv → A.gradedOppositeModeCoeff B q v k x = 0) :
    Function.support (A.contragredientLHS B p q ℓ m n · u v x) ⊆
      Set.Ico 0 (max (ℓ + m - Ku) (ℓ + n - Kv)) := by
  intro i hi
  rw [Function.mem_support] at hi
  rw [Set.mem_Ico]
  constructor
  · by_contra h
    exact hi (by simp [contragredientLHS, h])
  · by_contra h
    have hAu : A.gradedOppositeModeCoeff B p u (ℓ + m - i) x = 0 := hKu _ (by omega)
    have hBv : A.gradedOppositeModeCoeff B q v (ℓ + n - i) x = 0 := hKv _ (by omega)
    exact hi (by simp [contragredientLHS, hAu, hBv])

/-- If the left support bound is nonpositive, the half-open interval is empty and every summand
vanishes. -/
theorem contragredientLHS_eq_zero_of_bound_nonpos (p q ℓ m n Ku Kv : ℤ) (u v : V) (x : M)
    (hKu : ∀ k : ℤ, k ≤ Ku → A.gradedOppositeModeCoeff B p u k x = 0)
    (hKv : ∀ k : ℤ, k ≤ Kv → A.gradedOppositeModeCoeff B q v k x = 0)
    (hbound : max (ℓ + m - Ku) (ℓ + n - Kv) ≤ 0) (i : ℤ) :
    A.contragredientLHS B p q ℓ m n i u v x = 0 := by
  by_contra hi
  have hs := A.support_contragredientLHS_subset_Ico B p q ℓ m n Ku Kv u v x hKu hKv
    (Function.mem_support.mpr hi)
  rw [Set.mem_Ico] at hs
  omega

/-- The concrete left Jacobi summand has finite support, using pointwise module truncation only. -/
theorem contragredientLHS_hasFiniteSupport (p q ℓ m n : ℤ) (u v : V) (x : M) :
    Function.HasFiniteSupport (A.contragredientLHS B p q ℓ m n · u v x) := by
  obtain ⟨Ku, hKu⟩ := A.exists_forall_gradedOppositeModeCoeff_eq_zero B p u x
  obtain ⟨Kv, hKv⟩ := A.exists_forall_gradedOppositeModeCoeff_eq_zero B q v x
  exact (Set.finite_Ico 0 (max (ℓ + m - Ku) (ℓ + n - Kv))).subset
    (A.support_contragredientLHS_subset_Ico B p q ℓ m n Ku Kv u v x hKu hKv)

/-- The concrete right Jacobi summand. Its state has the actual degree
`p + q - ℓ - i - 1`, whose source cutoff is that integer's `toNat + 1`. -/
def contragredientRHS (p q ℓ m n i : ℤ) (u v : V) (x : M) : M :=
  if 0 ≤ i then
    ((Ring.choose m i.toNat : ℤ) : ℂ) •
      A.gradedOppositeModeCoeff B (p + q - ℓ - i - 1) (((A.field u)[[ℓ + i]]) v)
        (m + n - i) x
  else 0

/-- An inclusive upper cutoff for the state product gives the exact half-open support bound for
the right Jacobi summand. This includes the empty interval case `Ns - ℓ ≤ 0`. -/
theorem support_contragredientRHS_subset_Ico (p q ℓ m n Ns : ℤ) (u v : V) (x : M)
    (hNs : ∀ s : ℤ, Ns ≤ s → ((A.field u)[[s]]) v = 0) :
    Function.support (A.contragredientRHS B p q ℓ m n · u v x) ⊆ Set.Ico 0 (Ns - ℓ) := by
  intro i hi
  rw [Function.mem_support] at hi
  rw [Set.mem_Ico]
  constructor
  · by_contra h
    exact hi (by simp [contragredientRHS, h])
  · by_contra h
    have hs : ((A.field u)[[ℓ + i]]) v = 0 := hNs _ (by omega)
    exact hi (by simp [contragredientRHS, hs])

/-- If the right support bound is nonpositive, the half-open interval is empty and every summand
vanishes. -/
theorem contragredientRHS_eq_zero_of_bound_nonpos (p q ℓ m n Ns : ℤ) (u v : V) (x : M)
    (hNs : ∀ s : ℤ, Ns ≤ s → ((A.field u)[[s]]) v = 0) (hbound : Ns - ℓ ≤ 0) (i : ℤ) :
    A.contragredientRHS B p q ℓ m n i u v x = 0 := by
  by_contra hi
  have hs := A.support_contragredientRHS_subset_Ico B p q ℓ m n Ns u v x hNs
    (Function.mem_support.mpr hi)
  rw [Set.mem_Ico] at hs
  omega

/-- The concrete right Jacobi summand has finite support, using state-field truncation only. -/
theorem contragredientRHS_hasFiniteSupport (p q ℓ m n : ℤ) (u v : V) (x : M) :
    Function.HasFiniteSupport (A.contragredientRHS B p q ℓ m n · u v x) := by
  obtain ⟨Ns, hNs⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  exact (Set.finite_Ico 0 ((Ns : ℤ) - ℓ)).subset
    (A.support_contragredientRHS_subset_Ico B p q ℓ m n Ns u v x hNs)

section Map

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- Any complex-linear map commutes with the concrete finite left residual sum. -/
theorem map_finsum_contragredientLHS (f : M →ₗ[ℂ] N) (p q ℓ m n : ℤ) (u v : V) (x : M) :
    f (∑ᶠ i : ℤ, A.contragredientLHS B p q ℓ m n i u v x) =
      ∑ᶠ i : ℤ, f (A.contragredientLHS B p q ℓ m n i u v x) :=
  f.toAddMonoidHom.map_finsum (A.contragredientLHS_hasFiniteSupport B p q ℓ m n u v x)

/-- Any complex-linear map commutes with the concrete finite right residual sum. -/
theorem map_finsum_contragredientRHS (f : M →ₗ[ℂ] N) (p q ℓ m n : ℤ) (u v : V) (x : M) :
    f (∑ᶠ i : ℤ, A.contragredientRHS B p q ℓ m n i u v x) =
      ∑ᶠ i : ℤ, f (A.contragredientRHS B p q ℓ m n i u v x) :=
  f.toAddMonoidHom.map_finsum (A.contragredientRHS_hasFiniteSupport B p q ℓ m n u v x)

end Map

end TauCeti.VertexOperatorAlgebraAxioms
