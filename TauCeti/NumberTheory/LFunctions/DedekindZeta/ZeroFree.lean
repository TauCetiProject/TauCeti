/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Cyclotomic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive

/-!
# Zero-free half-planes for cyclotomic Dedekind zeta functions

The order of the zeta function of an `n`-th cyclotomic field is the sum of the orders of the
primitive Dirichlet L-functions indexed by the characters modulo `n`. Only the principal
factor has a pole, at `1`, where none of the other factors vanishes. Thus the zeros are the
union of those of the factors. In the open right half-plane one can test the ambient level-`n`
characters instead: the deleted Euler factors are nonvanishing there. At threshold `1 / 2`,
this gives the zero-free half-plane equivalence between cyclotomic zeta and Dirichlet L-functions.

For levels eventually nonzero and eventually divisible by each fixed positive integer,
eventual vanishing at a point detects a zero of a primitive Dirichlet L-function there.

The factorization used here is Washington, *Introduction to Cyclotomic Fields*, Theorem 4.3,
in the punctured-germ form `dedekindZetaC_eventuallyEq_prod_LFunction_primitiveCharacter`.
-/

public section

namespace TauCeti.LFunctions

open DirichletCharacter

variable {K : Type*} [Field K] [NumberField K]
variable (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- The meromorphic order of cyclotomic Dedekind zeta is the sum of the orders of the
primitive Dirichlet L-factors, including at the pole `s = 1`. -/
theorem meromorphicOrderAt_dedekindZetaC_eq_sum_primitiveCharacter (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC K) s =
      ∑ χ : DirichletCharacter ℂ n, meromorphicOrderAt χ.primitiveCharacter.LFunction s := by
  rw [meromorphicOrderAt_congr
    (dedekindZetaC_eventuallyEq_prod_LFunction_primitiveCharacter (K := K) (n := n) s)]
  exact meromorphicOrderAt_fun_prod fun χ _ ↦ χ.primitiveCharacter.meromorphic_LFunction s

/-- A point is a zero of cyclotomic Dedekind zeta exactly when it is a zero of one of
its primitive Dirichlet L-factors. The only pole does not cancel a zero. -/
theorem meromorphicOrderAt_dedekindZetaC_pos_iff_exists_primitiveCharacter (s : ℂ) :
    0 < meromorphicOrderAt (dedekindZetaC K) s ↔
      ∃ χ : DirichletCharacter ℂ n, 0 < meromorphicOrderAt χ.primitiveCharacter.LFunction s := by
  rw [meromorphicOrderAt_dedekindZetaC_eq_sum_primitiveCharacter n]
  constructor
  · intro h
    by_contra! hnone
    exact h.not_ge (Finset.sum_nonpos fun χ _ ↦ hnone χ)
  · rintro ⟨χ, hχ⟩
    have hs : s ≠ 1 := by
      rintro rfl
      obtain ⟨hz, hguard⟩ := χ.primitiveCharacter.meromorphicOrderAt_LFunction_pos_iff.mp hχ
      exact LFunction_ne_zero_of_one_le_re χ.primitiveCharacter hguard.symm (by simp) hz
    exact hχ.trans_le (Finset.single_le_sum
      (fun ψ _ ↦ (ψ.primitiveCharacter.analyticAt_LFunction (.inl hs)).meromorphicOrderAt_nonneg)
      (Finset.mem_univ χ))

/-- Cyclotomic Dedekind zeta is zero-free right of any threshold if and only if all of its
primitive Dirichlet L-factors are zero-free there. -/
theorem zeroFreeRightOf_dedekindZetaC_iff_forall_primitiveCharacter {σ : ℝ} :
    ZeroFreeRightOf σ (dedekindZetaC K) ↔
      ∀ χ : DirichletCharacter ℂ n, ZeroFreeRightOf σ χ.primitiveCharacter.LFunction := by
  simp only [zeroFreeRightOf_iff, ← not_lt,
    meromorphicOrderAt_dedekindZetaC_pos_iff_exists_primitiveCharacter n, not_exists]
  exact ⟨fun h χ s hs ↦ h s hs χ, fun h s hs χ ↦ h χ s hs⟩

/-- For a nonnegative threshold, cyclotomic Dedekind zeta is zero-free to its right if and
only if the L-functions of all Dirichlet characters at the cyclotomic level are. The latter
need not be primitive.

The restriction on the threshold enters only when changing level. A deleted Euler factor
`1 - χ(p) p^(-s)` can vanish only on `Re s = 0`, which the strict inequality `σ < Re s`
excludes even when `σ = 0`. For instance, raising the trivial character from level one to
prime level `p` introduces the factor `1 - p^(-s)`, which vanishes at zero while
`ζ(0) = -1/2`. For thresholds below zero, use the primitive-factor criterion above. -/
theorem zeroFreeRightOf_dedekindZetaC_iff_forall_LFunction {σ : ℝ} (hσ : 0 ≤ σ) :
    ZeroFreeRightOf σ (dedekindZetaC K) ↔
      ∀ χ : DirichletCharacter ℂ n, ZeroFreeRightOf σ χ.LFunction := by
  rw [zeroFreeRightOf_dedekindZetaC_iff_forall_primitiveCharacter n]
  simp only [zeroFreeRightOf_iff]
  refine forall_congr' fun χ ↦ forall₂_congr fun s hs ↦ ?_
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter,
    meromorphicOrderAt_LFunction_changeLevel _ _ (hσ.trans_lt hs).ne']

open Filter

/-- The Dedekind zeta functions of the `u i`-th cyclotomic fields eventually vanish at `s`
if and only if some primitive Dirichlet L-function vanishes at `s`. The levels are eventually
nonzero and eventually divisible by each fixed positive integer. Signed orders distinguish
zeros from the pole at one. -/
theorem eventually_meromorphicOrderAt_dedekindZetaC_pos_iff
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℕ} (hne : ∀ᶠ i in l, u i ≠ 0)
    (hu : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, m ∣ u i) (s : ℂ) :
    (∀ᶠ i in l, 0 < meromorphicOrderAt (dedekindZetaC (CyclotomicField (u i) ℚ)) s) ↔
      ∃ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m),
        χ.IsPrimitive ∧ 0 < meromorphicOrderAt χ.LFunction s := by
  have hz (i : ι) [NeZero (u i)] :
      0 < meromorphicOrderAt (dedekindZetaC (CyclotomicField (u i) ℚ)) s ↔
        ∃ χ : DirichletCharacter ℂ (u i),
          0 < meromorphicOrderAt χ.primitiveCharacter.LFunction s := by
    have : IsCyclotomicExtension {u i} ℚ (CyclotomicField (u i) ℚ) :=
      CyclotomicField.isCyclotomicExtension (u i) ℚ
    exact meromorphicOrderAt_dedekindZetaC_pos_iff_exists_primitiveCharacter (u i) s
  constructor
  · intro h
    obtain ⟨i, hi, hn⟩ := (h.and hne).exists
    have : NeZero (u i) := ⟨hn⟩
    obtain ⟨χ, hχ⟩ := (hz i).mp hi
    exact ⟨_, inferInstance, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, hχ⟩
  · rintro ⟨m, hm, χ, hp, hχ⟩
    filter_upwards [hu m (NeZero.pos m), hne] with i hd hn
    have : NeZero (u i) := ⟨hn⟩
    refine (hz i).mpr ⟨changeLevel hd χ, ?_⟩
    rwa [LFunction_primitiveCharacter_changeLevel, hp.LFunction_primitiveCharacter]

end TauCeti.LFunctions
