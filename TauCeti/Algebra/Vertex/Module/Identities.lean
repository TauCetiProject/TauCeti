/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.RingTheory.Binomial
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Mode identities of weak modules

The full module Jacobi identity gives the commutator and iterate formulas. The iterate
formula identifies the action of a state product with the corresponding field product;
its vacuum specialization proves translation covariance without an extra module axiom.

The proofs adapt `VOA/Modules/Translation.lean`,
`VOA/Modules/ZhuRecursionProof.lean` (the commutator formula), and
`VOA/Modules/ZeroModeMult.lean` in Fedor K. Popov and Leonardo Rastelli's Lean_VOA project,
revision faedf8eb9e3fe275d3ac09e645aac694e496e965. The coefficient convention is
`a[[n]] = a₍ₙ₎`, the coefficient of `z^(-n-1)`.
-/

public section
noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

open scoped VertexOperator

-- The two Jacobi boundary specializations have the same binomial support reduction.
private theorem finsum_choose_zero_mul_smul {X : Type*} [AddCommGroup X]
    (c : ℕ → ℤ) (f : ℕ → X) :
    (∑ᶠ i : ℕ, (c i * Ring.choose (0 : ℤ) i) • f i) = c 0 • f 0 := by
  rw [finsum_eq_single _ 0 (fun i hi ↦ by
    simp [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)])]
  simp

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] {A : TauCeti.FormalVertexAxioms R V}

/-- The difference of two mode compositions is the binomial sum of state-product modes. -/
theorem ncoeff_field_comp_apply_sub_eq_finsum (B : A.WeakModule M)
    (a b : V) (x : M) (m n : ℤ) :
    ((B.field a)[[m]]) (((B.field b)[[n]]) x) -
      ((B.field b)[[n]]) (((B.field a)[[m]]) x) =
      ∑ᶠ i : ℕ, Ring.choose m i •
        ((B.field (((A.field a)[[(i : ℤ)]]) b))[[m + n - i]]) x := by
  have h := B.jacobi a b x m 0 n
  conv_rhs at h =>
    rw [finsum_choose_zero_mul_smul]
  simpa using h.symm

/-- The module mode commutator is a finite sum of state-product modes, for any state cutoff. -/
theorem lie_ncoeff_field_eq_sum (B : A.WeakModule M) (a b : V) (m n : ℤ) {N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → ((A.field a)[[(i : ℤ)]]) b = 0) :
    ⁅(B.field a)[[m]], (B.field b)[[n]]⁆ =
      ∑ i ∈ Finset.range N, Ring.choose m i •
        (B.field (((A.field a)[[(i : ℤ)]]) b))[[m + n - i]] := by
  apply LinearMap.ext
  intro x
  change ((B.field a)[[m]]) (((B.field b)[[n]]) x) -
    ((B.field b)[[n]]) (((B.field a)[[m]]) x) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [ncoeff_field_comp_apply_sub_eq_finsum]
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := N) (fun i hi ↦ by
    simp [hN i hi])

/-- A state-product mode is the alternating binomial sum of module-mode compositions. -/
theorem ncoeff_field_ncoeff_apply_apply_eq_finsum (B : A.WeakModule M)
    (a b : V) (x : M) (n r : ℤ) :
    ((B.field (((A.field a)[[n]]) b))[[r]]) x =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((B.field a)[[n - i]]) (((B.field b)[[r + i]]) x) -
          (n.negOnePow : ℤ) • ((B.field b)[[n + r - i]]) (((B.field a)[[(i : ℤ)]]) x)) := by
  have h := B.jacobi a b x 0 n r
  have hz := finsum_choose_zero_mul_smul (fun _ ↦ 1)
    (fun i : ℕ ↦ ((B.field (((A.field a)[[n + i]]) b))[[r - i]]) x)
  simp only [one_mul, one_smul] at hz
  simp only [zero_add] at h
  rw [hz] at h
  simpa using h

/-- The action of a state product is the corresponding product of its action fields. -/
theorem field_ncoeff_apply (B : A.WeakModule M) (a b : V) (n : ℤ) :
    B.field (((A.field a)[[n]]) b) = VertexOperator.nthProduct n (B.field a) (B.field b) := by
  apply VertexOperator.ext_ncoeff
  intro r
  apply LinearMap.ext
  intro x
  rw [VertexOperator.ncoeff_nthProduct_apply_eq_finsum]
  exact ncoeff_field_ncoeff_apply_apply_eq_finsum B a b x n r

/-- The module field of a translated state is the formal derivative of its field. -/
@[simp]
theorem field_translation (B : A.WeakModule M) (a : V) :
    B.field (A.translation a) = VertexOperator.derivative (B.field a) := by
  rw [A.translation_apply, field_ncoeff_apply, B.field_vacuum,
    VertexOperator.nthProduct_neg_two_idField]

/-- Translated-state modes satisfy `(T a)_(n) = -n • a_(n-1)` on the module. -/
theorem ncoeff_field_translation (B : A.WeakModule M) (a : V) (n : ℤ) :
    (B.field (A.translation a))[[n]] = (-n) • (B.field a)[[n - 1]] := by
  rw [field_translation, VertexOperator.ncoeff_derivative]

/-- At m=1 the general module commutator has exactly two terms. -/
theorem lie_ncoeff_one_field (B : A.WeakModule M) (a b : V) (n : ℤ) :
    ⁅(B.field a)[[1]], (B.field b)[[n]]⁆ =
      (B.field (((A.field a)[[0]]) b))[[1 + n]] +
        (B.field (((A.field a)[[1]]) b))[[n]] := by
  apply LinearMap.ext
  intro x
  change ((B.field a)[[1]]) (((B.field b)[[n]]) x) -
    ((B.field b)[[n]]) (((B.field a)[[1]]) x) =
      ((B.field (((A.field a)[[0]]) b))[[1 + n]]) x +
        ((B.field (((A.field a)[[1]]) b))[[n]]) x
  rw [ncoeff_field_comp_apply_sub_eq_finsum B a b x 1 n,
    finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℕ)) (by
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by
        by_contra hne
        have htwo : 2 ≤ i := by omega
        exact hi (by simp [TauCeti.Ring.choose_one_of_two_le ℤ htwo])
      simpa using hi')]
  simp

end TauCeti.FormalVertexAxioms.WeakModule
