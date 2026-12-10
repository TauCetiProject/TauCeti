/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Basic

/-!
# Group-equivariant chains of lifts

Let `G j` be monoids acting on the stages `M j` by representations `ρ j`, and let `G j × G (j + 1)`
act on the data `S j` by representations `ω j`. Bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`
are *equivariant* if `ρ (j + 1) g' ∘ₗ b j s = b j (ω j (g, g') s) ∘ₗ ρ j g`, as for a theta lift
with its Weil action on data. Then the chain of lifts `TauCeti.TensorChain.lift b` is equivariant:
moving the factor `i` of a tensor by `ω i (a i, a (i + 1))` and the starting vector by `ρ 0 (a 0)`
moves the value of the chain of length `m` by `ρ m (a m)`
(`TauCeti.TensorChain.lift_map_of_equivariant`, the form of `TauCeti.TensorChain.lift_intertwine`
for representations).

Moreover, let `j < m`, let the steps up to `j` be equivariant, let `ω i (z i, z (i + 1)) = 1` for
all `i ≤ j`, and let the tensor be fixed by `ω j (1, z (j + 1))` acting on its factor `j` alone.
Then the chain takes the same value at `x` and at `ρ 0 (z 0) x`
(`TauCeti.TensorChain.lift_rep_apply_eq_of_map_eq`): an element of the first monoid can be moved
through the chain to a stage where it fixes the data. No inverses are needed, since
`ω j (z j, 1) * ω j (1, z (j + 1)) = 1`.

## Main results

* `TauCeti.TensorChain.lift_map_of_equivariant`: equivariance of the chain of lifts.
* `TauCeti.TensorChain.lift_rep_apply_eq_of_map_eq`: moving an element to the source of the chain.

## Provenance

Adapted from `New.TensorChain.lift_kernelLift_map_omega` and
`New.TensorChain.lift_algFormRep_of_map_eq` in `grh/src/New/UpperBound/Objects/LiftChains.lean` of
[lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic PBC). There the steps are the
lifts of theta kernels between algebraic modular forms on definite unitary groups, with the right
translation and the Weil action; here they are any equivariant bilinear steps.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open scoped TensorProduct

namespace TauCeti.TensorChain

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
  (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))

section Monoid

variable {G : ℕ → Type*} [∀ j, Monoid (G j)] (ρ : ∀ j : ℕ, Representation R (G j) (M j))
  (ω : ∀ j : ℕ, Representation R (G j × G (j + 1)) (S j))

/-- **Equivariance of a chain of lifts.** If each of the first `m` steps `b i` intertwines `ω i`
and `ρ`, then moving the factor `i` of a tensor by `ω i (a i, a (i + 1))` and the starting vector
by `ρ 0 (a 0)` moves the value of the chain of length `m` by `ρ m (a m)`. -/
theorem lift_map_of_equivariant {m : ℕ}
    (hb : ∀ (i : Fin m) (g : G i) (g' : G (i + 1)) (s : S i),
      ρ (i + 1) g' ∘ₗ b i s = b i (ω i (g, g') s) ∘ₗ ρ i g)
    (a : ∀ j : ℕ, G j) (x : M 0) (z : ⨂[R] i : Fin m, S i) :
    lift b (ρ 0 (a 0) x) m (PiTensorProduct.map (fun i : Fin m ↦ ω i (a i, a (i + 1))) z) =
      ρ m (a m) (lift b x m z) :=
  (lift_intertwine b b (fun i ↦ ω i (a i, a (i + 1))) (fun j ↦ ρ j (a j)) x m
    (fun i s ↦ hb i (a i) (a (i + 1)) s) z).symm

/-- **Moving an element to the source of a chain.** Let `j < m`, let the steps `b i` with `i ≤ j`
intertwine `ω i` and `ρ`, and let `z i ∈ G i` with `ω i (z i, z (i + 1)) = 1` for every `i ≤ j`. If
`ω j (1, z (j + 1))`, acting alone on the factor `j`, fixes the tensor `t`, then the chain of length
`m` with data `t` takes the same value at `ρ 0 (z 0) x` and at `x`. -/
theorem lift_rep_apply_eq_of_map_eq {m j : ℕ} (hj : j < m)
    (hb : ∀ i ≤ j, ∀ (g : G i) (g' : G (i + 1)) (s : S i),
      ρ (i + 1) g' ∘ₗ b i s = b i (ω i (g, g') s) ∘ₗ ρ i g)
    {z : ∀ i : ℕ, G i} (hz : ∀ i ≤ j, ω i (z i, z (i + 1)) = 1)
    {t : ⨂[R] i : Fin m, S i}
    (h_fix : PiTensorProduct.map
      (fun i : Fin m ↦ if (i : ℕ) = j then ω i (1, z (i + 1)) else LinearMap.id) t = t)
    (x : M 0) :
    lift b (ρ 0 (z 0) x) m t = lift b x m t := by
  -- `ω j (z j, 1) * ω j (1, z (j + 1)) = ω j (z j, z (j + 1)) = 1`, so `ω j (z j, 1)` on the
  -- factor `j` also fixes `t`.
  have h_fix' : PiTensorProduct.map
      (fun i : Fin m ↦ if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id) t = t := by
    have h_one : (fun i : Fin m ↦
        (if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id) ∘ₗ
          (if (i : ℕ) = j then ω i (1, z (i + 1)) else LinearMap.id)) = fun _ ↦ LinearMap.id := by
      funext i
      split_ifs with h
      · rw [← Module.End.mul_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
          hz i h.le, Module.End.one_eq_id]
      · rfl
    have h := congrArg (PiTensorProduct.map
      (fun i : Fin m ↦ if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id)) h_fix
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, h_one, PiTensorProduct.map_id,
      LinearMap.id_apply] at h
    exact h.symm
  -- Move the tuple `a` that is `z i` up to stage `j` and `1` after it through the chain.
  set a : ∀ i : ℕ, G i := fun i ↦ if i ≤ j then z i else 1 with ha
  have h_int (i : Fin m) (s : S i) :
      ρ (i + 1) (a (i + 1)) ∘ₗ b i s = b i (ω i (a i, a (i + 1)) s) ∘ₗ ρ i (a i) := by
    by_cases hi : (i : ℕ) ≤ j
    · exact hb i hi _ _ s
    · -- after stage `j` every action is trivial
      simp only [ha, hi, (Nat.lt_succ_of_lt (not_le.1 hi)).not_ge, ↓reduceIte, Prod.mk_one_one,
        map_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_apply]
  have h_factors : (fun i : Fin m ↦ ω i (a i, a (i + 1))) =
      fun i : Fin m ↦ if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id := by
    funext i
    rcases lt_trichotomy (i : ℕ) j with h_lt | h_eq | h_gt
    · simp only [ha, h_lt.le, Nat.succ_le_of_lt h_lt, h_lt.ne, ↓reduceIte, hz i h_lt.le,
        Module.End.one_eq_id]
    · simp only [ha, h_eq, le_refl, Nat.not_succ_le_self, ↓reduceIte]
    · simp only [ha, h_gt.not_ge, (Nat.lt_succ_of_lt h_gt).not_ge, h_gt.ne', ↓reduceIte,
        Prod.mk_one_one, map_one, Module.End.one_eq_id]
  have h_eq := (lift_intertwine b b (fun i ↦ ω i (a i, a (i + 1))) (fun j ↦ ρ j (a j)) x m
    h_int t).symm
  rw [h_factors, h_fix'] at h_eq
  -- `a 0 = z 0` and `a m = 1`, since `0 ≤ j < m`
  have h0 : a 0 = z 0 := by simp only [ha, Nat.zero_le, ↓reduceIte]
  have hm : a m = 1 := by simp only [ha, hj.not_ge, ↓reduceIte]
  rw [h0, hm, map_one, one_apply_eq_self] at h_eq
  exact h_eq

end Monoid

end TauCeti.TensorChain
