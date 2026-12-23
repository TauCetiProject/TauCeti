/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DotAction
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Alternating sums over dot orbits and the Brauer–Klimyk identity

Let `D` be a Cartan datum with finite Weyl group `W` and let `p` be a function on the weight lattice
with values in a ring. This file studies the alternating sum `J_p(μ) = ∑_w (-1)^ℓ(w) p(w ∘ μ)` over
the dot orbit of a weight `μ`. It vanishes when `μ` is fixed by a reflection for the dot action,
that is, when `μ` lies on a wall of the dot action. If `ν` is a finite family of weights whose
multiplicities are invariant under `W`, then `∑_j J_p(λ + ν_j) = ∑_j J_(p(· + ν_j))(λ)`, because
`w ∘ (λ + ν) = w ∘ λ + w ν`.

If `p(x - μ)` is the multiplicity of the weight `μ` in the Verma module of highest weight `x`, then
`J_(p(· - μ))(λ)` is the multiplicity of `μ` in the signed Weyl character `ch_λ`. If `ν` lists the
weights of a finite-dimensional module `V` with multiplicity, the identity is then the coefficient
at `μ` of the Brauer–Klimyk formula `ch_λ · ch V = ∑_j ch_(λ + ν_j)`. Such a `p` has infinite
support, so it is a function here, and not an element of the group algebra of the weight lattice.

## Main definitions

* `TauCeti.CartanDatum.dotAlternatingSum`: the sum `∑_w (-1)^ℓ(w) p(w ∘ μ)`.

## Main results

* `TauCeti.CartanDatum.dotAlternatingSum_eq_zero`: it vanishes at the weights fixed by a reflection.
* `TauCeti.CartanDatum.sum_dotAlternatingSum_add`: the Brauer–Klimyk identity.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. VIII, §9, Exercise 2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. VI, §24,
  Exercise 9.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Ring S]
  (D : CartanDatum ι X Y) [Fintype D.weylGroup]

/-- The alternating sum `∑_w (-1)^ℓ(w) p(w ∘ μ)` of a function `p` over the dot orbit of `μ`. -/
noncomputable def dotAlternatingSum (p : X → S) (μ : X) : S :=
  ∑ w : D.weylGroup, (-1) ^ D.weylCoxeterSystem.length w * p (D.dotAction w μ)

/-- The defining formula of `TauCeti.CartanDatum.dotAlternatingSum`. -/
theorem dotAlternatingSum_def (p : X → S) (μ : X) : D.dotAlternatingSum p μ =
    ∑ w : D.weylGroup, (-1) ^ D.weylCoxeterSystem.length w * p (D.dotAction w μ) :=
  (rfl)

/-- **The alternating sum vanishes on the walls**: it is `0` at a weight `μ` which some reflection
of the Weyl group fixes for the dot action. -/
theorem dotAlternatingSum_eq_zero {t : D.weylGroup} (ht : D.weylCoxeterSystem.IsReflection t)
    {μ : X} (h : D.dotAction t μ = μ) (p : X → S) : D.dotAlternatingSum p μ = 0 := by
  -- The terms at `w` and `w t` cancel.
  have hsign (w : D.weylGroup) : (-1 : S) ^ D.weylCoxeterSystem.length (w * t) =
      -(-1) ^ D.weylCoxeterSystem.length w := by
    rw [neg_one_pow_eq_pow_mod_two, D.weylCoxeterSystem.length_mul_mod_two,
      ← neg_one_pow_eq_pow_mod_two, pow_add, ht.odd_length.neg_one_pow, mul_neg_one]
  rw [dotAlternatingSum_def]
  refine Finset.sum_involution (fun w _ => w * t) (fun w _ => ?_) (fun w _ _ hw => ?_)
    (fun w _ => Finset.mem_univ _) fun w _ => by rw [mul_assoc, ht.mul_self, mul_one]
  · rw [hsign, map_mul, Equiv.Perm.mul_apply, h, neg_mul, add_neg_cancel]
  · exact ht.length_mul_left_ne w (congrArg D.weylCoxeterSystem.length hw)

/-- **The Brauer–Klimyk identity**: for a finite family `ν` of weights whose multiplicities are
invariant under the Weyl group, `∑_j J_p(λ + ν_j) = ∑_j J_(p(· + ν_j))(λ)`. -/
theorem sum_dotAlternatingSum_add {J : Type*} [Fintype J] {ν : J → X}
    (hν : ∀ (w : D.weylGroup) x,
      Nat.card {j // ν j = D.weightAction w x} = Nat.card {j // ν j = x})
    (p : X → S) (lam : X) :
    ∑ j, D.dotAlternatingSum p (lam + ν j) =
      ∑ j, D.dotAlternatingSum (fun x => p (x + ν j)) lam := by
  simp only [dotAlternatingSum_def]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := J))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  -- `w` permutes the family `ν`, since the fibers of `ν` and of `w ν` have the same size.
  have hcard (x : X) : Nat.card {j // D.weightAction w (ν j) = x} = Nat.card {j // ν j = x} := by
    obtain ⟨y, rfl⟩ := (D.weightAction w).surjective x
    simp only [EmbeddingLike.apply_eq_iff_eq, hν]
  let e (x : X) := (Finite.card_eq.mp (hcard x)).some
  refine Fintype.sum_equiv (Equiv.ofFiberEquiv e) _ _ fun j => ?_
  have hj : ν (Equiv.ofFiberEquiv e j) = D.weightAction w (ν j) := Equiv.ofFiberEquiv_map e j
  have hadd : D.dotAction w (lam + ν j) = D.dotAction w lam + D.weightAction w (ν j) := by
    rw [← sub_eq_iff_eq_add', dotAction_sub_dotAction, add_sub_cancel_left]
  rw [hj, hadd]

end TauCeti.CartanDatum
