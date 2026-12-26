/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Inversion
public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Alternating sums over dot orbits and the Brauer–Klimyk identity

Let `D` be a Cartan datum with finite Weyl group `W` and let `p` be a function on the weight lattice
with values in an additive commutative group. This file studies the alternating sum
`J_p(μ) = ∑_w (-1)^ℓ(w) p(w ∘ μ)` over the dot orbit of a weight `μ`. It changes sign along the
orbit: `J_p(v ∘ μ) = (-1)^ℓ(v) J_p(μ)`. It vanishes when `μ` is fixed by a reflection for the dot
action, that is, when `μ` lies on a wall of the dot action. If `ν` is a finite family of weights
whose multiplicities are invariant under `W`, then `∑_j J_p(λ + ν_j) = ∑_j J_(p(· + ν_j))(λ)`,
because `w ∘ (λ + ν) = w ∘ λ + w ν`.

If `p(x - μ)` is the multiplicity of the weight `μ` in the Verma module of highest weight `x`, then
`J_(p(· - μ))(λ)` is the multiplicity of `μ` in the signed Weyl character `ch_λ`. If `ν` lists the
weights of a finite-dimensional module `V` with multiplicity, the identity is then the coefficient
at `μ` of the Brauer–Klimyk formula `ch_λ · ch V = ∑_j ch_(λ + ν_j)`. Such a `p` has infinite
support, so it is a function here, and not an element of the group algebra of the weight lattice.

## Main definitions

* `TauCeti.CartanDatum.dotAlternatingSum`: the sum `∑_w (-1)^ℓ(w) p(w ∘ μ)`.

## Main results

* `TauCeti.CartanDatum.dotAlternatingSum_dotAction`: `J_p(v ∘ μ) = (-1)^ℓ(v) J_p(μ)`.
* `TauCeti.CartanDatum.dotAlternatingSum_eq_zero`: it vanishes at the weights fixed by a reflection.
* `TauCeti.CartanDatum.sum_dotAlternatingSum_add`: the Brauer–Klimyk identity.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. VIII, §9, Exercise 2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. VI, §24,
  Exercise 9.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [AddCommGroup S]
  (D : CartanDatum ι X Y) [Fintype D.weylGroup]

/-- The alternating sum `∑_w (-1)^ℓ(w) p(w ∘ μ)` of a function `p` over the dot orbit of `μ`. -/
noncomputable def dotAlternatingSum (p : X → S) (μ : X) : S :=
  ∑ w : D.weylGroup, (-1 : ℤ) ^ D.weylCoxeterSystem.length w • p (D.dotAction w μ)

/-- The defining formula of `TauCeti.CartanDatum.dotAlternatingSum`. -/
theorem dotAlternatingSum_def (p : X → S) (μ : X) : D.dotAlternatingSum p μ =
    ∑ w : D.weylGroup, (-1 : ℤ) ^ D.weylCoxeterSystem.length w • p (D.dotAction w μ) :=
  (rfl)

/-- **The alternating sum changes sign along a dot orbit**: `J_p(v ∘ μ) = (-1)^ℓ(v) J_p(μ)`. -/
theorem dotAlternatingSum_dotAction (p : X → S) (v : D.weylGroup) (μ : X) :
    D.dotAlternatingSum p (D.dotAction v μ) =
      (-1 : ℤ) ^ D.weylCoxeterSystem.length v • D.dotAlternatingSum p μ := by
  rw [dotAlternatingSum_def, dotAlternatingSum_def, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun w => ?_
  have hsign := map_mul (D.weylCoxeterSystem.lengthPowHom (-1 : ℤ) neg_one_sq) w v
  simp only [CoxeterSystem.lengthPowHom_apply] at hsign
  rw [Equiv.coe_mulRight, hsign, smul_smul, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    mul_one, map_mul, Equiv.Perm.mul_apply]

/-- **The alternating sum vanishes on the walls**: it is `0` at a weight `μ` which some reflection
of the Weyl group fixes for the dot action. The group of values may have `2`-torsion, so this does
not follow from `J_p(t ∘ μ) = -J_p(μ)`. -/
theorem dotAlternatingSum_eq_zero {t : D.weylGroup} (ht : D.weylCoxeterSystem.IsReflection t)
    {μ : X} (h : D.dotAction t μ = μ) (p : X → S) : D.dotAlternatingSum p μ = 0 := by
  -- The terms at `w` and `w t` cancel.
  have hsign (w : D.weylGroup) : (-1 : ℤ) ^ D.weylCoxeterSystem.length (w * t) =
      -(-1) ^ D.weylCoxeterSystem.length w := by
    simpa [ht.odd_length.neg_one_pow] using
      map_mul (D.weylCoxeterSystem.lengthPowHom (-1 : ℤ) neg_one_sq) w t
  rw [dotAlternatingSum_def]
  refine Finset.sum_involution (fun w _ => w * t) (fun w _ => ?_) (fun w _ _ hw => ?_)
    (fun w _ => Finset.mem_univ _) fun w _ => by rw [mul_assoc, ht.mul_self, mul_one]
  · rw [hsign, map_mul, Equiv.Perm.mul_apply, h, neg_smul, add_neg_cancel]
  · exact ht.length_mul_left_ne w (congrArg D.weylCoxeterSystem.length hw)

/-- **The Brauer–Klimyk identity**: for a finite family `ν` of weights whose multiplicities are
invariant under the Weyl group, `∑_j J_p(λ + ν_j) = ∑_j J_(p(· + ν_j))(λ)`. -/
theorem sum_dotAlternatingSum_add {J : Type*} [Fintype J] {ν : J → X}
    (hν : ∀ (w : D.weylGroup) x,
      Function.occCount ν (D.weightAction w x) = Function.occCount ν x)
    (p : X → S) (lam : X) :
    ∑ j, D.dotAlternatingSum p (lam + ν j) =
      ∑ j, D.dotAlternatingSum (fun x => p (x + ν j)) lam := by
  simp only [dotAlternatingSum_def]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := J))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  -- `w` permutes the family `ν`, since `ν` and `w ν` take every value equally often.
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_occCount_eq
    (u := fun j => D.weightAction w (ν j)) (v := ν) fun x => by
      obtain ⟨y, rfl⟩ := (D.weightAction w).surjective x
      rw [hν, Function.occCount_def, Function.occCount_def]
      simp only [EmbeddingLike.apply_eq_iff_eq]
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  rw [dotAction_add, ← Function.comp_apply (f := ν), hσ]

end TauCeti.CartanDatum
