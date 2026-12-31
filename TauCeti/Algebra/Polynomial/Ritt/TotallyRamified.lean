/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Polynomial.Ritt.NormalForm
import TauCeti.Algebra.Polynomial.Comp.Fibre
import TauCeti.Algebra.Polynomial.Comp.XPow
import TauCeti.Algebra.Polynomial.Degree.Comp

/-!
# Ritt's second theorem: a totally ramified fibre

Ritt's second theorem describes the solutions of `G ∘ A = H ∘ B` in polynomials over a field with
`deg G = deg B = m` and `deg A = deg H = n` coprime. This file treats the case in which some fibre
of `H` has only one point, that is, `H` is the power `X ^ n` up to linear maps. Then `(G, A, H, B)`
is in normal form if `A' ≠ 0`, in every characteristic.

## Main results

* `TauCeti.isRittSolution_of_comp_eq_of_right_outer_eq_comp_X_pow`: the statement over any field,
  for `H = u ∘ X ^ n ∘ v` with `u` and `v` of degree one.
* `TauCeti.isRittSolution_of_comp_eq_of_existsUnique_eval_eq`: over an algebraically closed field
  it is enough that some value `c` is taken by `H` at exactly one point.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, proof of Lemma 20, pp. 45–49.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
  `POLY/Composition/RittWildSingle.lean`, is a prior formalization over an algebraically closed
  field. The proof here follows it in showing first that `A` is a power up to linear maps; it then
  uses `TauCeti.isRittSolution_of_comp_eq_of_eq_comp_X_pow` where the proof there factors `G`.
-/

public section

open Polynomial

namespace TauCeti

variable {F : Type*} [Field F] {n : ℕ} {G A H B : F[X]}

/-- **Ritt's second theorem for a totally ramified fibre**, over any field: let `G ∘ A = H ∘ B`,
where `H` is the power `X ^ n` up to linear maps, `A` has degree `n`, `deg G` is prime to `n` and
`A' ≠ 0`. Then `(G, A, H, B)` is in normal form for the degrees `deg G` and `n`. The proof produces
the first of the two normal forms. The condition `A' ≠ 0` is needed: in characteristic `p ≥ 5`,
`(X ^ (p - 1) + X) ∘ X ^ p = X ^ p ∘ (X ^ (p - 1) + X)` is not in normal form for the degrees
`p - 1` and `p`. -/
theorem isRittSolution_of_comp_eq_of_right_outer_eq_comp_X_pow {u v : F[X]} (hu : u.natDegree = 1)
    (hv : v.natDegree = 1) (hH : H = u.comp ((X ^ n).comp v)) (hA : A.natDegree = n)
    (hcop : G.natDegree.Coprime n) (hA' : derivative A ≠ 0) (h : G.comp A = H.comp B) :
    IsRittSolution G.natDegree n G A H B := by
  subst hA
  obtain ⟨a, -, c, rfl⟩ := exists_eq_C_mul_X_add_C_of_natDegree_eq_one hu
  -- `(G - a c) ∘ A` is a constant times an `n`-th power, so `A` is `X ^ n` up to linear maps
  have hpow : (G - C (a * c)).comp A = C a * (v.comp B) ^ A.natDegree := by
    rw [sub_comp, h, hH]
    simp [mul_add]
  obtain ⟨hn, u', v', hu', hv', hA⟩ :=
    natCast_ne_zero_and_exists_eq_comp_X_pow_comp_of_comp_eq_C_mul_pow
      (by rwa [natDegree_sub_C]) hA' hpow
  exact isRittSolution_of_comp_eq_of_eq_comp_X_pow hu' hv' hu hv hn hA hH h

/-- **Ritt's second theorem for a fibre with one point**, over an algebraically closed field: let
`G ∘ A = H ∘ B` with `deg A = deg H = n` prime to `deg G`, and `A' ≠ 0`. If `H` takes some value
`c` at exactly one point, then `(G, A, H, B)` is in normal form for the degrees `deg G` and `n`.
Over other fields this fails: over `ℝ`, `H = X (X ^ 2 + 1) ^ 2` is a bijection, and
`X ^ 2 ∘ X (X ^ 4 + 1) = H ∘ X ^ 2` is not in normal form for the degrees `2` and `5`. -/
theorem isRittSolution_of_comp_eq_of_existsUnique_eval_eq [IsAlgClosed F] (hA : A.natDegree = n)
    (hH : H.natDegree = n) (hcop : G.natDegree.Coprime n) (hA' : derivative A ≠ 0)
    (h : G.comp A = H.comp B) {c : F} (hc : ∃! x, H.eval x = c) :
    IsRittSolution G.natDegree n G A H B := by
  obtain ⟨x, -, hx⟩ := hc
  subst hH
  -- `H - c` is a constant times `(X - x) ^ n`
  have hs := IsAlgClosed.splits (H - C c)
  have hroots : (H - C c).roots = Multiset.replicate H.natDegree x := by
    rw [Multiset.eq_replicate, ← hs.natDegree_eq_card_roots, natDegree_sub_C]
    exact ⟨rfl, fun y hy ↦ hx y (by simpa [sub_eq_zero] using isRoot_of_mem_roots hy)⟩
  have hHc := hs.eq_prod_roots
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at hHc
  obtain ⟨u, v, hu, hv, huv⟩ := exists_eq_comp_X_pow_comp_of_sub_C_eq hHc
  exact isRittSolution_of_comp_eq_of_right_outer_eq_comp_X_pow hu hv huv hA hcop hA' h

end TauCeti
