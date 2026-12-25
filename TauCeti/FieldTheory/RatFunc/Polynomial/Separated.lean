/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.Minpoly.BaseChange
import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.FieldTheory.RatFunc.Polynomial.Luroth
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Irreducibility of `G(Y) - H(X)` for coprime degrees

Let `G` and `H` be polynomials over a field `F`. If their degrees are coprime, then the curve
`G(y) = H(x)` is irreducible: the polynomial `G(Y) - H(X)` is irreducible in `F[X][Y]`. This is what
allows the fibres of the two maps in an equation `G ∘ A = H ∘ B` to be compared, as in
Ritt's second theorem. Coprimality is needed, as `Y ^ 2 - X ^ 2 = (Y - X) (Y + X)` shows.

The case `G = Y ^ n` says that `Y ^ n - f` is irreducible over `k[t]` when `n` is coprime to the
degree of `f`. For `n ≠ 0`, Gauss's lemma then gives irreducibility over `k(t)`.

## Main results

* `Polynomial.irreducible_map_C_sub_C`: `G(Y) - H(X)` is irreducible for coprime degrees.
* `TauCeti.irreducible_X_pow_sub_C_of_coprime_natDegree` and
  `TauCeti.irreducible_X_pow_sub_C_algebraMap_ratFunc_of_coprime_natDegree`: `Y ^ n - f` is
  irreducible over `k[t]` when `n` is coprime to `deg f`, and over `k(t)` if moreover `n ≠ 0`.

## Implementation notes

The source compares the terms of top weight of two factors of `G(Y) - H(X)`. The proof here is by
degrees of fields: with `t = H(X)`, the polynomial `G(Y) - t` is irreducible of degree `deg G` over
`F(t)`, and stays so over `F(X)`, whose degree over `F(t)` is `deg H`. If `G` or `H` is constant,
then coprimality makes the other one linear, and this case is immediate.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Lemma 3, p. 27.
-/

public section

open IntermediateField

namespace Polynomial

variable {F : Type*} [Field F]

/-- For nonconstant polynomials `G` and `H` and `t = H(X)`, the polynomial `G(Y) - t` is
irreducible over `F(t)`. -/
private theorem irreducible_map_sub_C_gen {G H : F[X]} (hG : 0 < G.natDegree)
    (hH : 0 < H.natDegree) :
    Irreducible (G.map (algebraMap F F⟮algebraMap F[X] (RatFunc F) H⟯) -
      C (AdjoinSimple.gen F (algebraMap F[X] (RatFunc F) H))) := by
  have hconst {P : F[X]} (hP : 0 < P.natDegree) :
      ¬∃ c, algebraMap F[X] (RatFunc F) P = RatFunc.C c := fun ⟨_, hc⟩ ↦
    hP.ne' (TauCeti.RatFunc.natDegree_eq_zero_of_algebraMap_eq_C hc)
  -- `t` may be replaced by the transcendental element `G(X)`, for which `X` is a root
  let e := (RatFunc.algEquivOfTranscendental _
    (RatFunc.transcendental_of_ne_C _ (hconst hG))).symm.trans
      (RatFunc.algEquivOfTranscendental _ (RatFunc.transcendental_of_ne_C _ (hconst hH)))
  have h := (algebraMap F[X] (RatFunc F) G).irreducible_minpolyX (hconst hG)
  rw [← MulEquiv.irreducible_iff (mapEquiv e.toRingEquiv)] at h
  convert h using 1
  rw [mapEquiv_apply, Polynomial.map_sub, Polynomial.map_mul, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap, Polynomial.map_one, Polynomial.map_one, mul_one, map_map, map_C]
  exact congrArg₂ (fun f c ↦ G.map f - C c) (RingHom.ext fun x ↦ (e.commutes x).symm)
    (Subtype.ext (by simp [e]))

/-- **`G(Y) - H(X)` is irreducible for coprime degrees**: for polynomials `G` and `H` of coprime
degrees over a field, `G(Y) - H(X)` is irreducible in `F[X][Y]` (Schinzel, §1.4, Lemma 3, for
nonconstant `G` and `H`). -/
theorem irreducible_map_C_sub_C {G H : F[X]} (hcop : Nat.Coprime G.natDegree H.natDegree) :
    Irreducible (G.map C - C H) := by
  rcases Nat.eq_zero_or_pos G.natDegree with hG | hG
  · -- if `G` is constant, then `H` is linear, and `G - H(X)` is a prime of `F[X]`
    rw [hG, Nat.coprime_zero_left] at hcop
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hG
    rw [map_C, ← C_sub]
    refine (prime_C_iff.mpr (prime_of_natDegree_eq_one ?_)).irreducible
    rw [natDegree_sub, natDegree_sub_C, hcop]
  have hlt : (C H : F[X][X]).natDegree < (G.map C).natDegree := by
    rwa [natDegree_C, natDegree_map]
  -- the leading coefficient is a unit, so it suffices to prove irreducibility over `F(X)`
  have hprim : (G.map C - C H : F[X][X]).IsPrimitive := by
    refine isPrimitive_of_isUnit_leadingCoeff ?_
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), leadingCoeff_map]
    exact isUnit_C.mpr (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hG)).isUnit
  refine hprim.irreducible_of_irreducible_map_of_injective (RatFunc.algebraMap_injective F) ?_
  rcases Nat.eq_zero_or_pos H.natDegree with hH | hH
  · -- if `H` is constant, then `G` is linear
    rw [hH, Nat.coprime_zero_right] at hcop
    refine irreducible_of_natDegree_eq_one ?_
    rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective F), natDegree_sub_C,
      natDegree_map, hcop]
  -- `F(X)` has degree `deg H` over `F(H)`
  have h := (irreducible_map_sub_C_gen hG hH).map_of_coprime_finrank (k' := RatFunc F) ?_
  · convert h using 1
    simp [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, RatFunc.algebraMap_eq_C]
  · rw [TauCeti.RatFunc.finrank_adjoin_algebraMap, natDegree_sub_C, natDegree_map]
    exact hcop

end Polynomial

namespace TauCeti

open Polynomial

/-- **`Y ^ n - f` is irreducible over `k[t]` when `n` is coprime to `deg f`**: the case `G = X ^ n`
of `Polynomial.irreducible_map_C_sub_C`. -/
theorem irreducible_X_pow_sub_C_of_coprime_natDegree {k : Type*} [Field k] {n : ℕ} {f : k[X]}
    (hcop : n.Coprime f.natDegree) : Irreducible (X ^ n - C f : k[X][X]) := by
  simpa using irreducible_map_C_sub_C (G := X ^ n) (H := f) (by rwa [natDegree_X_pow])

/-- **`Y ^ n - f` is irreducible over `k(t)` when `n` is coprime to `deg f`**: if `n ≠ 0` is
coprime to the degree of `f ∈ k[t]`, then `Y ^ n - f` is irreducible over `k(t)`. For `n = 0` and
`f` of degree one it is a unit. -/
theorem irreducible_X_pow_sub_C_algebraMap_ratFunc_of_coprime_natDegree {k : Type*} [Field k]
    {n : ℕ} {f : k[X]} (hn : n ≠ 0) (hcop : n.Coprime f.natDegree) :
    Irreducible (X ^ n - C (algebraMap k[X] (RatFunc k) f)) := by
  -- by Gauss's lemma, irreducibility over `k[t]` suffices
  simpa using ((monic_X_pow_sub_C f hn).irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc k)).mp (irreducible_X_pow_sub_C_of_coprime_natDegree hcop)

end TauCeti
