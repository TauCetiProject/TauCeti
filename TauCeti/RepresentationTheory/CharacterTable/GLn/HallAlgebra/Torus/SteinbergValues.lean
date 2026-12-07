/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Jacobson.FiniteType

/-!
# Steinberg-character values of the Hall-algebra Möbius function

Let `k` be a finite field of characteristic `p`, `μ = TauCeti.HallAlgebra.moebius` the inverse of
the constant function `𝟙` in `TauCeti.HallAlgebra k`, and `z` an element generating a finite field
extension `F = k[z]` of `k` acting by multiplication on a finite-dimensional `F`-vector space `V`
of dimension `d = Module.finrank F V` and `k`-dimension `n = Module.finrank k V`.

Since `(-1) ^ n · μ` agrees with the Steinberg character `St_n` on `GL_n(k)`, the signed value
`(-1) ^ n · μ(g)` at multiplication by `z` evaluates to
`(-1) ^ (n + d) · |F| ^ (d.choose 2) = (-1) ^ (n + d) · ordProj[p] |GL_d(F)|`,
which equals `(-1) ^ (n + d) · ordProj[p] |C|` for the centraliser
`C = {h : V ≃ₗ[k] V // ∀ x, h (z • x) = z • h x} ≃ GL_d(F)` of `g` in `GL_k(V)`. This matches
the classical Steinberg character value `ε_{GL_n} ε_C · |C^F|_p` at semisimple elements whose
minimal polynomial is irreducible.

## Main results

* `TauCeti.HallAlgebra.neg_one_pow_mul_moebius_ofEnd_one`:
  `(-1) ^ n · μ(1) = |k| ^ (n.choose 2)` (the degree of the Steinberg character).
* `TauCeti.HallAlgebra.neg_one_pow_mul_moebius_ofEnd_one_eq_ordProj_natCard_GL`:
  `(-1) ^ n · μ(1) = ordProj[p] (Nat.card (GL (Fin n) k))`.
* `TauCeti.HallAlgebra.neg_one_pow_mul_moebius_ofEnd_lsmul`:
  `(-1) ^ n · μ(lsmul z) = (-1) ^ (n + d) · |F| ^ (d.choose 2)`.
* `TauCeti.HallAlgebra.neg_one_pow_mul_moebius_ofEnd_lsmul_eq_ordProj_natCard_GL`:
  `(-1) ^ n · μ(lsmul z) = (-1) ^ (n + d) · ordProj[p] (Nat.card (GL (Fin d) F))`.
* `TauCeti.HallAlgebra.neg_one_pow_mul_moebius_ofEnd_lsmul_eq_ordProj_centralizer`:
  `(-1) ^ n · μ(lsmul z) = (-1) ^ (n + d) · ordProj[p] |{h ∈ GL_k(V) : h z = z h}|`.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, Wiley
  (1985), Theorem 6.4.7.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

Original formalization built on
`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic` and
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card`.
-/

public section

open Module TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- **Steinberg character degree (power form):** at the identity of `V` with `n = dim_k V`,
`(-1) ^ n · μ(1) = |k| ^ (n.choose 2)`. -/
theorem neg_one_pow_mul_moebius_ofEnd_one :
    (-1 : ℂ) ^ finrank k V * moebius (ofEnd (1 : Module.End k V)) =
      (Nat.card k : ℂ) ^ (finrank k V).choose 2 := by
  rw [moebius_ofEnd_one, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Steinberg character degree as the `p`-part of `|GL_n(k)|`:** in characteristic `p`,
`(-1) ^ n · μ(1) = ordProj[p] |GL_n(k)|`. -/
theorem neg_one_pow_mul_moebius_ofEnd_one_eq_ordProj_natCard_GL (p : ℕ) [CharP k p] :
    (-1 : ℂ) ^ finrank k V * moebius (ofEnd (1 : Module.End k V)) =
      (ordProj[p] (Nat.card (GL (Fin (finrank k V)) k)) : ℕ) := by
  rw [neg_one_pow_mul_moebius_ofEnd_one, TauCeti.ordProj_natCard_GL k p, Fintype.card_fin,
    Nat.cast_pow]

variable {F : Type*} [Field F] [Algebra k F] [Module F V] [IsScalarTower k F V] {z : F}

/-- **Steinberg value at multiplication by a field generator (power form):** if `F = k[z]` acts on
`V` with `n = dim_k V` and `d = dim_F V`, then
`(-1) ^ n · μ(lsmul z) = (-1) ^ (n + d) · |F| ^ (d.choose 2)`. -/
theorem neg_one_pow_mul_moebius_ofEnd_lsmul (hz : Algebra.adjoin k {z} = ⊤) :
    (-1 : ℂ) ^ finrank k V * moebius (ofEnd (Algebra.lsmul k k V z)) =
      (-1 : ℂ) ^ (finrank k V + finrank F V) * (Nat.card F : ℂ) ^ (finrank F V).choose 2 := by
  rw [moebius_ofEnd_lsmul hz, Lagrange.eval_nodal_range_pow_at_zero, ← mul_assoc, ← pow_add]

/-- **Steinberg value in terms of `ordProj[p] (Nat.card (GL (Fin d) F))`:** in characteristic `p`,
`(-1) ^ n · μ(lsmul z) = (-1) ^ (n + d) · ordProj[p] |GL_d(F)|`. -/
theorem neg_one_pow_mul_moebius_ofEnd_lsmul_eq_ordProj_natCard_GL (hz : Algebra.adjoin k {z} = ⊤)
    (p : ℕ) [CharP k p] :
    (-1 : ℂ) ^ finrank k V * moebius (ofEnd (Algebra.lsmul k k V z)) =
      (-1 : ℂ) ^ (finrank k V + finrank F V) *
        (ordProj[p] (Nat.card (GL (Fin (finrank F V)) F)) : ℕ) := by
  have : Module.Finite k F := finite_of_adjoin_singleton_eq_top hz
  have : Finite F := Module.finite_of_finite k
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  rw [neg_one_pow_mul_moebius_ofEnd_lsmul hz, TauCeti.ordProj_natCard_GL F p, Fintype.card_fin,
    Nat.cast_pow]

/-- **Steinberg value in terms of the centraliser `p`-part:** in characteristic `p`,
`(-1) ^ n · μ(lsmul z) = (-1) ^ (n + d) · ordProj[p] |C|`, where
`C = {h ∈ GL_k(V) : h z = z h}`. -/
theorem neg_one_pow_mul_moebius_ofEnd_lsmul_eq_ordProj_centralizer (hz : Algebra.adjoin k {z} = ⊤)
    (p : ℕ) [CharP k p] :
    (-1 : ℂ) ^ finrank k V * moebius (ofEnd (Algebra.lsmul k k V z)) =
      (-1 : ℂ) ^ (finrank k V + finrank F V) *
        (ordProj[p] (Nat.card {h : V ≃ₗ[k] V // ∀ x, h (z • x) = z • h x}) : ℕ) := by
  rw [natCard_commuteGenerator hz, neg_one_pow_mul_moebius_ofEnd_lsmul_eq_ordProj_natCard_GL hz p]

end TauCeti.HallAlgebra
