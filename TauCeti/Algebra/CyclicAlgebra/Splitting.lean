/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CyclicAlgebra.Presentation
public import TauCeti.RingTheory.Etale.Torsor.GaloisMap
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log

/-!
# Splitting a cyclic algebra over its coefficients

Let `B / R` be a finite étale torsor under a cyclic group of order `n` with generator `g`, for
instance the extension of rings of integers of an unramified extension of nonarchimedean local
fields, and let `D` be an algebra with a presentation `Π b = g(b) Π`, `Π ^ n = π` over `B`
(`TauCeti.CyclicAlgebraPresentation`). The base change `B ⊗[R] D` is the direct sum of `n` copies of
`B ^ n`, indexed by the embeddings `gⁱ` of the coefficients. In these coordinates a coefficient `c`
acts on the `i`th summand as the scalar `gⁱ c`, and `Π` maps the `(i + 1)`st summand to the `i`th
one by the diagonal matrix with entry `π` at `i` and `1` elsewhere. These are the transition maps of
the complete periodic lattice chain in `B ^ n`, so `B ⊗[R] D` is the order of the matrices
over `B` which are upper triangular modulo `π`.

## Main definitions

* `TauCeti.Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap`: the Galois isomorphism
  `B ⊗[R] B ≃ₐ[B] (Fin n → B)`, indexed by the powers of a generator.
* `TauCeti.CyclicAlgebraPresentation.splitCoords`: the coordinates
  `B ⊗[R] D ≃ₗ[B] (Fin n → Fin n → B)`.

## Main results

* `TauCeti.CyclicAlgebraPresentation.splitCoords_mulLeft_coeff`,
  `TauCeti.CyclicAlgebraPresentation.splitCoords_mulLeft_unif`: the action of the coefficients
  and of `Π` in these coordinates.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), §3 and §5 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

open TensorProduct

namespace TauCeti

variable {R B D : Type*} [CommRing R] [CommRing B] [Algebra R B] [Ring D] [Algebra R D]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G R B]
  [Algebra.IsFiniteEtaleTorsor G R B] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  {π : R} {n : ℕ} [NeZero n] (hn : orderOf g = n)

variable (R B) in
/-- **The Galois isomorphism of a cyclic torsor**, `b ⊗ b' ↦ (i ↦ b * gⁱ • b')` for a generator `g`
of the group: `TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap` indexed by the powers of `g`. -/
noncomputable def Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap : B ⊗[R] B ≃ₐ[B] (Fin n → B) :=
  (galoisMap G R B).trans (AlgEquiv.piCongrLeft' B (fun _ ↦ B) (cyclicPowEquiv g hg hn).symm)

@[simp]
theorem Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap_tmul (b b' : B) (i : Fin n) :
    cyclicGaloisMap R B hg hn (b ⊗ₜ b') i = b * g ^ (i : ℕ) • b' := by
  simp [cyclicGaloisMap]

namespace CyclicAlgebraPresentation

variable (h : CyclicAlgebraPresentation (MulSemiringAction.toAlgHom R B g) π n D)

/-- **The splitting coordinates** on `B ⊗[R] D`. The first index `i` is the embedding `gⁱ` of the
coefficients, and the coordinates of the summand `i` are shifted by `i`, so that the `k`th
coordinate of `b ⊗ d` is `b * gⁱ(d_{k - i})`, where `d = ∑ j, d_j Π ^ j`. -/
noncomputable def splitCoords : B ⊗[R] D ≃ₗ[B] (Fin n → Fin n → B) :=
  (h.coord.baseChange R B _ _).trans <| (piRight R B B fun _ : Fin n ↦ B).trans <|
    (LinearEquiv.piCongrRight fun _ : Fin n ↦
      (Algebra.IsFiniteEtaleTorsor.cyclicGaloisMap R B hg hn).toLinearEquiv).trans
    { toFun z i k := z (k - i) i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun y j i := y i (j + i)
      left_inv z := by simp
      right_inv y := by simp }

@[simp]
theorem splitCoords_tmul (c : B) (d : D) (i k : Fin n) :
    h.splitCoords hg hn (c ⊗ₜ d) i k = c * g ^ (i : ℕ) • h.coord d (k - i) := by
  simp [splitCoords]

/-- **The coefficients act by scalars** on the summands of the splitting: `c` acts on the summand
`i` as `gⁱ(c)`. -/
theorem splitCoords_mulLeft_coeff (c : B) (x : B ⊗[R] D) (i : Fin n) :
    h.splitCoords hg hn ((LinearMap.mulLeft R (h.coeff c)).baseChange B x) i =
      (g ^ (i : ℕ) • c) • h.splitCoords hg hn x i := by
  induction x with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]
  | tmul b d =>
    ext k
    simp [smul_mul', mul_left_comm]

/-- **`Π` acts by the transitions of the complete periodic chain**: it maps the summand `i + 1` to
the summand `i`, multiplying the `i`th coordinate by `π`. -/
theorem splitCoords_mulLeft_unif (x : B ⊗[R] D) (i k : Fin n) :
    h.splitCoords hg hn ((LinearMap.mulLeft R h.unif).baseChange B x) i k =
      (if k = i then algebraMap R B π else 1) * h.splitCoords hg hn x (i + 1) k := by
  induction x with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, mul_add]
  | tmul b d =>
    have hpow : g ^ ((i + 1 : Fin n) : ℕ) = g ^ (i : ℕ) * g := by
      rw [← pow_succ, ← pow_mod_orderOf g (i + 1), hn, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, splitCoords_tmul, splitCoords_tmul,
      coord_unif_mul, hpow, mul_smul, sub_sub, MulSemiringAction.toAlgHom_apply, smul_mul']
    simp only [sub_eq_zero]
    split_ifs <;> simp [mul_left_comm]

end CyclicAlgebraPresentation

end TauCeti
