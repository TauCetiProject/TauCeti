/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.RelativeFrobenius
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Verschiebung

/-!
# Finite commutative monoid schemes with trivial Frobenius are killed by `p`

Let `k` be a commutative semiring in which the prime `p` vanishes, and let `H` be a commutative and
cocommutative bialgebra, finite projective over `k`. If the relative Frobenius of `H` is trivial,
then every point of `H` is killed by `p` for convolution, because multiplication by `p` factors
through the relative Frobenius: it is the Frobenius followed by the Verschiebung
(`TauCeti.relativeFrobeniusBialgHom_comp_verschiebungBialgHom`). In terms of schemes, the finite
locally free commutative monoid scheme `Spec H` over `Spec k` is killed by `p` if its relative
Frobenius is trivial. (As `p` vanishes in `k`, the semirings `k` and `H` are automatically rings.)

The counterpart for group schemes over an arbitrary base is
`FiniteFlatCommGroupScheme.pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero`.

## Main results

* `TauCeti.toConv_relativeFrobeniusBialgHom_eq_one_iff`: the relative Frobenius of `H` is trivial if
  and only if `x ^ p` is the constant `ε(x) ^ p` for every `x` in `H`, where `ε` is the counit.
* `TauCeti.AlgHom.convPow_eq_one_of_toConv_relativeFrobeniusBialgHom_eq_one`: if the relative
  Frobenius of `H` is trivial, then every point of `H` is killed by `p`.

## References

* R. Pink, *Finite group schemes*, lecture notes, ETH Zürich, 2004/05, §14.
-/

public section

open WithConv

namespace TauCeti

section

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [Bialgebra k H] {p : ℕ} [Fact p.Prime]

/-- The relative Frobenius of a commutative bialgebra `H` is trivial if and only if `x ^ p` is the
constant `ε(x) ^ p` for every `x` in `H`, where `ε` is the counit. -/
theorem toConv_relativeFrobeniusBialgHom_eq_one_iff (hk : (p : k) = 0) :
    toConv (relativeFrobeniusBialgHom hk H) = 1 ↔
      ∀ x : H, x ^ p = algebraMap k H (Coalgebra.counit x ^ p) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ofConv_injective ?_⟩
  · simpa using DFunLike.congr_fun (congrArg ofConv h) (TensorAlong.tmul 1 x)
  · ext x
    refine (relativeFrobeniusBialgHom_tmul hk 1 x).trans ?_
    rw [one_smul, h]
    simp

end

namespace AlgHom

variable {k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime] {hk : (p : k) = 0}
  {H : Type*} [CommSemiring H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
  [Module.Finite k H] [Module.Projective k H]

/-- **A finite commutative monoid scheme with trivial Frobenius is killed by `p`.** Let `H` be a
commutative and cocommutative bialgebra which is finite projective over a semiring in which the
prime `p` vanishes. If the relative Frobenius of `H` is trivial, then `x ^ p = 1` for every point
`x` of `H`. -/
theorem convPow_eq_one_of_toConv_relativeFrobeniusBialgHom_eq_one
    (h : toConv (relativeFrobeniusBialgHom hk H) = 1) {A : Type*} [CommSemiring A] [Algebra k A]
    (x : WithConv (H →ₐ[k] A)) : x ^ p = 1 := by
  -- Multiplication by `p` is `F ≫ V`, and `F` is trivial.
  have hid : toConv (BialgHom.id k H) ^ p = 1 := by
    rw [← relativeFrobeniusBialgHom_comp_verschiebungBialgHom hk,
      ← ofConv_toConv (relativeFrobeniusBialgHom hk H), h]
    ext y
    simp
  rw [← BialgHom.mapDomain_id_pow, hid]
  ext y
  simp

end AlgHom

end TauCeti
