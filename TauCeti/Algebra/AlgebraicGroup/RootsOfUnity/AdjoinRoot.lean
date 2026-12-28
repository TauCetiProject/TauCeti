/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.MonoidAlgebra.Etale
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The coordinate ring of `μ_N` as `R[X]/(X ^ N - 1)`

The coordinate ring of `μ_N = D(ℤ/N)` over a commutative ring `R` is the group algebra
`R[Multiplicative (ZMod N)]`. For `N ≠ 0` it is also the classical `R[X]/(X ^ N - 1)`, the standard
generator corresponding to the class of `X`. Both sides are presented by a single `N`th root of
unity: an algebra map out of either is determined by the image of its generator, which may be any
`N`th root of unity.

## Main definitions

* `TauCeti.RootsOfUnityGroup.adjoinRootEquiv`: the `R`-algebra isomorphism
  `R[X]/(X ^ N - 1) ≃ R[Multiplicative (ZMod N)]` taking the class of `X` to the standard
  generator.

## Main results

* `TauCeti.RootsOfUnityGroup.adjoinRootEquiv_root`: the equivalence takes the class of `X` to the
  standard generator.
* `TauCeti.RootsOfUnityGroup.adjoinRootEquiv_symm_single_generator`: the inverse takes the
  standard generator to the class of `X`.
* `AdjoinRoot.root_X_pow_sub_one_pow_eq_pow_iff`: two powers of the class of `X` in
  `R[X]/(X ^ n - 1)` agree if and only if their exponents are congruent modulo `n`.
* `TauCeti.RootsOfUnityGroup.isReduced_adjoinRoot_X_pow_sub_one_iff`: over a field `k`, the ring
  `k[X]/(X ^ n - 1)` is reduced if and only if `n ≠ 0` in `k`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

namespace TauCeti.RootsOfUnityGroup

open Polynomial

variable {R : Type*} [CommRing R] (n : ℕ) [NeZero n]

/-- For `n ≠ 0`, the coordinate ring `R[Multiplicative (ZMod n)]` of `μ_n` is `R[X]/(X ^ n - 1)`,
the class of `X` corresponding to the standard generator (`adjoinRootEquiv_root`). -/
noncomputable def adjoinRootEquiv :
    AdjoinRoot (X ^ n - 1 : R[X]) ≃ₐ[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (MonoidAlgebra.single (generator n) 1) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, single_generator_pow_eq_one, sub_self]))
    ((pointsMulEquiv (R := R) n).symm
      (rootsOfUnity.mkOfPowEq _ (AdjoinRoot.root_X_pow_sub_one_pow n))).ofConv
    (algHom_ext n (by
      rw [AlgHom.comp_apply, pointsMulEquiv_symm_apply_single_generator,
        rootsOfUnity.coe_mkOfPowEq, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]))
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, pointsMulEquiv_symm_apply_single_generator,
        rootsOfUnity.coe_mkOfPowEq, AlgHom.id_apply]))

/-- The equivalence `adjoinRootEquiv` takes the class of `X` to the standard generator. -/
@[simp]
theorem adjoinRootEquiv_root :
    adjoinRootEquiv (R := R) n (AdjoinRoot.root _) = MonoidAlgebra.single (generator n) 1 := by
  rw [adjoinRootEquiv, AlgEquiv.ofAlgHom_apply, AdjoinRoot.liftAlgHom_root]

/-- The inverse of `adjoinRootEquiv` takes the standard generator to the class of `X`. -/
@[simp]
theorem adjoinRootEquiv_symm_single_generator :
    (adjoinRootEquiv (R := R) n).symm (MonoidAlgebra.single (generator n) 1) =
      AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootEquiv_root]

variable {n} in
/-- The powers `ξ ^ k` and `ξ ^ j` of the class `ξ` of `X` in `R[X]/(X ^ n - 1)` agree exactly when
`k ≡ j` modulo `n`: the class of `X` has order `n`. -/
theorem _root_.AdjoinRoot.root_X_pow_sub_one_pow_eq_pow_iff [Nontrivial R] {k j : ℕ} :
    AdjoinRoot.root (X ^ n - 1 : R[X]) ^ k = AdjoinRoot.root (X ^ n - 1 : R[X]) ^ j ↔
      k ≡ j [MOD n] := by
  rw [← (adjoinRootEquiv (R := R) n).injective.eq_iff, map_pow, map_pow, adjoinRootEquiv_root,
    MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow, one_pow,
    (MonoidAlgebra.single_left_injective one_ne_zero).eq_iff, ← ZMod.natCast_eq_natCast_iff]
  simp [← ofAdd_nsmul]

/-- Over a field `k`, the coordinate ring `k[X]/(X ^ n - 1)` of `μ_n` is reduced if and only if
`n` is nonzero in `k`. It is the group algebra of a cyclic group of order `n`, which is reduced
exactly when `n` is invertible in `k`. -/
theorem isReduced_adjoinRoot_X_pow_sub_one_iff {k : Type*} [Field k] :
    IsReduced (AdjoinRoot (X ^ n - 1 : k[X])) ↔ (n : k) ≠ 0 := by
  have e := adjoinRootEquiv (R := k) n
  have hred : IsReduced (AdjoinRoot (X ^ n - 1 : k[X])) ↔
      IsReduced (MonoidAlgebra k (Multiplicative (ZMod n))) :=
    ⟨fun _ ↦ isReduced_of_injective e.symm e.symm.injective,
      fun _ ↦ isReduced_of_injective e e.injective⟩
  rw [hred, TauCeti.MonoidAlgebra.isReduced_iff_isUnit_card, isUnit_iff_ne_zero,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end TauCeti.RootsOfUnityGroup
