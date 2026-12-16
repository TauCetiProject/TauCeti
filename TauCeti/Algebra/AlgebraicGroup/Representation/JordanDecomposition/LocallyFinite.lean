/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.PointsAction
public import TauCeti.LinearAlgebra.JordanChevalley.LocallyFinite
import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Jordan decomposition of points on arbitrary comodules

Let `H` be a commutative Hopf algebra over a field `k`, let `K` be a perfect extension field and
let `g` be a `K`-valued point of the affine group represented by `H`. The Jordan factors `g_s` and
`g_u` of `g` are characterized by their actions on finite-dimensional comodules. This file
describes their actions on an arbitrary comodule `M`, for instance on the regular comodule `H`,
which is the regular representation of the group.

The point `g` acts on `K ⊗[k] M` by a locally finite automorphism, because `M` is the union of
its finite-dimensional subcomodules. Semisimple points act semisimply and unipotent points act
locally unipotently on `K ⊗[k] M`. Hence the actions of `g_s` and `g_u` form the unique
commuting factorization of the action of `g` into a semisimple and a locally unipotent
automorphism, that is, its multiplicative Jordan–Chevalley decomposition, and they induce the
Jordan factors of the action of `g` on every finite-dimensional stable subspace of `K ⊗[k] M`.

## Main results

* `TauCeti.HopfAlgebra.IsSemisimplePoint.isSemisimple_endOfPoint`: a semisimple point acts
  semisimply on the scalar extension of every comodule.
* `TauCeti.HopfAlgebra.IsUnipotentPoint.exists_pow_endOfPoint_sub_one_apply_eq_zero`: a unipotent
  point acts locally unipotently on the scalar extension of every comodule.
* `TauCeti.HopfAlgebra.Point.isSemisimple_ofLinearEquiv_pointsAction_semisimplePart`,
  `TauCeti.HopfAlgebra.Point.exists_pow_pointsAction_unipotentPart_sub_one_apply_eq_zero`,
  `TauCeti.HopfAlgebra.Point.commute_ofLinearEquiv_pointsAction_semisimplePart_unipotentPart` and
  `TauCeti.HopfAlgebra.Point.ofLinearEquiv_pointsAction_semisimplePart_mul_unipotentPart`: the
  actions of `g_s` and `g_u` on `K ⊗[k] M` are semisimple and locally unipotent, commute, and
  multiply to the action of `g`.
* `TauCeti.HopfAlgebra.Point.isSemisimple_locallyUnipotent_unique`: a commuting factorization of
  the action of `g` on `K ⊗[k] M` into a semisimple and a locally unipotent automorphism consists
  of the actions of `g_s` and `g_u`.
* `TauCeti.HopfAlgebra.Point.coe_semisimplePart_apply_eq_endOfPoint` and
  `TauCeti.HopfAlgebra.Point.coe_unipotentPart_apply_eq_endOfPoint`: on a finite-dimensional
  stable subspace of `K ⊗[k] M`, the Jordan factors of the action of `g` are the actions of `g_s`
  and `g_u`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 9.17 and its application to the regular
  representation.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open LinearMap WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v x

section Points

variable {k : Type u} {H : Type v} {K : Type x} [Field k] [Ring H] [_root_.HopfAlgebra k H]
  [Field K] [Algebra k K]

/-- A semisimple point acts semisimply on the scalar extension of every comodule, not only of
the finite-dimensional ones: the comodule is the union of its finite-dimensional
subcomodules. -/
theorem IsSemisimplePoint.isSemisimple_endOfPoint {g : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] :
    Module.End.IsSemisimple (Comodule.endOfPoint M g.ofConv) :=
  Comodule.isSemisimple_endOfPoint_of_forall_finite g.ofConv fun N _ ↦
    have : Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm
    (isSemisimplePoint_iff_forall_isSemisimple_endOfPoint g).1 hg
      (FGComoduleCat.of (R := k) (C := H) N)

/-- A unipotent point acts locally unipotently on the scalar extension of every comodule: the
comodule is the union of its finite-dimensional subcomodules, on each of which the point acts
unipotently. -/
theorem IsUnipotentPoint.exists_pow_endOfPoint_sub_one_apply_eq_zero {g : WithConv (H →ₐ[k] K)}
    (hg : IsUnipotentPoint g) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    (z : K ⊗[k] M) : ∃ n : ℕ, ((Comodule.endOfPoint M g.ofConv - 1) ^ n) z = 0 :=
  Comodule.exists_pow_endOfPoint_sub_one_apply_eq_zero_of_forall_finite g.ofConv (fun N _ ↦
    have : Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm
    (isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).1 hg
      (FGComoduleCat.of (R := k) (C := H) N)) z

end Points

namespace Point

variable (k H K : Type u) [Field k] [CommRing H] [_root_.HopfAlgebra k H]
  [Field K] [Algebra k K] [PerfectField K]
  (g : WithConv (H →ₐ[k] K)) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]

/-- The semisimple part of a point acts semisimply on the scalar extension of every comodule,
not only of the finite-dimensional ones. -/
theorem isSemisimple_ofLinearEquiv_pointsAction_semisimplePart :
    GeneralLinearGroup.IsSemisimple
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (semisimplePart k H K g))) := by
  rw [GeneralLinearGroup.isSemisimple_def, LinearMap.GeneralLinearGroup.val_ofLinearEquiv,
    Comodule.pointsAction_toLinearMap]
  exact IsSemisimplePoint.isSemisimple_endOfPoint
    ((isSemisimplePoint_def _).2 (isSemisimple_pointsAction_semisimplePart k H K g)) M

/-- The unipotent part of a point acts locally unipotently on the scalar extension of every
comodule. -/
theorem exists_pow_pointsAction_unipotentPart_sub_one_apply_eq_zero
    (z : K ⊗[k] M) :
    ∃ n : ℕ, (((LinearMap.GeneralLinearGroup.ofLinearEquiv
      (Comodule.pointsAction M (unipotentPart k H K g)) : Module.End K (K ⊗[k] M)) - 1) ^ n) z =
        0 := by
  rw [LinearMap.GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]
  exact IsUnipotentPoint.exists_pow_endOfPoint_sub_one_apply_eq_zero
    ((isUnipotentPoint_def _).2 (isUnipotent_pointsAction_unipotentPart k H K g)) M z

/-- The actions of the semisimple and unipotent parts of a point on the scalar extension of a
comodule commute. -/
theorem commute_ofLinearEquiv_pointsAction_semisimplePart_unipotentPart :
    Commute
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (semisimplePart k H K g)))
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (unipotentPart k H K g))) :=
  (GeneralLinearGroup.commute_ofLinearEquiv_iff _ _).2
    ((commute_semisimplePart_unipotentPart k H K g).map (Comodule.pointsAction M))

/-- The actions of the semisimple and unipotent parts of a point on the scalar extension of a
comodule multiply to the action of the point. -/
theorem ofLinearEquiv_pointsAction_semisimplePart_mul_unipotentPart :
    LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (semisimplePart k H K g)) *
      LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (unipotentPart k H K g)) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g) := by
  rw [← LinearMap.GeneralLinearGroup.ofLinearEquiv_mul, ← map_mul,
    semisimplePart_mul_unipotentPart]

/-- **Jordan decomposition on an arbitrary comodule.** Let `g` be a point of an affine group over
a perfect extension field and let `M` be a comodule, not necessarily finite-dimensional. A
commuting factorization of the action of `g` on `K ⊗[k] M` into a semisimple and a locally
unipotent automorphism consists of the actions of the semisimple and unipotent parts of `g`.
For the regular comodule this is the Jordan decomposition in the regular representation. -/
theorem isSemisimple_locallyUnipotent_unique {s u : GeneralLinearGroup K (K ⊗[k] M)}
    (hs : GeneralLinearGroup.IsSemisimple s)
    (hu : ∀ z, ∃ n : ℕ, (((u : Module.End K (K ⊗[k] M)) - 1) ^ n) z = 0) (hc : Commute s u)
    (h : s * u = LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) :
    s = LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (semisimplePart k H K g)) ∧
      u = LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (unipotentPart k H K g)) :=
  GeneralLinearGroup.isSemisimple_locallyUnipotent_unique hs hu hc
    (isSemisimple_ofLinearEquiv_pointsAction_semisimplePart k H K g M)
    (exists_pow_pointsAction_unipotentPart_sub_one_apply_eq_zero k H K g M)
    (commute_ofLinearEquiv_pointsAction_semisimplePart_unipotentPart k H K g M)
    (h.trans (ofLinearEquiv_pointsAction_semisimplePart_mul_unipotentPart k H K g M).symm)

/-- **Compatibility with finite-dimensional stable subspaces.** Let `gW` be the automorphism
induced by a point `g` on a finite-dimensional stable subspace `W` of the scalar extension of a
comodule. Then the semisimple part of `gW` is induced by the semisimple part of `g`. -/
theorem coe_semisimplePart_apply_eq_endOfPoint {W : Submodule K (K ⊗[k] M)}
    [FiniteDimensional K W] (gW : GeneralLinearGroup K W)
    (hgW : ∀ w : W, ((gW : Module.End K W) w : K ⊗[k] M) = Comodule.endOfPoint M g.ofConv w)
    (w : W) :
    ((GeneralLinearGroup.semisimplePart (K := K) (V := W) gW : Module.End K W) w : K ⊗[k] M) =
      Comodule.endOfPoint M (semisimplePart k H K g).ofConv w := by
  rw [GeneralLinearGroup.coe_semisimplePart_apply_of_eq_mul
    (isSemisimple_ofLinearEquiv_pointsAction_semisimplePart k H K g M)
    (exists_pow_pointsAction_unipotentPart_sub_one_apply_eq_zero k H K g M)
    (commute_ofLinearEquiv_pointsAction_semisimplePart_unipotentPart k H K g M) gW
    (fun w ↦ by
      rw [hgW, ofLinearEquiv_pointsAction_semisimplePart_mul_unipotentPart,
        LinearMap.GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]) w,
    LinearMap.GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]

/-- **Compatibility with finite-dimensional stable subspaces.** Let `gW` be the automorphism
induced by a point `g` on a finite-dimensional stable subspace `W` of the scalar extension of a
comodule. Then the unipotent part of `gW` is induced by the unipotent part of `g`. -/
theorem coe_unipotentPart_apply_eq_endOfPoint {W : Submodule K (K ⊗[k] M)}
    [FiniteDimensional K W] (gW : GeneralLinearGroup K W)
    (hgW : ∀ w : W, ((gW : Module.End K W) w : K ⊗[k] M) = Comodule.endOfPoint M g.ofConv w)
    (w : W) :
    ((GeneralLinearGroup.unipotentPart (K := K) (V := W) gW : Module.End K W) w : K ⊗[k] M) =
      Comodule.endOfPoint M (unipotentPart k H K g).ofConv w := by
  rw [GeneralLinearGroup.coe_unipotentPart_apply_of_eq_mul
    (isSemisimple_ofLinearEquiv_pointsAction_semisimplePart k H K g M)
    (exists_pow_pointsAction_unipotentPart_sub_one_apply_eq_zero k H K g M)
    (commute_ofLinearEquiv_pointsAction_semisimplePart_unipotentPart k H K g M) gW
    (fun w ↦ by
      rw [hgW, ofLinearEquiv_pointsAction_semisimplePart_mul_unipotentPart,
        LinearMap.GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]) w,
    LinearMap.GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]

end Point

end TauCeti.HopfAlgebra
