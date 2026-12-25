/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import Mathlib.LinearAlgebra.Basis.Fin
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The finite-level torsion structure of an elliptic curve

Over a separably closed field, the `N`-torsion of an elliptic curve is a product of two cyclic
groups of order `N`, provided that `N` is invertible in the field. This identifies the finite
torsion available for studying isogenies and the Weil pairing. Upgrading this along the canonical
`ZMod N`-module structure on `E[N]`, the `N`-torsion has a basis of two points over `ZMod N`.

## Main definitions

* `TauCeti.Isogeny.pointTorsionModule`: the canonical `ZMod N`-module structure on `N`-torsion
  points.

## Main results

* `WeierstrassCurve.torsion_addEquiv_prod`: `E[N] ≃+ ZMod N × ZMod N`.
* `WeierstrassCurve.nonempty_basis_torsionBy`: `E[N]` has a basis of two points over `ZMod N`.
* `WeierstrassCurve.finrank_torsionBy`: for `N ≠ 1`, `E[N]` has rank two over `ZMod N`.
* `WeierstrassCurve.moduleFree_torsionBy`, `WeierstrassCurve.moduleFinite_torsionBy`: `E[N]` is
  a finite free `ZMod N`-module, as instances.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.4(b).
-/

public section

namespace TauCeti.Isogeny

/-- **The canonical `ZMod N`-module structure on the `N`-torsion points** of a Weierstrass curve.
Mathlib supplies it only as the opt-in definition `AddSubgroup.torsionBy.zmodModule`; it is a
global instance here, restricted to curve points, so that consumers of the torsion (bases,
`LinearMap.toMatrix`, `Module.finrank`, and the action `Hom.torsionLinearMap` of morphisms)
synthesize it. -/
noncomputable instance pointTorsionModule {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (N : ℕ) :
    Module (ZMod N) (AddSubgroup.torsionBy W.Point (N : ℤ)) :=
  AddSubgroup.torsionBy.zmodModule

end TauCeti.Isogeny

namespace WeierstrassCurve

variable {K : Type*} [Field K] [IsSepClosed K]

open scoped Classical in
/-- **`E[N] ≃+ (ℤ/N)²`** over a separably closed field in which `N` is invertible.

The equivalence is noncanonical, so the result asserts its existence. -/
theorem torsion_addEquiv_prod (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (hN : (N : K) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃+ ZMod N × ZMod N) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by simp [h])
  have hcard (d : ℕ) (hd : d ∣ N) :
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point (d : ℤ)) = d ^ 2 := by
    simpa only [Int.natAbs_natCast] using W.natCard_torsionBy (n := (d : ℤ)) (by
      exact_mod_cast ne_zero_of_dvd_ne_zero hN (Nat.cast_dvd_cast hd))
  obtain ⟨e⟩ := (TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff hN0).mpr hcard
  exact ⟨e.trans (LinearEquiv.finTwoArrow ℕ (ZMod N)).toAddEquiv⟩

/-- **`E[N]` has a basis of two points over `ZMod N`**, over a separably closed field in which `N`
is invertible. It identifies `E[N]` with the rank-two free module `ZMod N × ZMod N`, so that the
action of an endomorphism on `E[N]` is a `2 × 2` matrix over `ZMod N` and has a determinant and
trace. The basis is noncanonical, so the result asserts its existence. -/
theorem nonempty_basis_torsionBy [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (hN : (N : K) ≠ 0) :
    Nonempty (Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ))) := by
  -- `torsion_addEquiv_prod` is stated for the classical decidable-equality instance
  obtain ⟨e⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃+ ZMod N × ZMod N) := by
    convert W.torsion_addEquiv_prod N hN
  exact ⟨(Module.Basis.finTwoProd (ZMod N)).map
    ({ e with map_smul' := ZMod.map_smul e } :
      AddSubgroup.torsionBy W.toAffine.Point (N : ℤ) ≃ₗ[ZMod N] ZMod N × ZMod N).symm⟩

/-- **`E[N]` is a free `ZMod N`-module** over a separably closed field in which `N` is invertible,
by `WeierstrassCurve.nonempty_basis_torsionBy`. -/
instance moduleFree_torsionBy [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    [NeZero (N : K)] : Module.Free (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :=
  .of_basis (W.nonempty_basis_torsionBy N (NeZero.ne _)).some

/-- **`E[N]` has rank two over `ZMod N`**, over a separably closed field in which `N` is
invertible. The hypothesis `N ≠ 1` excludes the zero ring `ZMod 1`, over which every module has
rank zero. -/
theorem finrank_torsionBy [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ}
    (hN1 : N ≠ 1) (hN : (N : K) ≠ 0) :
    Module.finrank (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) = 2 := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN1
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy N hN
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- **`E[N]` is a finite `ZMod N`-module** over any field in which `N` is nonzero, since it is a
finite group (`WeierstrassCurve.finite_torsionBy`). -/
instance moduleFinite_torsionBy {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (N : ℕ) [NeZero (N : F)] :
    Module.Finite (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :=
  have : Finite (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :=
    W.finite_torsionBy (Int.natCast_ne_zero.2 (NeZero.of_neZero_natCast F).out)
  .of_finite

end WeierstrassCurve

end
