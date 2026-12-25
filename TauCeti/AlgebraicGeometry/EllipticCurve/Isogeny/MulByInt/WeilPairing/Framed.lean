/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Framed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Marking

/-!
# Framed Weierstrass curves of prescribed Weil pairing

Changes of variables preserve the Weil pairing
(`WeierstrassCurve.VariableChange.weilPairing_smul`). Hence the elliptic curves with an ordered
pair `(P, Q)` of `N`-torsion points of prescribed Weil pairing `ζ` form a sub-action of the framed
Weierstrass curves (`TauCeti.FramedWeierstrassCurve.weilPairingEq`). For a primitive `N`-th root
of unity `ζ`, such a pair is a full level-`N` structure of Weil pairing `ζ`, so the orbits are the
points of the moduli problem `Y(N, ζ)`. The second point then has exact order `N`
(`TauCeti.FramedWeierstrassCurve.addOrderOf_snd_of_mem_weilPairingEq`), and retaining it is an
equivariant map to the marked curves of `Γ₁(N)` (`TauCeti.FramedWeierstrassCurve.sndExactOrder`).

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.
-/

public section

open TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.FramedWeierstrassCurve

variable (F : Type*) [Field F] [DecidableEq F] [IsSepClosed F] (N : ℕ) [NeZero N]
  (hN : (N : F) ≠ 0) (ζ : F)

/-- The **elliptic curves over `F` with an ordered pair `(P, Q)` of `N`-torsion points of Weil
pairing `ζ`**, as a sub-action of the framed Weierstrass curves. For a primitive `N`-th root of
unity `ζ`, such a pair is a basis of `E[N]`, and the orbits under changes of variables are the
isomorphism classes of elliptic curves with a full level-`N` structure of Weil pairing `ζ`. -/
def weilPairingEq : SubMulAction (VariableChange F) (FramedWeierstrassCurve F) where
  carrier := {X | ∃ (_ : X.curve.IsElliptic) (hP : (N : ℤ) • X.fst = 0)
    (hQ : (N : ℤ) • X.snd = 0), (((weilPairing X.curve N hN
      ⟨X.fst, (Submodule.mem_torsionBy_iff _ _).mpr hP⟩
      ⟨X.snd, (Submodule.mem_torsionBy_iff _ _).mpr hQ⟩).toMul : Fˣ) : F) = ζ}
  smul_mem' C X := by
    rintro ⟨_, hP, hQ, hζ⟩
    have hC (P : X.curve.toAffine.Point) :
        (Point.addEquivVariableChange X.curve C).symm P =
          (Point.equivVariableChange X.curve C).symm P :=
      congrFun (Point.coe_addEquivVariableChange_symm X.curve C) P
    refine ⟨inferInstanceAs (C • X.curve).IsElliptic, ?_, ?_, ?_⟩
    · rw [smul_fst, ← hC, ← map_zsmul, hP, map_zero]
    · rw [smul_snd, ← hC, ← map_zsmul, hQ, map_zero]
    · rw [← hζ]
      exact congrArg (fun e : Additive (rootsOfUnity N F) ↦ ((e.toMul : Fˣ) : F))
        (VariableChange.weilPairing_smul C N hN
          (S' := ⟨(C • X).fst, _⟩) (T' := ⟨(C • X).snd, _⟩) (hC X.fst) (hC X.snd))

variable {F N hN ζ}

/-- A framed curve lies in `TauCeti.FramedWeierstrassCurve.weilPairingEq` when its curve is
elliptic, both points are `N`-torsion, and their Weil pairing is `ζ`. -/
theorem mem_weilPairingEq_iff (X : FramedWeierstrassCurve F) :
    X ∈ weilPairingEq F N hN ζ ↔ ∃ (_ : X.curve.IsElliptic) (hP : (N : ℤ) • X.fst = 0)
      (hQ : (N : ℤ) • X.snd = 0), (((weilPairing X.curve N hN
        ⟨X.fst, (Submodule.mem_torsionBy_iff _ _).mpr hP⟩
        ⟨X.snd, (Submodule.mem_torsionBy_iff _ _).mpr hQ⟩).toMul : Fˣ) : F) = ζ :=
  Iff.rfl

/-- An elliptic curve `W` with a pair `(S, T)` of `N`-torsion points lies in
`TauCeti.FramedWeierstrassCurve.weilPairingEq` exactly when `e_N(S, T) = ζ`. -/
@[simp]
theorem mk_mem_weilPairingEq_iff {W : WeierstrassCurve F} [W.IsElliptic]
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    (⟨W, S, T⟩ : FramedWeierstrassCurve F) ∈ weilPairingEq F N hN ζ ↔
      (((weilPairing W N hN S T).toMul : Fˣ) : F) = ζ :=
  ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨inferInstance,
    (Submodule.mem_torsionBy_iff _ _).mp S.property,
    (Submodule.mem_torsionBy_iff _ _).mp T.property, h⟩⟩

/-- If the Weil pairing of a frame `(P, Q)` of `N`-torsion points is a primitive `N`-th root of
unity, then `Q` has exact order `N`. -/
theorem addOrderOf_snd_of_mem_weilPairingEq (hζ : IsPrimitiveRoot ζ N)
    {X : FramedWeierstrassCurve F} (hX : X ∈ weilPairingEq F N hN ζ) : addOrderOf X.snd = N := by
  obtain ⟨_, _, _, hX⟩ := (mem_weilPairingEq_iff X).mp hX
  -- `AddSubgroup.addOrderOf_mk` needs an additive subgroup: `AddSubgroup.torsionBy` is the one
  -- underlying the `Submodule.torsionBy ℤ` on which the Weil pairing is defined.
  exact (AddSubgroup.addOrderOf_mk (H := AddSubgroup.torsionBy _ (N : ℤ)) _ _).symm.trans
    (IsPrimitiveRoot.addOrderOf_right_of_weilPairing (hX ▸ hζ))

/-- **Retaining the second point**: for a primitive `N`-th root of unity `ζ`, sending an elliptic
curve with a frame `(P, Q)` of Weil pairing `ζ` to the curve marked by `Q`, a point of exact
order `N`. -/
def sndExactOrder (hζ : IsPrimitiveRoot ζ N) :
    weilPairingEq F N hN ζ →[VariableChange F] PointedWeierstrassCurve.exactOrder F N where
  toFun X := ⟨X.val.toPointedSnd, by
    rw [toPointedSnd_def, PointedWeierstrassCurve.mem_exactOrder_iff]
    exact ⟨((mem_weilPairingEq_iff X.val).mp X.property).1,
      addOrderOf_snd_of_mem_weilPairingEq hζ X.property⟩⟩
  map_smul' C X := Subtype.ext (toPointedSnd_smul C X.val)

@[simp]
theorem val_sndExactOrder_apply (hζ : IsPrimitiveRoot ζ N) (X : weilPairingEq F N hN ζ) :
    (sndExactOrder hζ X : PointedWeierstrassCurve F) = X.val.toPointedSnd :=
  (rfl)

end TauCeti.FramedWeierstrassCurve
