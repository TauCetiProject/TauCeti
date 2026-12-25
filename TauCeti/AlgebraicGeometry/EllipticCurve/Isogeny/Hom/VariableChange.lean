/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Framed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic

/-!
# The point map of a change of Weierstrass variables

The point map of the degree-one isogeny associated to a change of variables agrees with
the coordinate formula. This allows isogeny functoriality, in particular that of the
Weil pairing, to be used with explicit isomorphisms of Weierstrass models.

The direction matters here. For `C • W = W'` the isogeny goes from `W` to `W'`, whereas
`WeierstrassCurve.Affine.Point.addEquivVariableChange W C` goes from `C • W` to `W`.

Consequently an isomorphism of pointed Weierstrass curves is realised by an isogeny of degree one
carrying one marked point to the other
(`TauCeti.PointedWeierstrassCurve.exists_degree_eq_one_and_pointMap_eq_of_smul_eq`).

Since this isogeny has degree one, a change of variables preserves the Weil pairing
(`WeierstrassCurve.VariableChange.weilPairing_smul`). Hence the elliptic curves with an ordered
pair `(P, Q)` of `N`-torsion points of prescribed Weil pairing `ζ` form a sub-action of the framed
Weierstrass curves (`TauCeti.FramedWeierstrassCurve.weilPairingEq`). For a primitive `N`-th root
of unity `ζ`, such a pair is a full level-`N` structure of Weil pairing `ζ`, so the orbits are the
points of the moduli problem `Y(N, ζ)`. The second point then has exact order `N`
(`TauCeti.FramedWeierstrassCurve.addOrderOf_snd_of_mem_weilPairingEq`), and retaining it is an
equivariant map to the marked curves of `Γ₁(N)` (`TauCeti.FramedWeierstrassCurve.sndExactOrder`).

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, III.4 and III.8.
-/

public section

open TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace WeierstrassCurve.VariableChange

variable {F : Type*} [Field F] [DecidableEq F] {W W' : WeierstrassCurve F}

/-- A change of variables acts on points by the inverse coordinate substitution, with
the resulting point transported along the equality of target models. -/
@[simp]
theorem pointMap_ofIsogeny_variableChangeIsogeny [W.IsElliptic]
    (C : VariableChange F) (h : C • W = W') (P : W.toAffine.Point) :
    letI : W'.IsElliptic := h ▸ (inferInstance : (C • W).IsElliptic)
    (Hom.ofIsogeny (variableChangeIsogeny C h)).pointMap P =
      AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h
        ((Point.addEquivVariableChange W C).symm P) := by
  subst W'
  have hP : (W.pointEquivVariableChange F C).symm (Point.equivBaseChangeSelf W P) =
      Point.equivBaseChangeSelf (C • W) ((Point.addEquivVariableChange W C).symm P) := by
    rcases P with _ | ⟨x, y, hxy⟩
    · simp only [← Point.zero_def, map_zero]
    · simp [VariableChange.baseChange]
  -- Translate the two valuations to infinity, where an isogeny preserves the place.
  have he := translation_comp_fieldPullback_variableChangeIsogeny C
    (Point.equivBaseChangeSelf W P)
  rw [hP] at he
  refine Hom.pointMap_ofIsogeny_of_isEquiv _ (Valuation.isEquiv_iff_val_lt_one.mpr ?_)
  intro g
  have hg := AlgHom.congr_fun he g
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hg
  rw [AddEquiv.cast_apply, cast_eq]
  rw [Valuation.comap_apply, AlgHom.coe_toRingHom, ← Point.infinityPlace_translation, hg,
    ← Point.infinityPlace_translation]
  exact Valuation.isEquiv_iff_val_lt_one.mp
    (variableChangeIsogeny C (W₁ := W) rfl).isEquiv_comap_infinityPlace

/-- **Changes of variables preserve the Weil pairing**: if `S'` and `T'` are the `N`-torsion
points of `C • W` that the change of variables `C` carries to `S` and `T`, then
`e_N(S', T') = e_N(S, T)`. This is functoriality of the Weil pairing for the degree-one isogeny
`W → C • W` (Silverman III.8.2). -/
theorem weilPairing_smul [IsSepClosed F] [W.IsElliptic]
    (C : VariableChange F) (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    {S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    {S' T' : Submodule.torsionBy ℤ (C • W).toAffine.Point (N : ℤ)}
    (hS : (Point.addEquivVariableChange W C).symm S = S')
    (hT : (Point.addEquivVariableChange W C).symm T = T') :
    weilPairing (C • W) N hN S' T' = weilPairing W N hN S T := by
  have h (P : W.toAffine.Point) :
      (Hom.ofIsogeny (variableChangeIsogeny C (W₂ := (C • W).toAffine) rfl)).pointMap P =
        (Point.addEquivVariableChange W C).symm P := by
    rw [pointMap_ofIsogeny_variableChangeIsogeny, AddEquiv.cast_apply, cast_eq]
  simpa only [degree_variableChangeIsogeny, one_smul] using
    (variableChangeIsogeny C rfl).weilPairing_eq_degree_nsmul_weilPairing N hN
      ((h S).trans hS) ((h T).trans hT)

end WeierstrassCurve.VariableChange

namespace TauCeti.PointedWeierstrassCurve

/-- If a change of variables carries the pointed elliptic curve `(V, Q)` to `(W, P)`, then there is
an isogeny `V → W` of degree one sending `Q` to `P`. -/
theorem exists_degree_eq_one_and_pointMap_eq_of_smul_eq {F : Type*} [Field F] [DecidableEq F]
    {V W : WeierstrassCurve F} [V.IsElliptic] [W.IsElliptic] {Q : V.toAffine.Point}
    {P : W.toAffine.Point} {C : VariableChange F}
    (h : C • (⟨V, Q⟩ : PointedWeierstrassCurve F) = ⟨W, P⟩) :
    ∃ α : Isogeny V.toAffine W.toAffine, α.degree = 1 ∧ (Hom.ofIsogeny α).pointMap Q = P := by
  rw [smul_mk] at h
  obtain ⟨rfl, h⟩ := mk.inj h
  refine ⟨variableChangeIsogeny C rfl, degree_variableChangeIsogeny C rfl, ?_⟩
  rw [VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, ← eq_of_heq h,
    AddEquiv.cast_apply, cast_eq]
  exact congrFun (Point.coe_addEquivVariableChange_symm V C) Q

end TauCeti.PointedWeierstrassCurve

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
unity, then `Q` has exact order `N`: the order of `e_N(P, Q)` divides that of `Q`, which divides
`N`. -/
theorem addOrderOf_snd_of_mem_weilPairingEq (hζ : IsPrimitiveRoot ζ N)
    {X : FramedWeierstrassCurve F} (hX : X ∈ weilPairingEq F N hN ζ) : addOrderOf X.snd = N := by
  obtain ⟨_, hP, hQ, hX⟩ := (mem_weilPairingEq_iff X).mp hX
  set S : Submodule.torsionBy ℤ X.curve.toAffine.Point (N : ℤ) :=
    ⟨X.fst, (Submodule.mem_torsionBy_iff _ _).mpr hP⟩
  set T : Submodule.torsionBy ℤ X.curve.toAffine.Point (N : ℤ) :=
    ⟨X.snd, (Submodule.mem_torsionBy_iff _ _).mpr hQ⟩
  have hN' : addOrderOf (weilPairing X.curve N hN S T) = N := by
    rw [← ofMul_toMul (weilPairing X.curve N hN S T), addOrderOf_ofMul_eq_orderOf,
      ← (IsPrimitiveRoot.coe_submonoidClass_iff.mp
        (IsPrimitiveRoot.coe_units_iff.mp (hX ▸ hζ))).eq_orderOf]
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (by rwa [← natCast_zsmul])) ?_
  calc N = addOrderOf (weilPairing X.curve N hN S T) := hN'.symm
    _ ∣ addOrderOf T := addOrderOf_map_dvd (weilPairing X.curve N hN S) T
    _ = addOrderOf X.snd :=
      (addOrderOf_injective (Submodule.subtype _).toAddMonoidHom Subtype.val_injective T).symm

/-- **Retaining the second point**: for a primitive `N`-th root of unity `ζ`, sending an elliptic
curve with a frame `(P, Q)` of Weil pairing `ζ` to the curve marked by `Q`, a point of exact
order `N`. -/
def sndExactOrder (hζ : IsPrimitiveRoot ζ N) :
    weilPairingEq F N hN ζ →[VariableChange F] PointedWeierstrassCurve.exactOrder F N where
  toFun X := ⟨X.val.toPointedSnd, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr
    ⟨((mem_weilPairingEq_iff X.val).mp X.property).1,
      addOrderOf_snd_of_mem_weilPairingEq hζ X.property⟩⟩
  map_smul' C X := Subtype.ext (toPointedSnd_smul C X.val)

@[simp]
theorem val_sndExactOrder_apply (hζ : IsPrimitiveRoot ζ N) (X : weilPairingEq F N hN ζ) :
    (sndExactOrder hζ X : PointedWeierstrassCurve F) = X.val.toPointedSnd :=
  (rfl)

end TauCeti.FramedWeierstrassCurve
