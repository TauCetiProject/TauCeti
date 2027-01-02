/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Units
import TauCeti.FieldTheory.IsAlgClosed.Cardinal

/-!
# Base change of pointed curves

An injective homomorphism of rings `f : R → S` sends a Weierstrass curve `W` over `R` with a marked
point `P` to `(W.map f, f(P))`. This is `TauCeti.PointedWeierstrassCurve.map`.

A homomorphism of fields `φ : F → K` sends an elliptic curve `(E, P)` over `F` with a point of exact
order `N` to `(E_K, φ(P))`, which is of the same kind
(`TauCeti.PointedWeierstrassCurve.mk_mapAlong_mem_exactOrder_iff`). This file defines the resulting
map `TauCeti.PointedWeierstrassCurve.mapExactOrder`. It is functorial in `φ`, injective, and
commutes with changes of variables and with the action of the units modulo `N` on the marked point.

An elliptic curve with a point is given by finitely many elements of the field. So over an
algebraically closed field it comes from a countable algebraically closed subfield
(`TauCeti.PointedWeierstrassCurve.exists_countable_isAlgClosed_mapExactOrder_eq`). In characteristic
zero such a subfield embeds into `ℂ`, which transfers statements over `ℂ` to all algebraically
closed fields of characteristic zero.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.PointedWeierstrassCurve

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)

/-- **Base change of a pointed curve** `(W, P)` along an injective homomorphism `f` of rings: the
curve `W.map f`, marked by the image of `P`. It is an abbreviation because the types of points and
of subgroups of the base change depend on its curve, which has to be recognized as `W.map f`. -/
abbrev map (X : PointedWeierstrassCurve R) : PointedWeierstrassCurve S :=
  ⟨X.curve.map f, X.point.mapAlong f hf⟩

/-- The base change of the pair `(W, P)`. This is not a `simp` lemma, because every pointed curve is
such a pair by definition, and it would unfold every base change. -/
theorem map_mk (W : WeierstrassCurve R) (P : W.toAffine.Point) :
    map f hf ⟨W, P⟩ = ⟨W.map f, P.mapAlong f hf⟩ :=
  (rfl)

@[simp]
theorem map_curve (X : PointedWeierstrassCurve R) : (X.map f hf).curve = X.curve.map f :=
  (rfl)

/-- The marked point of the base change is the image of the marked point. -/
theorem map_point (X : PointedWeierstrassCurve R) :
    (X.map f hf).point = X.point.mapAlong f hf :=
  (rfl)

/-- The base change of a pointed elliptic curve is a pointed elliptic curve. -/
instance isElliptic_curve_map (X : PointedWeierstrassCurve R) [X.curve.IsElliptic] :
    (X.map f hf).curve.IsElliptic :=
  inferInstanceAs (X.curve.map f).IsElliptic

/-- Base change along the identity is the identity. -/
@[simp]
theorem map_id (X : PointedWeierstrassCurve R) : X.map (RingHom.id R) (fun _ _ h ↦ h) = X :=
  ext_cast X.curve.map_id ((cast_eq _ _).trans X.point.mapAlong_id)

/-- Base change is functorial in the ring homomorphism. -/
@[simp]
theorem map_map {T : Type*} [CommRing T] (g : S →+* T) (hg : Function.Injective g)
    (X : PointedWeierstrassCurve R) :
    (X.map f hf).map g hg = X.map (g.comp f) (hg.comp hf) :=
  ext_cast (X.curve.map_map f g) ((cast_eq _ _).trans (X.point.mapAlong_mapAlong f hf g hg))

/-- Base change of pointed curves along an injective homomorphism is injective. -/
theorem map_injective : Function.Injective (map f hf) := by
  rintro ⟨W, P⟩ ⟨W', P'⟩ h
  rw [map_mk, map_mk] at h
  obtain rfl : W = W' := WeierstrassCurve.map_injective hf (congrArg curve h)
  exact mk_inj.mpr (Point.mapAlong_injective f hf (mk_inj.mp h))

/-- Base change of pointed curves commutes with changes of variables. -/
theorem map_variableChange (C : VariableChange R) (X : PointedWeierstrassCurve R) :
    (C • X).map f hf = C.map f • X.map f hf := by
  obtain ⟨W, P⟩ := X
  obtain ⟨Q, rfl⟩ := (Point.equivVariableChange W C).surjective P
  rw [smul_mk, Equiv.symm_apply_apply, map_mk, map_mk]
  symm
  rcases Q with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, Point.equivVariableChange_zero, Point.mapAlong_zero,
      Point.mapAlong_zero, smul_mk, (Equiv.symm_apply_eq _).mpr
        (Point.equivVariableChange_zero (W.map f) (C.map f)).symm]
    exact ext_cast (W.map_variableChange C f) (Point.cast_zero (W.map_variableChange C f))
  · simp only [Point.equivVariableChange_some, Point.mapAlong_some]
    exact (smul_mk_some_eq_mk_some_iff _ _ _).mpr
      ⟨W.map_variableChange C f, by simp, by simp⟩

end CommRing

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (φ : F →+* K) {N : ℕ}

/-- **Base change of an elliptic curve with a point of exact order `N`** along a homomorphism of
fields `φ : F → K`. The body is exposed because the types of points of the base change depend on its
curve, which is `E_K` by definition. -/
@[expose]
def mapExactOrder (X : exactOrder F N) : exactOrder K N :=
  ⟨X.val.map φ φ.injective, (mk_mapAlong_mem_exactOrder_iff φ φ.injective).mpr X.property⟩

/-- The pointed curve underlying the base change of `(E, P)` is the base change of `(E, P)`. -/
@[simp]
theorem val_mapExactOrder (X : exactOrder F N) :
    (mapExactOrder φ X : PointedWeierstrassCurve K) = X.val.map φ φ.injective :=
  (rfl)

/-- Base change along the identity is the identity. -/
@[simp]
theorem mapExactOrder_id (X : exactOrder F N) : mapExactOrder (RingHom.id F) X = X :=
  Subtype.ext ((val_mapExactOrder _ X).trans X.val.map_id)

/-- Base change is functorial in the homomorphism of fields. -/
@[simp]
theorem mapExactOrder_mapExactOrder {L : Type*} [Field L] [DecidableEq L] (ψ : K →+* L)
    (X : exactOrder F N) :
    mapExactOrder ψ (mapExactOrder φ X) = mapExactOrder (ψ.comp φ) X :=
  Subtype.ext (X.val.map_map φ φ.injective ψ ψ.injective)

/-- Base change along a homomorphism of fields is injective. -/
theorem mapExactOrder_injective : Function.Injective (mapExactOrder (N := N) φ) := fun _ _ h ↦
  Subtype.ext (map_injective φ φ.injective (congrArg Subtype.val h))

/-- Base change commutes with changes of variables. -/
theorem mapExactOrder_variableChange (C : VariableChange F) (X : exactOrder F N) :
    mapExactOrder φ (C • X) = C.map φ • mapExactOrder φ X :=
  Subtype.ext <| by
    rw [val_mapExactOrder, SubMulAction.val_smul, SubMulAction.val_smul, val_mapExactOrder,
      map_variableChange]

/-- Base change commutes with multiplying the marked point by a unit modulo `N`. -/
@[simp]
theorem mapExactOrder_units_smul (d : (ZMod N)ˣ) (X : exactOrder F N) :
    mapExactOrder φ (d • X) = d • mapExactOrder φ X := by
  refine Subtype.ext ?_
  rw [val_units_smul, val_mapExactOrder]
  exact mk_inj.mpr (Point.mapAlong_zsmul φ φ.injective _ _)

/-- **Spreading out.** An elliptic curve with a point of exact order `N` over an algebraically
closed field `L` is defined over a countable algebraically closed subfield of `L`. -/
theorem exists_countable_isAlgClosed_mapExactOrder_eq {L : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] (X : exactOrder L N) :
    ∃ (E : Subfield L) (_ : Countable E) (_ : IsAlgClosed E) (X₀ : exactOrder E N),
      mapExactOrder E.subtype X₀ = X := by
  obtain ⟨⟨W, P⟩, hX⟩ := X
  let S : Set L := {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, P.xCoord, P.yCoord}
  obtain ⟨E, hS, _, hE⟩ := exists_isAlgClosed_subfield_cardinalMk_le L S
  rw [max_eq_right (Set.toFinite S).countable.le_aleph0] at hE
  let W₀ : WeierstrassCurve E := ⟨⟨W.a₁, hS (by simp [S])⟩, ⟨W.a₂, hS (by simp [S])⟩,
    ⟨W.a₃, hS (by simp [S])⟩, ⟨W.a₄, hS (by simp [S])⟩, ⟨W.a₆, hS (by simp [S])⟩⟩
  have hP : ∃ P₀ : W₀.toAffine.Point, P₀.mapAlong E.subtype E.subtype.injective = P := by
    cases P with
    | zero => exact ⟨0, Point.mapAlong_zero _ _⟩
    | some x y h =>
      exact ⟨.some ⟨x, hS (by simp [S])⟩ ⟨y, hS (by simp [S])⟩
        ((Affine.map_nonsingular W₀.toAffine E.subtype.injective _ _).mp h),
        Point.mapAlong_some _ _ _⟩
  obtain ⟨P₀, hP₀⟩ := hP
  exact ⟨E, Cardinal.mk_le_aleph0_iff.mp hE, inferInstance, ⟨⟨W₀, P₀⟩,
    (mk_mapAlong_mem_exactOrder_iff E.subtype E.subtype.injective).mp (hP₀.symm ▸ hX)⟩,
    Subtype.ext (mk_inj.mpr hP₀)⟩

end TauCeti.PointedWeierstrassCurve

end
