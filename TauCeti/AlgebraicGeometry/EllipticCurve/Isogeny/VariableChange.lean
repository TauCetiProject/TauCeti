/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.TautologicalPoint
-- Proof-only: over a separably closed field, curves with equal `j`-invariants are isomorphic.
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
-- Proof-only: a degree-one isogeny has an inverse, and pullbacks give `x` a pole at infinity.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
-- Proof-only: integral closedness of the coordinate ring of an elliptic curve.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
-- Proof-only: the functions of pole order at most three on the affine curve.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.PoleOrder
-- Proof-only: the equation satisfied by the images of the coordinate functions.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
-- Proof-only: triviality on `F` of a valuation restricted along a pullback.
import TauCeti.RingTheory.Valuation.IsTrivialOn
-- Proof-only: a unit of the endomorphism monoid has degree one.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units

/-!
# Isomorphisms of elliptic curves are changes of variables

A change of variables `C = (u, r, s, t)` carries a Weierstrass curve `W₁` to `W₂ = C • W₁`, and
the substitution `x₁ = u²x₂ + r`, `y₁ = u³y₂ + u²sx₂ + t` identifies their coordinate rings
(`WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv`). Read contravariantly, this is a
coordinate pullback `R(W₂) → K(W₁)`, and it maps the point at infinity to the point at infinity
because every function on `W₁` is already a pullback. So a change of variables is an isogeny
`W₁ ⟶ W₂` of degree one, and changes of variables compose as their isogenies do. It pulls the
invariant differential of `W₂` back to `u` times that of `W₁`.

Conversely, between elliptic curves every isogeny of degree one comes from a change of variables
(Silverman III.3.1(b)). Such an isogeny `φ` has an inverse, and both pull coordinate rings back
into coordinate rings, the coordinate rings being integrally closed. Comparing pole orders at
infinity in both directions, `φ` pulls `x₂` back to a function of pole order two and `y₂` to one
of pole order at most three. On the affine curve those are `αx₁ + β` with `α ≠ 0` and
`γy₁ + δx₁ + ε` (`WeierstrassCurve.Affine.exists_eq_of_val_lt_val_mk_Y` and
`WeierstrassCurve.Affine.exists_eq_of_val_le_val_mk_Y`), and a substitution of that shape
satisfying the equation of `W₂` is a change of variables
(`WeierstrassCurve.Affine.CoordinateRing.exists_variableChange_of_equation`).

For a curve `W` the changes of variables fixing `W` form `W.autGroup`, the stabiliser of `W` in
`VariableChange F`. Their isogenies are automorphisms of `W` fixing the point at infinity, units
of the endomorphism monoid `Hom W W`, and for an elliptic curve every such unit arises from exactly
one of them: `W.autGroup ≃* (Hom W W)ˣ`.

## Main definitions

* `TauCeti.Isogeny.variableChangeIsogeny`: the isogeny `W₁ ⟶ W₂` of a change of variables `C`
  with `C • W₁ = W₂`.
* `TauCeti.Isogeny.Hom.autGroupToUnits`: the homomorphism `W.autGroup →* (Hom W W)ˣ`.
* `TauCeti.Isogeny.Hom.autGroupEquivUnits`: for an elliptic curve, the isomorphism
  `W.autGroup ≃* (Hom W W)ˣ`.

## Main results

* `TauCeti.Isogeny.variableChangeIsogeny_comp`, `TauCeti.Isogeny.variableChangeIsogeny_one`,
  `TauCeti.Isogeny.variableChangeIsogeny_inv_comp` and
  `TauCeti.Isogeny.variableChangeIsogeny_comp_inv`: the isogenies of changes of variables compose
  as the changes of variables multiply, with inverses given by `C⁻¹`.
* `TauCeti.Isogeny.variableChangeIsogeny_map`: base change commutes with `variableChangeIsogeny`.
* `TauCeti.Isogeny.degree_variableChangeIsogeny`: they have degree one.
* `TauCeti.Isogeny.tautologicalPoint_variableChangePullback`: the tautological point of a change of
  variables is the generic point moved by `WeierstrassCurve.pointEquivVariableChange`.
* `TauCeti.Isogeny.variableChangeIsogeny_inj`: a change of variables is determined by its isogeny.
* `TauCeti.Isogeny.variableChangeIsogeny_negVariableChange`: the change of variables `[-1]` gives
  the negation isogeny.
* `TauCeti.Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential` and
  `TauCeti.Isogeny.pullbackDifferential_variableChangeIsogeny_comp_eq_smul`: a change of
  variables `C` pulls the invariant differential back to `C.u` times the invariant differential,
  and conjugating an isogeny by `C₁`, `C₂` scales its pullback constant by `C₂.u / C₁.u`.
* `TauCeti.Isogeny.exists_algebraMap_eq_pullback_of_degree_eq_one`: an isogeny of degree one out
  of a curve with integrally closed coordinate ring (for instance an elliptic curve) pulls the
  coordinate ring back into the coordinate ring.
* `TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one`: **an isogeny of degree one
  between elliptic curves is the isogeny of a change of variables.**
* `TauCeti.Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq`: two isogenies out of
  an elliptic curve with the same kernel, each kernel having as many points as the degree, differ
  by a unique change of variables.
* `TauCeti.Isogeny.j_eq_of_degree_eq_one`, `TauCeti.Isogeny.exists_degree_eq_one_iff_j_eq`: an
  isogeny of degree one preserves the `j`-invariant, and over a separably closed field one exists
  exactly when the `j`-invariants agree.
* `TauCeti.Isogeny.j_eq_of_ker_eq`: the targets of two isogenies with the same kernel, each kernel
  having as many points as the degree, have the same `j`-invariant.
* `TauCeti.Isogeny.Hom.autGroupToUnits_injective` and
  `TauCeti.Isogeny.Hom.autGroupToUnits_surjective`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, III.3.1, III.4.12 and
  III.10.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine.CoordinateRing

namespace TauCeti

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F} (C C' : VariableChange F)

namespace Isogeny

/-- The coordinate pullback of a change of variables `C` with `C • W₁ = W₂`: a function on `W₂`
is pulled back along the substitution `x₂ = u⁻²(x₁ - r)`, `y₂ = u⁻³(y₁ - s(x₁ - r) - t)`, the
inverse of the isomorphism of coordinate rings `variableChangeEquiv C h : R(W₁) ≃ R(W₂)`. -/
noncomputable def variableChangePullback (h : C • W₁ = W₂) : CoordinatePullback W₁ W₂ :=
  (IsScalarTower.toAlgHom F W₁.CoordinateRing W₁.FunctionField).comp
    ((variableChangeEquiv C h).symm : W₂.CoordinateRing →ₐ[F] W₁.CoordinateRing)

/-- The pullback of a change of variables is the inverse isomorphism of coordinate rings, read in
the function field. -/
@[simp]
theorem variableChangePullback_apply (h : C • W₁ = W₂) (z : W₂.CoordinateRing) :
    variableChangePullback C h z =
      algebraMap W₁.CoordinateRing W₁.FunctionField ((variableChangeEquiv C h).symm z) :=
  (rfl)

/-- **A change of variables maps the point at infinity to itself**: every function on `W₁` is
already the pullback of a function on `W₂`. -/
theorem mapsInfinity_variableChangePullback (h : C • W₁ = W₂) :
    (variableChangePullback C h).MapsInfinity :=
  CoordinatePullback.mapsInfinity_of_pow _ Nat.one_pos fun z =>
    ⟨variableChangeEquiv C h z, by simp⟩

/-- **The isomorphism `W₁ ⟶ W₂` of a change of variables** `C` with `C • W₁ = W₂`, as an
isogeny. -/
noncomputable def variableChangeIsogeny (h : C • W₁ = W₂) : Isogeny W₁ W₂ where
  pullback := variableChangePullback C h
  mapsInfinity := mapsInfinity_variableChangePullback C h

@[simp]
theorem variableChangeIsogeny_pullback (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).pullback = variableChangePullback C h :=
  (rfl)

open _root_.WeierstrassCurve.Affine in
/-- **The tautological point of a change of variables**: the coordinate pullback of `C` cuts out the
generic point of `W` moved to `C • W` by the inverse of `pointEquivVariableChange`, the point with
coordinates `(u⁻²(x - r), u⁻³(y - s(x - r) - t))`. -/
@[simp]
theorem tautologicalPoint_variableChangePullback [W₁.IsElliptic] :
    (variableChangePullback C (rfl : C • W₁ = C • W₁)).tautologicalPoint =
      (W₁.pointEquivVariableChange W₁.FunctionField C).symm (genericPoint W₁) := by
  have hinv : (C.baseChange W₁.FunctionField)⁻¹ = C⁻¹.baseChange W₁.FunctionField :=
    (map_inv (VariableChange.mapHom (algebraMap F W₁.FunctionField)) C).symm
  rw [← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _), genericPoint_eq_some,
    pointEquivVariableChange_symm_some]
  simp only [Point.some.injEq, CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, variableChangePullback_apply,
    variableChangeEquiv_symm_of_X, variableChangeEquiv_symm_root]
  rw [hinv]
  simp only [VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r,
    VariableChange.map_s, VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass, map_add,
    map_mul, map_pow, ← IsScalarTower.algebraMap_apply, genericX_def, genericY_def,
    CoordinateRing.mk, AdjoinRoot.mk_C, AdjoinRoot.mk_X, and_self]

/-- **The isogenies of changes of variables compose as the changes of variables multiply.** -/
@[simp]
theorem variableChangeIsogeny_comp (h : C • W₁ = W₂) (h' : C' • W₂ = W₃) :
    (variableChangeIsogeny C' h').comp (variableChangeIsogeny C h) =
      variableChangeIsogeny (C' * C) (by rw [mul_smul, h, h']) := by
  refine Isogeny.ext (AlgHom.ext fun z => ?_)
  rw [comp_pullback, AlgHom.comp_apply, variableChangeIsogeny_pullback,
    variableChangePullback_apply, fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, variableChangeIsogeny_pullback, variableChangePullback_apply,
    ← variableChangeEquiv_trans C' C h' h, AlgEquiv.symm_trans_apply]

/-- **The identity change of variables gives the identity isogeny.** -/
@[simp]
theorem variableChangeIsogeny_one (h : (1 : VariableChange F) • W₁ = W₁) :
    variableChangeIsogeny 1 h = id W₁ := by
  refine Isogeny.ext (AlgHom.ext fun z => ?_)
  simp

/-- The isogeny of `C⁻¹` is a left inverse of that of `C`. -/
theorem variableChangeIsogeny_inv_comp (h : C • W₁ = W₂) (h' : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C⁻¹ h').comp (variableChangeIsogeny C h) = id W₁ := by
  rw [variableChangeIsogeny_comp C C⁻¹ h h']
  convert variableChangeIsogeny_one (one_smul _ W₁) using 2
  exact inv_mul_cancel C

/-- The isogeny of `C⁻¹` is a right inverse of that of `C`. -/
theorem variableChangeIsogeny_comp_inv (h : C • W₁ = W₂) (h' : C⁻¹ • W₂ = W₁) :
    (variableChangeIsogeny C h).comp (variableChangeIsogeny C⁻¹ h') = id W₂ := by
  rw [variableChangeIsogeny_comp C⁻¹ C h' h]
  convert variableChangeIsogeny_one (one_smul _ W₂) using 2
  exact mul_inv_cancel C

/-- **Base change commutes with `variableChangeIsogeny`**: applying a field homomorphism `f` to
the isogeny of a change of variables `C` gives the isogeny of the mapped change of variables
`C.map f`. -/
@[simp]
theorem variableChangeIsogeny_map {K : Type*} [Field K] (h : C • W₁ = W₂) (f : F →+* K) :
    (variableChangeIsogeny C h).map f =
      variableChangeIsogeny (C.map f) (by rw [WeierstrassCurve.map_variableChange, h]) := by
  have hinv : (C.map f)⁻¹ = C⁻¹.map f :=
    (map_inv (VariableChange.mapHom f) C).symm
  refine Isogeny.ext (Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp only [map_pullback, CoordinatePullback.map_of_X, variableChangeIsogeny_pullback,
      variableChangePullback_apply, Affine.FunctionField.map_algebraMap_coordinateRing,
      variableChangeEquiv_symm_of_X, map_add, map_mul, map_pow,
      Affine.CoordinateRing.map_of_X, ← IsScalarTower.algebraMap_apply,
      Affine.FunctionField.map_algebraMap, hinv, VariableChange.map_u, VariableChange.map_r,
      Units.coe_map, MonoidHom.coe_ofClass]
  · simp only [map_pullback, CoordinatePullback.map_root, variableChangeIsogeny_pullback,
      variableChangePullback_apply, Affine.FunctionField.map_algebraMap_coordinateRing,
      variableChangeEquiv_symm_root, map_add, map_mul, map_pow,
      Affine.CoordinateRing.map_of_X, Affine.CoordinateRing.map_root,
      ← IsScalarTower.algebraMap_apply, Affine.FunctionField.map_algebraMap, hinv,
      VariableChange.map_u, VariableChange.map_s, VariableChange.map_t,
      Units.coe_map, MonoidHom.coe_ofClass]

/-- **The isogeny of a change of variables has degree one**: it is an isomorphism, with inverse
the isogeny of the inverse change of variables. -/
@[simp]
theorem degree_variableChangeIsogeny (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).degree = 1 :=
  (degree_eq_one_of_comp_eq_id
    (variableChangeIsogeny_inv_comp C h (by rw [← h, inv_smul_smul]))).2

/-- **A change of variables is determined by its isogeny.** -/
theorem variableChangeIsogeny_inj (h : C • W₁ = W₂) (h' : C' • W₁ = W₂) :
    variableChangeIsogeny C h = variableChangeIsogeny C' h' ↔ C = C' := by
  refine ⟨fun he => ?_, fun hC => by subst hC; rfl⟩
  rw [← variableChangeEquiv_inj C C' h h', ← AlgEquiv.symm_symm (variableChangeEquiv C h),
    ← AlgEquiv.symm_symm (variableChangeEquiv C' h')]
  congr 1
  ext z
  exact IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField
    (by simpa using congrArg (fun φ : Isogeny W₁ W₂ => φ.pullback z) he)

/-- **The change of variables `[-1]` gives the negation isogeny**: `negVariableChange` is the
substitution `(x, y) ↦ (x, -y - a₁x - a₃)`, whose pullback is the conjugation of the coordinate
ring. -/
@[simp]
theorem variableChangeIsogeny_negVariableChange (h : W₁.negVariableChange • W₁ = W₁) :
    variableChangeIsogeny W₁.negVariableChange h = negIsogeny W₁ := by
  refine Isogeny.ext (Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, conj_mk_C]
  · simp [variableChangeEquiv_symm_root, conj_mk_Y, Affine.negPolynomial,
      IsScalarTower.algebraMap_apply F (Polynomial F) W₁.CoordinateRing]
    ring

open _root_.WeierstrassCurve.Affine in
/-- **A change of variables `C = (u, r, s, t)` pulls the invariant differential back to `u` times
the invariant differential**: the substitution `x₂ = u⁻²(x₁ - r)` scales `dx` by `u⁻²` and the
denominator `2y + a₁x + a₃` by `u⁻³` (Silverman III.1.3). -/
theorem pullbackDifferential_variableChangeIsogeny_invariantDifferential (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).pullbackDifferential (invariantDifferential W₂) =
      (C.u : F) • invariantDifferential W₁ := by
  subst h
  have hx : (variableChangeIsogeny C rfl).fieldPullback (genericX (C • W₁)) =
      algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 2) * genericX W₁ +
        algebraMap F W₁.FunctionField (-C.r * ↑C.u⁻¹ ^ 2) := by
    simp only [genericX_def, fieldPullback_algebraMap, variableChangeIsogeny_pullback,
      variableChangePullback_apply, CoordinateRing.mk, AdjoinRoot.mk_C,
      variableChangeEquiv_symm_of_X]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  have hy : (variableChangeIsogeny C rfl).fieldPullback (genericY (C • W₁)) =
      algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 3) * genericY W₁ +
        algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 2 * (-C.s * ↑C.u⁻¹)) * genericX W₁ +
        algebraMap F W₁.FunctionField ((C.r * C.s - C.t) * ↑C.u⁻¹ ^ 3) := by
    simp only [genericY_def, genericX_def, fieldPullback_algebraMap,
      variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
      AdjoinRoot.mk_X, variableChangeEquiv_symm_root]
    simp [VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  -- the denominator `2y + a₁x + a₃` pulls back to `u⁻³` times the denominator
  have hd : (variableChangeIsogeny C rfl).fieldPullback (invariantDifferentialDenom (C • W₁)) =
      algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 3) * invariantDifferentialDenom W₁ := by
    rw [invariantDifferentialDenom_def, invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, hx, hy, variableChange_a₁,
      variableChange_a₃, map_neg, map_sub, map_pow]
    ring
  have hu : ((↑C.u⁻¹ ^ 3 : F))⁻¹ * ↑C.u⁻¹ ^ 2 = C.u := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul]
    congr 1
    group
  -- `dx` pulls back to `u⁻² dx`
  have hdx : (variableChangeIsogeny C rfl).pullbackDifferential
      (KaehlerDifferential.D F _ (genericX (C • W₁))) =
        algebraMap F W₁.FunctionField (↑C.u⁻¹ ^ 2) • KaehlerDifferential.D F _ (genericX W₁) := by
    simp only [pullbackDifferential_D, hx, map_add, Derivation.leibniz, Derivation.map_algebraMap,
      smul_zero, add_zero]
  rw [invariantDifferential_def, invariantDifferential_def, pullbackDifferential_smul, hdx,
    map_inv₀, hd, smul_smul, ← algebraMap_smul W₁.FunctionField (C.u : F), smul_smul]
  congr 1
  rw [mul_inv, mul_right_comm, ← map_inv₀, ← map_mul, hu]

open _root_.WeierstrassCurve.Affine in
/-- **Conjugating an isogeny by changes of variables scales its differential pullback constant**:
if `φ : W₁ → W₂` satisfies `φ^*ω₂ = c ω₁`, and `C₁`, `C₂` carry `W₁`, `W₂` to `W₁'`, `W₂'`, then
`C₂ ∘ φ ∘ C₁⁻¹ : W₁' → W₂'` pulls `ω₂'` back to `(c * C₂.u / C₁.u) • ω₁'`. -/
theorem pullbackDifferential_variableChangeIsogeny_comp_eq_smul
    {W₁' W₂' : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂) {c : F}
    (hc : φ.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁)
    {C₁ C₂ : VariableChange F} (h₁ : C₁⁻¹ • W₁' = W₁) (h₂ : C₂ • W₂ = W₂') :
    ((variableChangeIsogeny C₂ h₂).comp
        (φ.comp (variableChangeIsogeny C₁⁻¹ h₁))).pullbackDifferential
        (invariantDifferential W₂') =
      (c * C₂.u / C₁.u) • invariantDifferential W₁' := by
  rw [pullbackDifferential_comp, pullbackDifferential_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, pullbackDifferential_variableChangeIsogeny_invariantDifferential,
    map_smul, hc, map_smul, map_smul,
    pullbackDifferential_variableChangeIsogeny_invariantDifferential, smul_smul, smul_smul]
  simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]
  congr 1
  ring

/-! ### Every isomorphism is a change of variables -/

section Converse

open Polynomial _root_.WeierstrassCurve.Affine

/-- Along an isogeny whose composite with `ψ` is the identity, a function that is the pullback
along `ψ` of `w` pulls back to `w`. -/
private theorem pullback_eq_of_comp_eq_id {φ : Isogeny W₁ W₂} {ψ : Isogeny W₂ W₁}
    (hψφ : ψ.comp φ = id W₁) {w : W₁.CoordinateRing} {a : W₂.CoordinateRing}
    (ha : algebraMap W₂.CoordinateRing W₂.FunctionField a = ψ.pullback w) :
    φ.pullback a = algebraMap W₁.CoordinateRing W₁.FunctionField w := by
  rw [← fieldPullback_algebraMap, ha, ← AlgHom.comp_apply, ← comp_pullback, hψφ, id_pullback,
    CoordinatePullback.id_apply]

/-- The place at infinity of `W₁`, restricted along an isogeny, gives `x₂` a pole. -/
private theorem one_lt_comap_infinityPlace_X (φ : Isogeny W₁ W₂) :
    1 < (W₁.infinityPlace.comap φ.fieldPullback.toRingHom)
      (algebraMap F[X] W₂.FunctionField Polynomial.X) := by
  rw [IsScalarTower.algebraMap_apply F[X] W₂.CoordinateRing, comap_fieldPullback_apply_algebraMap]
  exact one_lt_infinityPlace_pullback_X φ

/-- The coordinate function `x`, in the two forms the pole-order lemmas and the coordinate ring
use. -/
private theorem algebraMap_X (W : WeierstrassCurve.Affine F) :
    algebraMap F[X] W.FunctionField Polynomial.X =
      algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial Polynomial.X) := by
  rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing, AdjoinRoot.algebraMap_eq]

/-- **An isogeny of degree one out of a curve with integrally closed coordinate ring pulls the
coordinate ring back into the coordinate ring**: the pullback of a function on the affine curve
`W₂` is a function on the affine curve `W₁`. This applies to elliptic `W₁`, by
`WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing`. -/
theorem exists_algebraMap_eq_pullback_of_degree_eq_one [IsIntegrallyClosed W₁.CoordinateRing]
    (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1)
    (z : W₂.CoordinateRing) :
    ∃ w : W₁.CoordinateRing, algebraMap W₁.CoordinateRing W₁.FunctionField w = φ.pullback z := by
  -- The inverse `ψ` maps infinity to infinity, so `z` is integral over `R(W₁)` acting through
  -- `ψ`. Carried across `φ`, which undoes `ψ`, this makes `φ z` integral over `R(W₁)`, and that
  -- ring is integrally closed.
  obtain ⟨ψ, hψφ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hφ
  -- `φ ∘ ψ`, read on functions, is the inclusion of `R(W₁)` in its function field
  have hcomp : φ.fieldPullback.toRingHom.comp ψ.pullback.toRingHom =
      algebraMap W₁.CoordinateRing W₁.FunctionField := RingHom.ext fun w => by
    simpa using congrArg (fun χ : Isogeny W₁ W₁ => χ.pullback w) hψφ
  obtain ⟨p, hp, hpz⟩ := (CoordinatePullback.mapsInfinity_iff _).mp ψ.mapsInfinity z
  have hint : IsIntegral W₁.CoordinateRing (φ.pullback z) := by
    refine ⟨p, hp, ?_⟩
    rw [RingHom.algebraMap_toAlgebra] at hpz
    have h := congrArg φ.fieldPullback.toRingHom hpz
    rwa [Polynomial.hom_eval₂, map_zero, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      fieldPullback_algebraMap] at h
  exact IsIntegrallyClosed.isIntegral_iff.mp hint

variable [W₁.IsElliptic] [W₂.IsElliptic]

/-- A degree-one isogeny pulls `x` back to `αx + β` with `α ≠ 0`. The pullback `f` of `x₂` lies in
the coordinate ring and has a pole at infinity, so its pole has order at least two; conversely `x₁`
is the pullback of a function `a` with a pole, whose pole is at least that of `x₂`. So `f` has a
pole of order exactly two. -/
private theorem exists_pullback_X_eq_of_degree_eq_one (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ α β : F, α ≠ 0 ∧ φ.pullback (AdjoinRoot.of W₂.polynomial Polynomial.X) =
      algebraMap W₁.CoordinateRing W₁.FunctionField (algebraMap F W₁.CoordinateRing α *
        AdjoinRoot.of W₁.polynomial Polynomial.X + algebraMap F W₁.CoordinateRing β) := by
  set v₂ := W₁.infinityPlace.comap φ.fieldPullback.toRingHom
  have hv (w : W₂.CoordinateRing) :
      v₂ (algebraMap W₂.CoordinateRing W₂.FunctionField w) = W₁.infinityPlace (φ.pullback w) :=
    comap_fieldPullback_apply_algebraMap φ _ w
  have hx₁ := one_lt_infinityPlace_X W₁
  obtain ⟨f, hf⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one φ hφ
    (AdjoinRoot.of W₂.polynomial Polynomial.X)
  obtain ⟨ψ, hψφ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hφ
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one ψ
    (degree_eq_one_of_comp_eq_id hψφ).1 (AdjoinRoot.of W₁.polynomial Polynomial.X)
  have ha' := pullback_eq_of_comp_eq_id hψφ ha
  have hf₁ : 1 < W₁.infinityPlace (algebraMap _ _ f) := by
    rw [hf, ← hv, ← algebraMap_X]
    exact one_lt_comap_infinityPlace_X φ
  -- the pole of `f` is at most that of `x₁`, the pullback of `a`
  have hfx : W₁.infinityPlace (algebraMap _ _ f) ≤
      W₁.infinityPlace (algebraMap W₁.CoordinateRing W₁.FunctionField
        (AdjoinRoot.of W₁.polynomial Polynomial.X)) := by
    have h := val_X_le_of_one_lt v₂ (one_lt_comap_infinityPlace_X φ) (z := a)
      (by rw [hv, ha', ← algebraMap_X]; exact hx₁)
    rwa [algebraMap_X, hv, hv, ha', ← hf] at h
  obtain ⟨α, β, hfαβ⟩ := exists_eq_of_val_lt_val_mk_Y _ hx₁ (z := f)
    (hfx.trans_lt (by rw [← algebraMap_X]; exact val_X_lt_val_mk_Y _ hx₁))
  -- `α ≠ 0`, since `f` is not constant
  refine ⟨α, β, fun hα => ?_, by rw [← hf, hfαβ]⟩
  rw [hfαβ, hα, map_zero, zero_mul, zero_add, ← IsScalarTower.algebraMap_apply] at hf₁
  exact hf₁.not_ge (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ β)

/-- A degree-one isogeny pulls `y` back to `γy + δx + ε`. The pullback `g` of `y₂` lies in the
coordinate ring; `y₁` is the pullback of a function `b`, and if the pole of `b` were less than that
of `y₂`, then `b` would be `α'x₂ + β'` and `y₁` a combination of `x₁` and `1`. So the pole of `g`
is at most that of `y₁`. -/
private theorem exists_pullback_root_eq_of_degree_eq_one (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ γ δ ε : F, φ.pullback (AdjoinRoot.root W₂.polynomial) =
      algebraMap W₁.CoordinateRing W₁.FunctionField (algebraMap F W₁.CoordinateRing γ *
        AdjoinRoot.root W₁.polynomial + algebraMap F W₁.CoordinateRing δ *
          AdjoinRoot.of W₁.polynomial Polynomial.X + algebraMap F W₁.CoordinateRing ε) := by
  set v₂ := W₁.infinityPlace.comap φ.fieldPullback.toRingHom
  have hv (w : W₂.CoordinateRing) :
      v₂ (algebraMap W₂.CoordinateRing W₂.FunctionField w) = W₁.infinityPlace (φ.pullback w) :=
    comap_fieldPullback_apply_algebraMap φ _ w
  obtain ⟨g, hg⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one φ hφ
    (AdjoinRoot.root W₂.polynomial)
  obtain ⟨ψ, hψφ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one φ hφ
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_pullback_of_degree_eq_one ψ
    (degree_eq_one_of_comp_eq_id hψφ).1 (AdjoinRoot.root W₁.polynomial)
  have hb' := pullback_eq_of_comp_eq_id hψφ hb
  have hgy : W₁.infinityPlace (algebraMap _ _ g) ≤ W₁.infinityPlace
      (algebraMap W₁.CoordinateRing W₁.FunctionField (AdjoinRoot.root W₁.polynomial)) := by
    by_contra hlt
    rw [not_le, hg, ← hv, ← hb', ← hv, ← AdjoinRoot.mk_X] at hlt
    obtain ⟨α', β', rfl⟩ :=
      exists_eq_of_val_lt_val_mk_Y v₂ (one_lt_comap_infinityPlace_X φ) (z := b) hlt
    obtain ⟨α, β, -, hX⟩ := exists_pullback_X_eq_of_degree_eq_one φ hφ
    -- then `y₁ = α'(αx₁ + β) + β'` in `R(W₁)`
    have hyb : AdjoinRoot.root W₁.polynomial = algebraMap F W₁.CoordinateRing (α' * α) *
        AdjoinRoot.of W₁.polynomial Polynomial.X +
          algebraMap F W₁.CoordinateRing (α' * β + β') := by
      apply IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField
      rw [← hb', map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hX]
      simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply]
      ring
    -- which contradicts the linear independence of `x₁`, `y₁` and `1`
    have hli := Fintype.linearIndependent_iff.mp
      (CoordinateRing.linearIndependent_X_root_one (W := W₁)) ![α' * α, -1, α' * β + β'] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val, Algebra.smul_def, mul_one, map_neg, map_one]
        rw [hyb]
        ring)
    exact absurd (hli 1) (by simp)
  obtain ⟨δ, ε, γ, hgγ⟩ := exists_eq_of_val_le_val_mk_Y _ (one_lt_infinityPlace_X W₁) (z := g)
    (by rwa [AdjoinRoot.mk_X])
  exact ⟨γ, δ, ε, by rw [← hg, hgγ]⟩

/-- **An isogeny of degree one between elliptic curves is a change of variables** (Silverman
III.3.1(b)): there is a change of variables `C` with `C • W₁ = W₂` whose isogeny is `φ`. -/
theorem exists_variableChangeIsogeny_eq_of_degree_eq_one (φ : Isogeny W₁ W₂)
    (hφ : φ.degree = 1) :
    ∃ (C : VariableChange F) (h : C • W₁ = W₂), variableChangeIsogeny C h = φ := by
  obtain ⟨α, β, hα, hX⟩ := exists_pullback_X_eq_of_degree_eq_one φ hφ
  obtain ⟨γ, δ, ε, hY⟩ := exists_pullback_root_eq_of_degree_eq_one φ hφ
  -- the substituted pair satisfies the equation of `W₂` over `R(W₁)`, read in `K(W₁)`
  have heq : (W₂⁄W₁.CoordinateRing).toAffine.Equation
      (algebraMap F W₁.CoordinateRing α * AdjoinRoot.of W₁.polynomial Polynomial.X
        + algebraMap F W₁.CoordinateRing β)
      (algebraMap F W₁.CoordinateRing γ * AdjoinRoot.root W₁.polynomial
        + algebraMap F W₁.CoordinateRing δ * AdjoinRoot.of W₁.polynomial Polynomial.X
        + algebraMap F W₁.CoordinateRing ε) := by
    have h := CoordinateRing.equation_of_algHom φ.pullback
    rw [hX, hY] at h
    refine (map_equation (W := (W₂⁄W₁.CoordinateRing).toAffine)
      (IsFractionRing.injective W₁.CoordinateRing W₁.FunctionField) _ _).mp ?_
    convert h using 2
    exact WeierstrassCurve.map_baseChange (W := W₂)
      (IsScalarTower.toAlgHom F W₁.CoordinateRing W₁.FunctionField)
  obtain ⟨D, hD, hu2, hu3, hr, hs, ht⟩ :=
    exists_variableChange_of_equation (isUnit_iff_ne_zero.mpr hα) heq
  -- `φ` is the isogeny of `D⁻¹`, whose pullback is the substitution of `D`
  have h : D⁻¹ • W₁ = W₂ := by rw [← hD, inv_smul_smul]
  have he : (variableChangeEquiv D⁻¹ h).symm = variableChangeEquiv D hD := by
    rw [variableChangeEquiv_symm D⁻¹ h (by rwa [inv_inv]), variableChangeEquiv_inj]
    exact inv_inv D
  refine ⟨D⁻¹, h, Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)⟩
  · rw [variableChangeIsogeny_pullback, variableChangePullback_apply, he,
      variableChangeEquiv_of_X, hX, ← hu2, ← hr, map_pow]
  · rw [variableChangeIsogeny_pullback, variableChangePullback_apply, he,
      variableChangeEquiv_root, hY, ← hu3, ← hs, ← ht, map_mul, map_pow, map_pow]

/-- **Two isogenies with the same kernel differ by a unique change of variables** (Silverman
III.4.12): if `φ : W₁ → W₂` and `ψ : W₁ → W₃` have the same kernel, and each kernel has as many
points as the degree of its isogeny, then there is exactly one change of variables `C` with
`C • W₂ = W₃` whose isogeny carries `φ` to `ψ`. The kernel hypotheses hold for separable isogenies
over a separably closed field (`TauCeti.Isogeny.card_ker_eq_degree`). -/
theorem existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq [DecidableEq F] [W₃.IsElliptic]
    {φ : Isogeny W₁ W₂} {ψ : Isogeny W₁ W₃} (hφ : Nat.card φ.ker = φ.degree)
    (hψ : Nat.card ψ.ker = ψ.degree) (h : φ.ker = ψ.ker) :
    ∃! C : VariableChange F, ∃ hC : C • W₂ = W₃, (variableChangeIsogeny C hC).comp φ = ψ := by
  obtain ⟨χ, ⟨hd, hχ⟩, -⟩ :=
    φ.existsUnique_degree_eq_one_and_comp_eq_of_ker_le ψ (by rw [← hψ, ← h, hφ]) hφ h.le
  obtain ⟨C, hC, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hd
  -- `φ` can be cancelled on the right, and a change of variables is determined by its isogeny
  refine ⟨C, ⟨hC, hχ⟩, fun C' ⟨hC', hC'φ⟩ ↦ ?_⟩
  exact (variableChangeIsogeny_inj C' C hC' hC).1 (φ.comp_right_injective (hC'φ.trans hχ.symm))

/-- An isogeny of degree one between elliptic curves preserves the `j`-invariant. -/
theorem j_eq_of_degree_eq_one (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    WeierstrassCurve.j W₂ = WeierstrassCurve.j W₁ := by
  obtain ⟨C, h, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one φ hφ
  subst h
  exact variableChange_j W₁ C

/-- Over a separably closed field, there is an isogeny of degree one between two elliptic curves
exactly when they have the same `j`-invariant. -/
theorem exists_degree_eq_one_iff_j_eq [IsSepClosed F] :
    (∃ φ : Isogeny W₁ W₂, φ.degree = 1) ↔ WeierstrassCurve.j W₁ = WeierstrassCurve.j W₂ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ (φ.j_eq_of_degree_eq_one hφ).symm, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq W₁ W₂ h
  exact ⟨variableChangeIsogeny C hC, degree_variableChangeIsogeny C hC⟩

/-- **The `j`-invariant of the target is determined by the kernel**: if `φ : W₁ → W₂` and
`ψ : W₁ → W₃` have the same kernel, and each kernel has as many points as the degree of its
isogeny, then `W₂` and `W₃` have the same `j`-invariant. -/
theorem j_eq_of_ker_eq [DecidableEq F] [W₃.IsElliptic] {φ : Isogeny W₁ W₂}
    {ψ : Isogeny W₁ W₃} (hφ : Nat.card φ.ker = φ.degree) (hψ : Nat.card ψ.ker = ψ.degree)
    (h : φ.ker = ψ.ker) : WeierstrassCurve.j W₂ = WeierstrassCurve.j W₃ := by
  obtain ⟨C, ⟨hC, -⟩, -⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq hφ hψ h
  subst hC
  exact (variableChange_j W₂ C).symm

end Converse

namespace Hom

variable (W : WeierstrassCurve.Affine F)

/-- **The automorphisms of `W` given by changes of variables.** A change of variables `C` fixing
`W` is sent to the isogeny `variableChangeIsogeny C : W ⟶ W`, an automorphism of `W` fixing the
point at infinity, hence a unit of the endomorphism monoid. -/
noncomputable def autGroupToUnits : W.autGroup →* (Hom W W)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun C => ofIsogeny (variableChangeIsogeny C (MulAction.mem_stabilizer_iff.mp
        C.property))
      map_one' := by
        simp only [OneMemClass.coe_one, variableChangeIsogeny_one, one_def, id_def]
      map_mul' := fun C C' => by
        simp only [Subgroup.coe_mul, mul_def, ofIsogeny_comp_ofIsogeny,
          variableChangeIsogeny_comp] }

/-- The automorphism of `W` attached to a change of variables `C` fixing `W` is the isogeny of
`C`. -/
@[simp]
theorem coe_autGroupToUnits (C : W.autGroup) :
    (autGroupToUnits W C : Hom W W) =
      ofIsogeny (variableChangeIsogeny C (MulAction.mem_stabilizer_iff.mp C.property)) :=
  (rfl)

/-- **Distinct changes of variables fixing `W` give distinct automorphisms of `W`.** -/
theorem autGroupToUnits_injective : Function.Injective (autGroupToUnits W) := fun C C' hC => by
  have h := congr(($hC : Hom W W))
  rw [coe_autGroupToUnits, coe_autGroupToUnits, ofIsogeny_injective.eq_iff,
    variableChangeIsogeny_inj] at h
  exact Subtype.ext h

/-- **Every automorphism of an elliptic curve fixing the point at infinity is a change of
variables**: the homomorphism `autGroupToUnits` is onto. -/
theorem autGroupToUnits_surjective [W.IsElliptic] : Function.Surjective (autGroupToUnits W) :=
  fun U => by
  obtain ⟨φ, hφ⟩ := (U : Hom W W).eq_zero_or_exists_ofIsogeny.resolve_left U.ne_zero
  have hdeg : φ.degree = 1 := by rw [← degree_ofIsogeny, ← hφ]; exact degree_coe_units U
  obtain ⟨C, h, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one φ hdeg
  exact ⟨⟨C, MulAction.mem_stabilizer_iff.mpr h⟩, Units.ext (by rw [coe_autGroupToUnits, hφ])⟩

/-- **The automorphism group of an elliptic curve** (Silverman III.10): the changes of variables
fixing `W`, its stabiliser `W.autGroup` in `VariableChange F`, are exactly the automorphisms of
`W` fixing the point at infinity, the units of the endomorphism monoid `Hom W W`. -/
noncomputable def autGroupEquivUnits [W.IsElliptic] : W.autGroup ≃* (Hom W W)ˣ :=
  MulEquiv.ofBijective (autGroupToUnits W)
    ⟨autGroupToUnits_injective W, autGroupToUnits_surjective W⟩

@[simp]
theorem autGroupEquivUnits_apply [W.IsElliptic] (C : W.autGroup) :
    autGroupEquivUnits W C = autGroupToUnits W C :=
  (rfl)

/-- The units of the endomorphism ring of an elliptic curve form a finite group. -/
instance finite_units [W.IsElliptic] : Finite (Hom W W)ˣ :=
  Finite.of_equiv _ (autGroupEquivUnits W).toEquiv

end Hom

end Isogeny

end TauCeti
