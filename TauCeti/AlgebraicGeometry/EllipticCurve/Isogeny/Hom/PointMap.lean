/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
-- Proof-only: the class-group point map sends a point to the point under its place.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Place
-- Proof-only: a restricted rational place is rational.
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
-- Proof-only: a place has finitely many extensions.
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
-- Proof-only: a separable isogeny's point fibres over a separably closed field have degree size.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
-- Proof-only: an elliptic curve over a separably closed field has `ℓ ²` points of order `ℓ`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# The action of a morphism on points

A morphism `f : Hom W₁ W₂` of elliptic curves is recorded by its tautological point, a point of
`W₂` over the function field of `W₁`. Its value at a point `P` of `W₁` is the reduction of that
point at the place of `P` (`WeierstrassCurve.Affine.reductionOfDegreeEqOne`). This file defines
that map, `Hom.pointMap`, and proves the facts that make it the action of `f` on points:

* it is additive **in the morphism**;
* for an isogeny `φ`, the place of `φ P` is the restriction of the place of `P` along `φ^*`,
  and composites act by composition;
* the zero morphism sends every point to `O` and the identity fixes every point;
* for a separable isogeny over a separably closed field it agrees with the additive class-group
  point map `TauCeti.Isogeny.toPointHom`, so it is additive there and its fibres have degree many
  points.

**Rigidity.** A nonzero morphism has finite fibres on points. Thus two morphisms agreeing on
infinitely many points are equal. Over a separably closed field the points are infinitely many,
and a morphism is determined by its action on them.

Rigidity yields **additivity of composition in the inner variable** wherever the outer morphism
acts additively on points. That every morphism does, and hence that composition is additive in
the inner morphism over every field, is proved in `Isogeny/Hom/Ring.lean`.

## Main definitions

* `TauCeti.Isogeny.Hom.pointMap`: the action of a morphism on points.

## Main results

* `TauCeti.Isogeny.Hom.add_pointMap`: the action is additive in the morphism.
* `TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_iff`: an isogeny sends `P` to `Q` exactly when the
  place of `P` restricts along its pullback to the place of `Q`.
* `TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_iff_restrict`: the criterion as equality of places.
* `TauCeti.Isogeny.Hom.map_pointEquivDegreeOnePlace_pointMap_ofIsogeny`: for an isogeny of degree
  one, the isomorphism of function fields carries the place of `φ P` to the place of `P`.
* `TauCeti.Isogeny.Hom.comp_pointMap`: a composite acts by composition.
* `TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom`: for a separable isogeny over a
  separably closed field the action is the class-group point map.
* `TauCeti.Isogeny.Hom.setOf_pointMap_eq_self` and `TauCeti.Isogeny.Hom.setOf_pointMap_eq_self'`:
  the points fixed by `f` are the kernel of `1 - f`, equivalently of `f - 1`.
* `TauCeti.Isogeny.Hom.finite_setOf_pointMap_eq`: a nonzero morphism has finite fibres.
* `TauCeti.Isogeny.Hom.ncard_setOf_pointMap_eq`: over a separably closed field, a nonzero
  separable morphism has fibres of size its degree.
* `TauCeti.Isogeny.Hom.eq_of_infinite_setOf_pointMap_eq` and `TauCeti.Isogeny.Hom.ext_pointMap`:
  rigidity.
* `TauCeti.Isogeny.Hom.ext_pointMap_of_prime_zsmul_eq_zero`: rigidity on prime torsion, over a
  separably closed field.
* `TauCeti.Isogeny.Hom.comp_add_of_pointMap_add`: composition is additive in the inner morphism
  when the outer point map is additive and the source has infinitely many points.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 (the map on points of a
  map of curves, read off the restriction of places), III.4.8 and III.4.10.
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The action of a morphism on points**: `f` sends `P` to the reduction of its tautological
point at the place of `P`. For an isogeny this is the point under `P`
(`pointMap_ofIsogeny_eq_iff`), and the zero morphism sends every point to `O`. -/
noncomputable def pointMap (f : Hom W₁ W₂) (P : W₁.Point) : W₂.Point :=
  (Point.equivBaseChangeSelf W₂).symm
    (reductionOfDegreeEqOne W₂ (W₁.pointEquivDegreeOnePlace P).property f.tautologicalPoint)

/-- **The image of `P` is the point congruent to the tautological point** at the place of `P`. -/
theorem pointMap_eq_iff {f : Hom W₁ W₂} {P : W₁.Point} {Q : W₂.Point} :
    f.pointMap P = Q ↔
      f.tautologicalPoint - Point.baseChange (W' := W₂) F W₁.FunctionField
          (Point.equivBaseChangeSelf W₂ Q) ∈
        polePoints W₂ (W₁.pointEquivDegreeOnePlace P).val := by
  rw [pointMap, AddEquiv.symm_apply_eq, reductionOfDegreeEqOne_eq_iff]

/-- **The zero morphism sends every point to `O`.** -/
@[simp]
theorem zero_pointMap (P : W₁.Point) : (0 : Hom W₁ W₂).pointMap P = 0 := by
  rw [pointMap, tautologicalPoint_zero, map_zero, map_zero]

/-- **The action on points is additive in the morphism.** -/
@[simp]
theorem add_pointMap (f g : Hom W₁ W₂) (P : W₁.Point) :
    (f + g).pointMap P = f.pointMap P + g.pointMap P := by
  rw [pointMap, tautologicalPoint_add, map_add, map_add, pointMap, pointMap]

@[simp]
theorem neg_pointMap (f : Hom W₁ W₂) (P : W₁.Point) : (-f).pointMap P = -f.pointMap P := by
  rw [pointMap, tautologicalPoint_neg, map_neg, map_neg, pointMap]

@[simp]
theorem sub_pointMap (f g : Hom W₁ W₂) (P : W₁.Point) :
    (f - g).pointMap P = f.pointMap P - g.pointMap P := by
  rw [sub_eq_add_neg, add_pointMap, neg_pointMap, sub_eq_add_neg]

@[simp]
theorem zsmul_pointMap (n : ℤ) (f : Hom W₁ W₂) (P : W₁.Point) :
    (n • f).pointMap P = n • f.pointMap P := by
  rw [pointMap, tautologicalPoint_zsmul, map_zsmul, map_zsmul, pointMap]

@[simp]
theorem nsmul_pointMap (n : ℕ) (f : Hom W₁ W₂) (P : W₁.Point) :
    (n • f).pointMap P = n • f.pointMap P := by
  rw [pointMap, tautologicalPoint_nsmul, map_nsmul, map_nsmul, pointMap]

/-- **Every morphism sends `O` to `O`.** -/
@[simp]
theorem pointMap_zero (f : Hom W₁ W₂) : f.pointMap 0 = 0 := by
  have h0 : (W₁.pointEquivDegreeOnePlace 0).val = Place.infinity W₁ :=
    coe_pointEquivDegreeOnePlace_zero W₁
  rw [pointMap_eq_iff, h0, (Point.equivBaseChangeSelf W₂).map_zero, map_zero, sub_zero]
  exact tautologicalPoint_mem_polePoints f

/-- **The identity morphism fixes every point.** -/
@[simp]
theorem id_pointMap (P : W₁.Point) : (id W₁).pointMap P = P := by
  rw [pointMap, id_def, tautologicalPoint_ofIsogeny, Isogeny.id_pullback,
    CoordinatePullback.tautologicalPoint_id, reductionOfDegreeEqOne_genericPoint,
    AddEquiv.symm_apply_apply]

section Isogeny

variable (φ : Isogeny W₁ W₂)

/-- **An isogeny sends a point to the point under it.** If the place of `P` restricts along `φ^*`
to the place of `Q`, then `φ` sends `P` to `Q`. -/
theorem pointMap_ofIsogeny_of_isEquiv {P : W₁.Point} {Q : W₂.Point}
    (h : (((W₁.pointEquivDegreeOnePlace P).val.valuation).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        (W₂.pointEquivDegreeOnePlace Q).val.valuation) :
    (ofIsogeny φ).pointMap P = Q := by
  rw [pointMap_eq_iff, tautologicalPoint_ofIsogeny, Isogeny.tautologicalPoint_eq_map_genericPoint,
    genericPoint_eq_some, Point.map_some]
  rcases Q with _ | ⟨a, b, hQ⟩
  · rw [← Point.zero_def, map_zero, map_zero, sub_zero, mem_polePoints_iff, Point.xCoord_some]
    refine Or.inr ?_
    rw [coe_pointEquivDegreeOnePlace_zero] at h
    have hx : 1 < (Place.infinity W₂).valuation (genericX W₂) := by
      rw [Place.valuation_infinity, genericX_eq_algebraMap]
      exact one_lt_infinityPlace_X W₂
    rwa [← not_le, ← Valuation.isEquiv_iff_val_le_one.mp h, not_le] at hx
  · rw [Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff]
    rw [coe_pointEquivDegreeOnePlace_some] at h
    have hx := valuation_pointPlace_genericX_sub_lt_one W₂ hQ.1
    have hy := valuation_pointPlace_genericY_sub_lt_one W₂ hQ.1
    rw [← Valuation.isEquiv_iff_val_lt_one.mp h, Valuation.comap_apply] at hx hy
    rw [RingHom.coe_coe, map_sub, AlgHom.commutes] at hx hy
    exact ⟨hx, hy⟩

/-- **The place of the image of `P` is the restriction of the place of `P`** along the pullback of
the isogeny, expressed as equivalence of valuations. -/
theorem isEquiv_comap_pointMap_ofIsogeny (P : W₁.Point) :
    (((W₁.pointEquivDegreeOnePlace P).val.valuation).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
        (W₂.pointEquivDegreeOnePlace ((ofIsogeny φ).pointMap P)).val.valuation := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  let v := (W₁.pointEquivDegreeOnePlace P).val
  -- the restriction of a rational place is rational
  have hv : (v.restrict F W₂.FunctionField).degree = 1 := by
    have hle := Place.degree_restrict_le F W₂.FunctionField v
    have hpos := (v.restrict F W₂.FunctionField).one_le_degree_of_isFunctionField
      W₂.isFunctionField
    have hdeg : v.degree = 1 := (W₁.pointEquivDegreeOnePlace P).property
    omega
  let Q := (W₂.pointEquivDegreeOnePlace).symm ⟨v.restrict F W₂.FunctionField, hv⟩
  have hQ : (W₂.pointEquivDegreeOnePlace Q).val = v.restrict F W₂.FunctionField := by simp [Q]
  have he : (v.valuation.comap (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
      (W₂.pointEquivDegreeOnePlace Q).val.valuation :=
    (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField v _).mp hQ.symm
  rwa [pointMap_ofIsogeny_of_isEquiv φ he]

/-- **An isogeny sends `P` to `Q` exactly when the place of `P` restricts to the place of `Q`**
along its pullback. -/
theorem pointMap_ofIsogeny_eq_iff {P : W₁.Point} {Q : W₂.Point} :
    (ofIsogeny φ).pointMap P = Q ↔
      (((W₁.pointEquivDegreeOnePlace P).val.valuation).comap
        (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
          (W₂.pointEquivDegreeOnePlace Q).val.valuation :=
  ⟨fun h ↦ h ▸ isEquiv_comap_pointMap_ofIsogeny φ P, pointMap_ofIsogeny_of_isEquiv φ⟩

/-- **An isogeny sends `P` to `Q` exactly when the place of `P` restricts to the place of `Q`.** -/
theorem pointMap_ofIsogeny_eq_iff_restrict {P : W₁.Point} {Q : W₂.Point} :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    letI := φ.finiteDimensional_functionField fun _ ↦ rfl
    (ofIsogeny φ).pointMap P = Q ↔
      (W₁.pointEquivDegreeOnePlace P).val.restrict F W₂.FunctionField =
        (W₂.pointEquivDegreeOnePlace Q).val := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  exact (pointMap_ofIsogeny_eq_iff φ).trans
    (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).symm

/-- **An isomorphism carries the place of `φ P` to the place of `P`.** If the pullback `φ^*` of
an isogeny is bijective, which means that `φ` has degree one, then transporting the place of
`φ P` along the isomorphism `φ^*` of function fields gives the place of `P`. -/
theorem map_pointEquivDegreeOnePlace_pointMap_ofIsogeny (hφ : Function.Bijective φ.fieldPullback)
    (P : W₁.Point) :
    (W₂.pointEquivDegreeOnePlace ((ofIsogeny φ).pointMap P)).val.map
        (AlgEquiv.ofBijective φ.fieldPullback hφ) =
      (W₁.pointEquivDegreeOnePlace P).val := by
  let τ := AlgEquiv.ofBijective φ.fieldPullback hφ
  apply Place.eq_of_isEquiv
  -- compose the equivalence `v_P ∘ φ^* ≈ v_{φ P}` with `τ⁻¹`, using `φ^* ∘ τ⁻¹ = id`
  convert (isEquiv_comap_pointMap_ofIsogeny φ P).symm.comap
    (τ.symm : W₁.FunctionField →+* W₂.FunctionField) using 1
  · ext z
    simp [τ, Place.valuation_map]
  · ext z
    rw [Valuation.comap_apply, Valuation.comap_apply, RingHom.coe_coe, RingHom.coe_coe,
      ← AlgEquiv.ofBijective_apply φ.fieldPullback hφ, AlgEquiv.apply_symm_apply]

/-- **For a separable isogeny over a separably closed field the action on points is the
class-group point map**, both sending `P` to the point under it. In particular it is additive
in the point there. -/
theorem pointMap_ofIsogeny_eq_toPointHom [IsSepClosed F]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] (P : W₁.Point) :
    (ofIsogeny φ).pointMap P = φ.toPointHom P := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  exact pointMap_ofIsogeny_of_isEquiv φ <|
    (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).mp
      (φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) P).symm

end Isogeny

/-- **A composite acts on points by composition.** -/
@[simp]
theorem comp_pointMap [W₃.IsElliptic] (g : Hom W₂ W₃) (f : Hom W₁ W₂) (P : W₁.Point) :
    (g.comp f).pointMap P = g.pointMap (f.pointMap P) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [comp_zero, zero_pointMap, zero_pointMap, pointMap_zero]
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · rw [zero_comp, zero_pointMap, zero_pointMap]
  rw [ofIsogeny_comp_ofIsogeny, pointMap_ofIsogeny_eq_iff, Isogeny.comp_fieldPullback,
    AlgHom.comp_toRingHom, Valuation.comap_comp]
  exact ((isEquiv_comap_pointMap_ofIsogeny φ P).comap
    (ψ.fieldPullback : W₃.FunctionField →+* W₂.FunctionField)).trans
      (isEquiv_comap_pointMap_ofIsogeny ψ _)

/-- A power of an endomorphism acts by iterating its action on points. -/
theorem pow_pointMap (f : Hom W₁ W₁) (n : ℕ) (P : W₁.Point) :
    (f ^ n).pointMap P = f.pointMap^[n] P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_def, comp_pointMap, ih, Function.iterate_succ_apply']

/-- **The points fixed by an endomorphism `f` are the kernel of `1 - f`.** -/
theorem setOf_pointMap_eq_self (f : Hom W₁ W₁) :
    {P | f.pointMap P = P} = {P | (1 - f).pointMap P = 0} := by
  ext P
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sub_pointMap, one_def, id_pointMap, sub_eq_zero,
    eq_comm]

/-- **The points fixed by an endomorphism `f` are the kernel of `f - 1`.** Compare
`setOf_pointMap_eq_self`, the same set as the kernel of `1 - f`. -/
theorem setOf_pointMap_eq_self' (f : Hom W₁ W₁) :
    {P | f.pointMap P = P} = {P | (f - 1).pointMap P = 0} := by
  ext P
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sub_pointMap, one_def, id_pointMap, sub_eq_zero]

/-- **A nonzero morphism has finite fibres on points.** -/
theorem finite_setOf_pointMap_eq {f : Hom W₁ W₂} (hf : f ≠ 0) (Q : W₂.Point) :
    {P | f.pointMap P = Q}.Finite := by
  obtain ⟨φ, rfl⟩ := (eq_zero_or_exists_ofIsogeny f).resolve_left hf
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  let place : W₁.Point → Place F W₁.FunctionField := fun P ↦ (W₁.pointEquivDegreeOnePlace P).val
  have hplace : Set.InjOn place {P | (ofIsogeny φ).pointMap P = Q} := fun _ _ _ _ h ↦
    (W₁.pointEquivDegreeOnePlace).injective (Subtype.ext h)
  refine Set.Finite.of_finite_image (Set.Finite.subset
    (Place.finite_setOf_restrict_eq F W₂.FunctionField (W₂.pointEquivDegreeOnePlace Q).val) ?_)
    hplace
  rintro _ ⟨P, hP, rfl⟩
  exact (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField _ _).mpr
    ((pointMap_ofIsogeny_eq_iff φ).mp hP)

/-- **The fibres of a nonzero separable morphism over a separably closed field have degree many
points** (Silverman III.4.10). -/
theorem ncard_setOf_pointMap_eq [IsSepClosed F] {f : Hom W₁ W₂} (hf : f ≠ 0)
    [Algebra.IsSeparable (toIsogeny hf).fieldPullback.fieldRange W₁.FunctionField] (Q : W₂.Point) :
    {P | f.pointMap P = Q}.ncard = f.degree := by
  conv_rhs => rw [← ofIsogeny_toIsogeny hf, degree_ofIsogeny]
  rw [← ncard_fiber_toPointHom_eq_degree _ Q]
  congr 1
  ext P
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← pointMap_ofIsogeny_eq_toPointHom, ofIsogeny_toIsogeny]

/-- **Rigidity: two morphisms agreeing on infinitely many points are equal.** -/
theorem eq_of_infinite_setOf_pointMap_eq {f g : Hom W₁ W₂}
    (h : {P | f.pointMap P = g.pointMap P}.Infinite) : f = g := by
  by_contra hfg
  refine h (Set.Finite.subset (finite_setOf_pointMap_eq (sub_ne_zero.mpr hfg) 0) fun P hP ↦ ?_)
  rw [Set.mem_ofPred_eq, sub_pointMap, hP, sub_self]

/-- **Rigidity: when `W₁` has infinitely many points, a morphism is determined by its action on
them.** Over a separably closed field this is always the case. -/
theorem ext_pointMap [Infinite W₁.Point] {f g : Hom W₁ W₂}
    (h : ∀ P, f.pointMap P = g.pointMap P) : f = g :=
  eq_of_infinite_setOf_pointMap_eq (by simpa [h] using Set.infinite_univ)

/-- **Rigidity on torsion: over a separably closed field, two morphisms agreeing on the
`ℓ`-torsion points for every prime `ℓ` other than the characteristic are equal.** The `ℓ`-torsion
alone has `ℓ ²` points, so the agreement set is infinite. -/
theorem ext_pointMap_of_prime_zsmul_eq_zero [IsSepClosed F] {f g : Hom W₁ W₂}
    (h : ∀ p : ℕ, p.Prime → (p : F) ≠ 0 →
      ∀ P : W₁.Point, (p : ℤ) • P = 0 → f.pointMap P = g.pointMap P) :
    f = g := by
  refine eq_of_infinite_setOf_pointMap_eq fun hfin ↦ ?_
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (hfin.toFinset.card + ringChar F + 1)
  have hchar : (p : F) ≠ 0 := fun h0 ↦ by
    have := CharP.ringChar_of_prime_eq_zero hp h0
    omega
  have hle : Nat.card {P : W₁.Point | (p : ℤ) • P = 0} ≤ hfin.toFinset.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_eq_toFinset_card _ hfin]
    exact Set.ncard_le_ncard (fun P hP ↦ h p hp hchar P hP) hfin
  rw [W₁.natCard_setOf_zsmul_eq_zero (by exact_mod_cast hchar), Int.natAbs_natCast] at hle
  have := Nat.le_self_pow two_ne_zero p
  omega

/-- **Composition is additive in the inner morphism** when the source has infinitely many points
and the outer morphism acts additively on points. -/
theorem comp_add_of_pointMap_add [W₃.IsElliptic] [Infinite W₁.Point]
    (h : Hom W₂ W₃) (hadd : ∀ P Q, h.pointMap (P + Q) = h.pointMap P + h.pointMap Q)
    (f g : Hom W₁ W₂) : h.comp (f + g) = h.comp f + h.comp g := by
  refine ext_pointMap fun P ↦ ?_
  simp only [comp_pointMap, add_pointMap, hadd]

end TauCeti.Isogeny.Hom

end
