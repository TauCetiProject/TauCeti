/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
-- Proof-only: an elliptic curve has infinitely many points over a separably closed field.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
-- Proof-only: the multiples `n • id` are distinct.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
-- Proof-only: a separable isogeny is onto on points over a separably closed field.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
-- Proof-only: every isogeny is a separable isogeny after a Frobenius power.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
-- Proof-only: relative Frobenius acts on points by powering the coordinates.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point

/-!
# The endomorphism ring of an elliptic curve

Composition of morphisms of elliptic curves is additive in the outer morphism by construction
(`TauCeti.Isogeny.Hom.add_comp`), the sum of morphisms being computed on their tautological points.
This file proves that it is additive in the inner morphism as well, over every field, so that
composition is biadditive and the endomorphisms `Hom W W` of an elliptic curve form a ring
(Silverman III.4).

Additivity in the inner morphism is a statement about points: two morphisms are equal once they
agree on infinitely many points, so over a separably closed field `h ∘ (f + g) = h ∘ f + h ∘ g`
follows once `h` acts additively on points (`TauCeti.Isogeny.Hom.comp_add_of_pointMap_add`). That
every morphism acts additively on points is Silverman III.4.8. A separable isogeny over a
separably closed field acts through the class-group point map, which is additive by construction
(`TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom`). Every isogeny factors as a separable one
after a Frobenius power `F^r : W → W⁽ᵖʳ⁾` (Silverman II.2.12), and `F^r` sends `(x, y)` to
`(x ^ p ^ r, y ^ p ^ r)` (`TauCeti.Isogeny.pointMap_iterateRelativeFrobeniusIsogeny`), which is
additive because the Frobenius of the field is a ring homomorphism. Over an arbitrary field, both
additivity statements are compared after base change to a separable closure: on points, which embed
additively and compatibly with the action of morphisms (`TauCeti.Isogeny.Hom.pointMap_map`), and on
morphisms, along the faithful, additive base change (`TauCeti.Isogeny.Hom.map_injective`).

The same factorisation shows that a nonzero morphism is surjective on points over an algebraically
closed field: the separable factor is onto on points, and `F^r` is a bijection on points once the
field is perfect.

## Main results

* `TauCeti.Isogeny.Hom.pointMap_add`: every morphism acts additively on points, over any field
  (Silverman III.4.8), with `pointMap_neg`, `pointMap_sub`, `pointMap_nsmul` and `pointMap_zsmul`.
* `TauCeti.Isogeny.Hom.pointMapHom_ofIsogeny_eq_toPointHom`: for a separable isogeny over a
  separably closed field the induced homomorphism agrees with the class-group point map.
* `TauCeti.Isogeny.Hom.pointMap_surjective`: a nonzero morphism is surjective on points over an
  algebraically closed field (Silverman II.2.3).
* `TauCeti.Isogeny.Hom.comp_add`: composition is additive in the inner morphism, over any field.
* `TauCeti.Isogeny.Hom.compLeftHom`: postcomposition by a morphism, as an additive homomorphism.
* The `Ring (Hom W W)`, `IsDomain (Hom W W)` and `CharZero (Hom W W)` instances.
* `TauCeti.Isogeny.Hom.mapRingHom`: base change of endomorphisms, as a ring homomorphism.
* `TauCeti.Isogeny.Hom.map_mem_range_intCast_iff`: an endomorphism is an integer exactly when its
  base change is one.
* `WeierstrassCurve.Affine.degree_intCast`: multiplication by an integer in the endomorphism
  ring has degree the square of that integer.
* `WeierstrassCurve.Affine.degree_natCast`: multiplication by a natural number in the
  endomorphism ring has degree the square of that number.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.3, II.2.11–12 and
  III.4.
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

section PointMap

variable [DecidableEq F]

-- The separable case of `pointMap_add`: the action is the additive class-group point map.
private theorem pointMap_ofIsogeny_add_of_isSeparable [IsSepClosed F] (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] (P Q : W₁.Point) :
    (ofIsogeny φ).pointMap (P + Q) = (ofIsogeny φ).pointMap P + (ofIsogeny φ).pointMap Q := by
  rw [pointMap_ofIsogeny_eq_toPointHom, _root_.map_add, ← pointMap_ofIsogeny_eq_toPointHom,
    ← pointMap_ofIsogeny_eq_toPointHom]

-- `pointMap_add` over a separably closed field, where `φ` factors as a separable isogeny after a
-- Frobenius power.
private theorem pointMap_add_of_isSepClosed [IsSepClosed F] (f : Hom W₁ W₂) (P Q : W₁.Point) :
    f.pointMap (P + Q) = f.pointMap P + f.pointMap Q := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp only [zero_pointMap, add_zero]
  -- `φ = χ ∘ F^r` with `χ` separable and `F^r` the `r`-fold relative Frobenius
  obtain ⟨r, χ, hχ, rfl⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq (ringExpChar F) φ
  simp only [← ofIsogeny_comp_ofIsogeny, comp_pointMap, pointMap_iterateRelativeFrobeniusIsogeny,
    Point.mapAlong_add, pointMap_ofIsogeny_add_of_isSeparable]

/-- **Every morphism of elliptic curves acts additively on points** (Silverman III.4.8). -/
@[simp]
theorem pointMap_add (f : Hom W₁ W₂) (P Q : W₁.Point) :
    f.pointMap (P + Q) = f.pointMap P + f.pointMap Q := by
  classical
  -- compare both sides over a separable closure, into which points embed additively
  let ι := algebraMap F (SeparableClosure F)
  apply Point.mapAlong_injective ι ι.injective
  rw [Point.mapAlong_add, ← pointMap_map, ← pointMap_map, ← pointMap_map, Point.mapAlong_add,
    pointMap_add_of_isSepClosed]

/-- **The action of a morphism on points, as a homomorphism of point groups.** -/
noncomputable def pointMapHom (f : Hom W₁ W₂) : W₁.Point →+ W₂.Point :=
  AddMonoidHom.mk' f.pointMap (pointMap_add f)

@[simp]
theorem pointMapHom_apply (f : Hom W₁ W₂) (P : W₁.Point) : f.pointMapHom P = f.pointMap P :=
  (rfl)

/-- For a separable isogeny over a separably closed field, the induced homomorphism on
points is the class-group point map. -/
theorem pointMapHom_ofIsogeny_eq_toPointHom [IsSepClosed F] (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    (ofIsogeny φ).pointMapHom = φ.toPointHom := by
  ext P
  rw [pointMapHom_apply, pointMap_ofIsogeny_eq_toPointHom]

/-- Over a separably closed field, the kernel of a separable isogeny on points has
cardinality equal to its degree. -/
@[simp↓] theorem _root_.TauCeti.Isogeny.card_ker_pointMapHom_ofIsogeny
    [IsSepClosed F] (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = φ.degree := by
  rw [Hom.pointMapHom_ofIsogeny_eq_toPointHom, card_ker_toPointHom_eq_degree]

/-- The identity morphism induces the identity point homomorphism. -/
@[simp]
theorem id_pointMapHom : (id W₁).pointMapHom = AddMonoidHom.id W₁.Point := by
  ext P
  exact id_pointMap P

/-- Composition of morphisms induces composition of point homomorphisms. -/
@[simp]
theorem comp_pointMapHom [W₃.IsElliptic] (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).pointMapHom = g.pointMapHom.comp f.pointMapHom := by
  ext P
  exact comp_pointMap g f P

/-- A point belongs to the kernel exactly when its image under the morphism is zero. -/
theorem mem_ker_pointMapHom_iff (f : Hom W₁ W₂) (P : W₁.Point) :
    P ∈ f.pointMapHom.ker ↔ f.pointMap P = 0 := by
  rw [AddMonoidHom.mem_ker, pointMapHom_apply]

/-- A morphism sends the underlying point of each element of its kernel to zero. -/
@[simp↓]
theorem pointMap_coe_ker (f : Hom W₁ W₂) (P : f.pointMapHom.ker) :
    f.pointMap (P : W₁.Point) = 0 :=
  (f.mem_ker_pointMapHom_iff _).mp P.property

/-- The underlying function of `f.pointMapHom` is `f.pointMap`. -/
theorem coe_pointMapHom (f : Hom W₁ W₂) : ⇑f.pointMapHom = f.pointMap :=
  funext f.pointMapHom_apply

@[simp]
theorem pointMap_neg (f : Hom W₁ W₂) (P : W₁.Point) : f.pointMap (-P) = -f.pointMap P :=
  f.pointMapHom.map_neg P

@[simp]
theorem pointMap_sub (f : Hom W₁ W₂) (P Q : W₁.Point) :
    f.pointMap (P - Q) = f.pointMap P - f.pointMap Q :=
  f.pointMapHom.map_sub P Q

/-- **Every morphism commutes with natural multiples of points.** -/
@[simp]
theorem pointMap_nsmul (f : Hom W₁ W₂) (n : ℕ) (P : W₁.Point) :
    f.pointMap (n • P) = n • f.pointMap P :=
  f.pointMapHom.map_nsmul n P

/-- **Every morphism commutes with integer multiples of points.** -/
@[simp]
theorem pointMap_zsmul (f : Hom W₁ W₂) (n : ℤ) (P : W₁.Point) :
    f.pointMap (n • P) = n • f.pointMap P :=
  f.pointMapHom.map_zsmul n P

/-- **A nonzero morphism is surjective on points over an algebraically closed field**
(Silverman II.2.3). It factors as a separable isogeny after a Frobenius power `F^r`; the separable
factor is onto on points over a separably closed field (`TauCeti.Isogeny.toPointHom_surjective`),
and `F^r` raises the coordinates to the power `p ^ r`, which is bijective on a perfect field. Over a
separably closed field that is not perfect the statement fails for inseparable morphisms such as
`[p]`. -/
theorem pointMap_surjective [IsAlgClosed F] {f : Hom W₁ W₂} (hf : f ≠ 0) :
    Function.Surjective f.pointMap := by
  obtain ⟨φ, rfl⟩ := (eq_zero_or_exists_ofIsogeny f).resolve_left hf
  -- `φ = χ ∘ F^r` with `χ` separable and `F^r` the `r`-fold relative Frobenius
  obtain ⟨r, χ, hχ, rfl⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq (ringExpChar F) φ
  intro Q
  obtain ⟨P, rfl⟩ := χ.toPointHom_surjective Q
  obtain ⟨P, rfl⟩ := Point.mapAlong_surjective _ (iterateFrobenius F (ringExpChar F) r).injective
    (by rw [coe_iterateFrobenius]; exact (surjective_frobenius F _).iterate r) P
  refine ⟨P, ?_⟩
  rw [← ofIsogeny_comp_ofIsogeny, comp_pointMap, pointMap_iterateRelativeFrobeniusIsogeny,
    pointMap_ofIsogeny_eq_toPointHom]

end PointMap

/-- **Composition is additive in the inner morphism**, over any field. -/
@[simp]
theorem comp_add [W₃.IsElliptic] (h : Hom W₂ W₃) (f g : Hom W₁ W₂) :
    h.comp (f + g) = h.comp f + h.comp g := by
  classical
  -- compare both sides over a separable closure, where `h` acts additively on the infinitely
  -- many points of `W₁`
  refine map_injective (algebraMap F (SeparableClosure F)) ?_
  simp only [comp_map, map_add]
  exact comp_add_of_pointMap_add _ (pointMap_add _) _ _

/-- **Postcomposition by `h`, as a homomorphism of the additive groups of morphisms.** -/
noncomputable def compLeftHom [W₃.IsElliptic] (h : Hom W₂ W₃) :
    Hom W₁ W₂ →+ Hom W₁ W₃ :=
  AddMonoidHom.mk' h.comp (comp_add h)

@[simp]
theorem compLeftHom_apply [W₃.IsElliptic] (h : Hom W₂ W₃) (f : Hom W₁ W₂) :
    compLeftHom h f = h.comp f := (rfl)

omit [W₁.IsElliptic] in
/-- **Composition commutes with negation in the inner morphism.** -/
@[simp]
theorem comp_neg [W₃.IsElliptic] (h : Hom W₂ W₃) (f : Hom W₁ W₂) :
    h.comp (-f) = -h.comp f := by
  have h1 : h.comp (-1) = -h := by
    rw [← compLeftHom_apply, _root_.map_neg, compLeftHom_apply, one_def, comp_id]
  rw [neg_def f, ofIsogeny_negIsogeny, ← comp_assoc, h1, neg_comp]

/-- **Composition respects subtraction in the inner morphism.** -/
@[simp]
theorem comp_sub [W₃.IsElliptic] (h : Hom W₂ W₃) (f g : Hom W₁ W₂) :
    h.comp (f - g) = h.comp f - h.comp g :=
  (compLeftHom h).map_sub f g

/-- **Composition is `ℤ`-linear in the inner morphism.** -/
@[simp]
theorem comp_zsmul [W₃.IsElliptic] (h : Hom W₂ W₃) (n : ℤ) (f : Hom W₁ W₂) :
    h.comp (n • f) = n • h.comp f :=
  (compLeftHom h).map_zsmul n f

/-- **Composition is `ℕ`-linear in the inner morphism**, the rule for a natural scalar. -/
@[simp]
theorem comp_nsmul [W₃.IsElliptic] (h : Hom W₂ W₃) (n : ℕ) (f : Hom W₁ W₂) :
    h.comp (n • f) = n • h.comp f :=
  (compLeftHom h).map_nsmul n f

/-- **The endomorphisms of an elliptic curve form a ring**, with addition the group law on
morphisms and multiplication composition (Silverman III.4). -/
noncomputable instance : Ring (Hom W₁ W₁) where
  __ := (inferInstance : MonoidWithZero (Hom W₁ W₁))
  __ := (inferInstance : AddCommGroup (Hom W₁ W₁))
  left_distrib := comp_add
  right_distrib g g' f := add_comp g g' f

/-- **The endomorphism ring of an elliptic curve is a domain**: a composite of isogenies is an
isogeny. -/
instance : IsDomain (Hom W₁ W₁) :=
  NoZeroDivisors.to_isDomain _

/-- **The endomorphism ring of an elliptic curve has characteristic zero**, whatever the
characteristic of the base field: the multiples `n • id` of the identity are distinct. -/
instance : CharZero (Hom W₁ W₁) :=
  ⟨fun m n h ↦ Int.ofNat_inj.mp <| zsmul_id_injective (W₁ := W₁) <| by
    simpa only [← one_def, natCast_zsmul, nsmul_one] using h⟩

/-- **Multiplication by an integer in the endomorphism ring has degree its square**. -/
@[simp]
theorem _root_.WeierstrassCurve.Affine.degree_intCast {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℤ) :
    ((n : Hom W W)).degree = n.natAbs ^ 2 := by
  have hn : ((n : Hom W W)) = n • Hom.id W := by
    rw [← Hom.one_def, ← zsmul_one]
  rw [hn, Hom.degree_zsmul, Hom.degree_id, mul_one]

/-- **Multiplication by a natural number in the endomorphism ring has degree its square**. -/
@[simp]
theorem _root_.WeierstrassCurve.Affine.degree_natCast {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℕ) :
    ((n : Hom W W)).degree = n ^ 2 := by
  simpa using W.degree_intCast (n : ℤ)

section BaseChange

variable {K : Type*} [Field K]

/-- Base change preserves the identity endomorphism, the `1` of the endomorphism ring. -/
theorem map_one (f : F →+* K) : (1 : Hom W₁ W₁).map f = 1 :=
  id_map W₁ f

/-- **Base change of endomorphisms is a ring homomorphism**: it preserves the group law on
morphisms, composition and the identity. -/
noncomputable def mapRingHom (f : F →+* K) : Hom W₁ W₁ →+* Hom (W₁.map f) (W₁.map f) where
  toFun h := h.map f
  map_zero' := zero_map f
  map_one' := map_one f
  map_add' h h' := map_add h h' f
  map_mul' h h' := comp_map h h' f

@[simp]
theorem mapRingHom_apply (f : F →+* K) (h : Hom W₁ W₁) : mapRingHom f h = h.map f := (rfl)

/-- Base change preserves powers of endomorphisms. -/
@[simp]
theorem map_pow (h : Hom W₁ W₁) (n : ℕ) (f : F →+* K) : (h ^ n).map f = h.map f ^ n :=
  (mapRingHom f).map_pow h n

/-- Base change preserves the integers among the endomorphisms. -/
@[simp]
theorem map_intCast (n : ℤ) (f : F →+* K) : (n : Hom W₁ W₁).map f = n :=
  _root_.map_intCast (mapRingHom f) n

/-- **Base change neither creates nor destroys integers**: an endomorphism is an integer exactly
when its base change is one. -/
theorem map_mem_range_intCast_iff (f : F →+* K) {h : Hom W₁ W₁} :
    h.map f ∈ Set.range ((↑) : ℤ → Hom (W₁.map f) (W₁.map f)) ↔
      h ∈ Set.range ((↑) : ℤ → Hom W₁ W₁) := by
  simp only [Set.mem_range, ← map_intCast _ f, map_inj]

end BaseChange

end TauCeti.Isogeny.Hom

end
