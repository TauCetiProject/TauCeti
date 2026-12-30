/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Semisimple.Rigid
import TauCeti.CategoryTheory.Monoidal.Opposite.Linear
import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfRigid
import TauCeti.CategoryTheory.Monoidal.Retract
import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
import TauCeti.CategoryTheory.Monoidal.Rigid.Retract
import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing
import TauCeti.CategoryTheory.Monoidal.TensorIdeal
import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalOpposite
import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.CategoryTheory.Retract.Basic
import TauCeti.CategoryTheory.Retract.Biproduct
import TauCeti.CategoryTheory.Semisimple.Finite
import TauCeti.LinearAlgebra.Basis.NonnegRepr.FiniteClosed

/-!
# Subcategories closed under tensor products with finitely many simple objects

Let `C` be a finite semisimple monoidal category with simple tensor unit, whose tensor product is
additive in both variables. Here finite semisimple means that every object is a finite biproduct of
simple objects; `C` may have infinitely many isomorphism classes of simple objects, and no
coefficient field is used. Let `P` be a property of objects which is closed under tensor products
and retracts, and which holds for only finitely many simple objects up to isomorphism. This file
shows that `P` contains the unit and is closed under duals:

* if `P` holds for a nonzero object which has a right dual, it holds for the tensor unit;
* if `P` holds for an object which has a right dual, it holds for the right dual.

The same holds with left duals in place of right duals, by passage to the monoidal opposite.

For the retracts of the positive tensor powers of a single object `X` with a right dual, the first
statement says that some `X^{⊗n}` with `n ≥ 1` contains the unit if `X` is nonzero. If `X` is
simple, it follows that `Xᘁ` is a summand of `X^{⊗(n-1)}`. For the simple summands of a general `X`
one can choose the same `n ≥ 2`, and then `Xᘁ` is a retract of `X^{⊗(n-1)}`.

These are the analogues of the fact that a nonempty finite subset of a group which is closed under
multiplication is a subgroup. As there, finiteness cannot be dropped: in the category of
finite-dimensional `ℤ`-graded vector spaces, the objects supported in degrees `≥ 1` are closed under
tensor products, finite biproducts and subobjects, but they do not contain the unit, and no nonzero
object among them has its dual among them.

Etingof, Gelaki, Nikshych and Ostrik prove these statements for fusion categories, with a positive
trace on the complexified Grothendieck ring. The proof here applies
`Module.Basis.mem_of_finite_of_mul_mem` to the Grothendieck ring, and needs neither a coefficient
field nor finitely many simple objects outside `P`.

## Main results

* `CategoryTheory.ObjectProperty.prop_unit_of_finite` and
  `CategoryTheory.ObjectProperty.prop_unit_of_finite_of_hasLeftDual`: `P` contains the unit.
* `TauCeti.exists_unit_hom_tensorPow_ne_zero` and
  `TauCeti.exists_unit_hom_tensorPow_ne_zero_of_hasLeftDual`: some positive tensor power of `X`
  contains the unit.
* `TauCeti.exists_nonempty_retract_tensorPow_of_exactPairing` and
  `TauCeti.exists_nonempty_retract_tensorPow_of_exactPairing_left`: every right or left dual of an
  object is a retract of some positive tensor power of it.
* `CategoryTheory.ObjectProperty.prop_of_exactPairing_of_finite` and
  `CategoryTheory.ObjectProperty.prop_of_exactPairing_left_of_finite`: `P` contains the right and
  left duals of its objects.
* `CategoryTheory.ObjectProperty.isClosedUnderRightDuals_of_finite` and
  `CategoryTheory.ObjectProperty.isClosedUnderLeftDuals_of_finite`: in a right (resp. left) rigid
  category, `P` is closed under right (resp. left) duals.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Lemma 4.11.3 and
  Corollary 4.11.4, p. 80
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti IsFiniteSemisimpleCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]

section MonoidalPreadditive

variable [MonoidalPreadditive C]

namespace CategoryTheory.ObjectProperty

/-- **A subcategory with finitely many simple objects contains the unit.** In a finite semisimple
monoidal category with simple unit and additive tensor product, let `P` be a property of objects
which is closed under tensor products and retracts, and holds for only finitely many simple objects
up to isomorphism. If `P` holds for a nonzero object which has a right dual, then `P` holds for the
unit. -/
theorem prop_unit_of_finite {P : ObjectProperty C} [P.IsStableUnderRetracts] [TensorLE P P P]
    (hP : {S : SimpleClasses C | P S.repr}.Finite) {X : C} [HasRightDual X] (hX : P X)
    (hX₀ : ¬IsZero X) : P (𝟙_ C) := by
  have : EssentiallySmall.{max v u} C := essentiallySmallSelf.{max v u} C
  -- Restrict to the objects with a right dual.
  let Q : ObjectProperty C := fun Y ↦ P Y ∧ Nonempty (HasRightDual Y)
  have hQ {S Y : C} [Simple S] {f : S ⟶ Y} (hf : f ≠ 0) (hY : Q Y) : Q S := by
    obtain ⟨r⟩ := nonempty_retract_of_nonzero_from_simple (isSemisimpleObject _) hf
    obtain ⟨hY, ⟨_⟩⟩ := hY
    exact ⟨P.prop_of_retract r hY,
      (HasRightDual.exact : ExactPairing Y Yᘁ).nonempty_hasRightDual_of_retract r⟩
  let b := SplitK0.simpleBasis.{max v u} C
  have hb := SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_ne_zero_iff.{max v u} (C := C)
  have h : SimpleClasses.classOf (𝟙_ C) ∈ {S : SimpleClasses C | Q S.repr} := by
    refine b.mem_of_finite_of_mul_mem SplitK0.one_eq_simpleBasis.symm
      SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg (hP.subset fun S hS ↦ hS.left)
      ?_ (fun S hS T hT U hU ↦ ?_) fun S hS ↦ ?_
    · obtain ⟨S, _, f, hf⟩ := exists_simple_hom_ne_zero (isSemisimpleObject X) hX₀
      exact ⟨SimpleClasses.classOf S, hQ (f := (SimpleClasses.classOfReprIso S).hom ≫ f)
        (by simpa using hf) ⟨hX, ⟨inferInstance⟩⟩⟩
    · obtain ⟨f, hf⟩ := (hb S T U).1 hU
      obtain ⟨hS, ⟨_⟩⟩ := hS
      obtain ⟨hT, ⟨_⟩⟩ := hT
      exact hQ hf ⟨prop_tensor hS hT, ⟨⟨T.reprᘁ ⊗ S.reprᘁ⟩⟩⟩
    · -- The coevaluation of `S` is a nonzero morphism from the unit.
      obtain ⟨_, ⟨_⟩⟩ := hS
      have := simple_rightDual_of_isFiniteSemisimpleCategory S.repr
      have hη : η_ S.repr S.reprᘁ ≠ 0 := coevaluation_ne_zero (Simple.not_isZero S.repr)
      exact ⟨SimpleClasses.classOf S.reprᘁ, (hb _ _ _).2
        ⟨(SimpleClasses.classOfReprIso (𝟙_ C)).hom ≫ η_ S.repr S.reprᘁ ≫
          S.repr ◁ (SimpleClasses.classOfReprIso S.reprᘁ).inv, by simpa using hη⟩⟩
  exact P.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)) h.left

end CategoryTheory.ObjectProperty

open ObjectProperty

/-- **Some positive tensor power contains the unit.** In a finite semisimple monoidal category with
simple unit and additive tensor product, let `X` be a nonzero object which has a right dual. If the
tensor powers `X^{⊗(n+1)}`, `n ≥ 0`, have only finitely many simple constituents up to isomorphism,
then one of them has a nonzero morphism from the unit. -/
theorem TauCeti.exists_unit_hom_tensorPow_ne_zero {X : C} [HasRightDual X] (hX₀ : ¬IsZero X)
    (hX : {S : SimpleClasses C | ∃ (n : ℕ) (f : S.repr ⟶ tensorPow X (n + 1)), f ≠ 0}.Finite) :
    ∃ (n : ℕ) (f : 𝟙_ C ⟶ tensorPow X (n + 1)), f ≠ 0 := by
  let P : ObjectProperty C := fun Y ↦ ∃ n : ℕ, Nonempty (Retract Y (tensorPow X (n + 1)))
  have : P.IsStableUnderRetracts := ⟨fun r ⟨n, ⟨s⟩⟩ ↦ ⟨n, ⟨r.trans s⟩⟩⟩
  have : TensorLE P P P := ⟨fun _ _ ⟨m, ⟨r⟩⟩ ⟨n, ⟨s⟩⟩ ↦
    ⟨n + 1 + m, ⟨(r.tensor s).trans (.ofIso (tensorPowAddIso X (m + 1) (n + 1)))⟩⟩⟩
  obtain ⟨n, ⟨r⟩⟩ : P (𝟙_ C) := prop_unit_of_finite
    (hX.subset fun S ⟨n, ⟨r⟩⟩ ↦ ⟨n, r.i, r.i_ne_zero (Simple.not_isZero _)⟩) (X := X)
    ⟨0, ⟨.ofIso (ρ_ X).symm⟩⟩ hX₀
  exact ⟨n, r.i, r.i_ne_zero (Simple.not_isZero _)⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Duals are retracts of tensor powers.** In a finite semisimple monoidal category with simple
unit and additive tensor product, let `Y` be a right dual of an object `X`. If the tensor powers
`X^{⊗(n+1)}`, `n ≥ 0`, have only finitely many simple constituents up to isomorphism, then `Y` is a
retract of one of them. -/
theorem TauCeti.exists_nonempty_retract_tensorPow_of_exactPairing {X Y : C} [q : ExactPairing X Y]
    (hX : {S : SimpleClasses C | ∃ (n : ℕ) (f : S.repr ⟶ tensorPow X (n + 1)), f ≠ 0}.Finite) :
    ∃ n : ℕ, Nonempty (Retract Y (tensorPow X (n + 1))) := by
  obtain ⟨ι, _, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (isSemisimpleObject X)
  let r (j : ι) : Retract (S j) X := ((biproduct.bicone S).retract j).trans (.ofIso e.symm)
  let _ (j : ι) : HasRightDual (S j) := (q.nonempty_hasRightDual_of_retract (r j)).some
  -- For each `j` some positive power of `S j` contains the unit.
  have hS (j : ι) : ∃ n : ℕ, Nonempty (Retract (𝟙_ C) (tensorPow (S j) (n + 1))) := by
    obtain ⟨n, f, hf⟩ := exists_unit_hom_tensorPow_ne_zero (Simple.not_isZero (S j)) <|
      hX.subset fun T ⟨n, f, hf⟩ ↦ ⟨n, f ≫ ((r j).tensorPow (n + 1)).i, fun h ↦
        hf (zero_of_comp_mono _ h)⟩
    exact ⟨n, nonempty_retract_of_nonzero_from_simple (isSemisimpleObject _) hf⟩
  choose n hn using hS
  -- So a common power `m + 2` works for all `j`, and `S j ^ (m + 1)` contains the dual of `S j`.
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, n j + 1 ∣ m + 2 := by
    have h : 0 < ∏ j, (n j + 1) := Finset.prod_pos fun j _ ↦ Nat.succ_pos _
    exact ⟨2 * ∏ j, (n j + 1) - 2, fun j ↦ by
      rw [Nat.sub_add_cancel (by lia)]
      exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left 2⟩
  have hT (j : ι) : Nonempty (Retract (S j)ᘁ (tensorPow (S j) (m + 1))) := by
    obtain ⟨c, hc⟩ := hm j
    have s := (hn j).some.unitTensorPowMul c
    rw [← hc, tensorPow_succ] at s
    have : Simple (S j)ᘁ := simple_rightDual_of_isFiniteSemisimpleCategory (S j)
    obtain ⟨g, hg⟩ := ExactPairing.exists_rightDual_hom_ne_zero
      (HasRightDual.exact : ExactPairing (S j) (S j)ᘁ) (s.i_ne_zero (Simple.not_isZero _))
    exact nonempty_retract_of_nonzero_from_simple (isSemisimpleObject _) hg
  -- Both `Y` and the biproduct of the duals of the `S j` are right duals of `X`.
  let p : ExactPairing X (⨁ fun j ↦ (S j)ᘁ) := exactPairingCongrLeft e
  let t : Retract (⨁ fun j ↦ (S j)ᘁ) (⨁ fun j ↦ tensorPow (S j) (m + 1)) :=
    .mapBiproduct fun j ↦ (hT j).some
  exact ⟨m, ⟨(Retract.ofIso (rightDualIso q p)).trans <| t.trans <|
    (biproductTensorPowRetract S m).trans <|
      .ofIso (tensorPowMapIso e.symm (m + 1))⟩⟩

namespace CategoryTheory.ObjectProperty

/-- **A subcategory with finitely many simple objects contains the duals of its objects.** In a
finite semisimple monoidal category with simple unit and additive tensor product, let `P` be a
property of objects which is closed under tensor products and retracts, and holds for only finitely
many simple objects up to isomorphism. If `P` holds for `X`, then it holds for every right dual
of `X`. -/
theorem prop_of_exactPairing_of_finite {P : ObjectProperty C} [P.IsStableUnderRetracts]
    [TensorLE P P P] (hP : {S : SimpleClasses C | P S.repr}.Finite) {X Y : C} [ExactPairing X Y]
    (hX : P X) : P Y := by
  obtain ⟨n, ⟨r⟩⟩ := exists_nonempty_retract_tensorPow_of_exactPairing (X := X) (Y := Y)
    (hP.subset fun S ⟨n, _, hf⟩ ↦ P.prop_of_retract
      (nonempty_retract_of_nonzero_from_simple (isSemisimpleObject _) hf).some
      (P.prop_tensorPow_succ hX n))
  exact P.prop_of_retract r (P.prop_tensorPow_succ hX n)

end CategoryTheory.ObjectProperty

/-! ### Left duals

A left dual of `X` is a right dual of `mop X` in the monoidal opposite `Cᴹᵒᵖ`. -/

section LeftDual

open MonoidalOpposite

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [MonoidalPreadditive C] in
/-- If the positive tensor powers of `X` have finitely many simple constituents, so have those of
`mop X`. -/
private theorem finite_constituents_mop {X : C}
    (hX : {S : SimpleClasses C | ∃ (n : ℕ) (f : S.repr ⟶ tensorPow X (n + 1)), f ≠ 0}.Finite) :
    {S : SimpleClasses Cᴹᵒᵖ |
      ∃ (n : ℕ) (f : S.repr ⟶ tensorPow (mop X) (n + 1)), f ≠ 0}.Finite := by
  let P : ObjectProperty C := fun Y ↦ ∃ (n : ℕ) (f : Y ⟶ tensorPow X (n + 1)), f ≠ 0
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨n, f, hf⟩ ↦ ⟨n, e.inv ≫ f, by simpa using hf⟩⟩
  refine (finite_simpleClasses_inverseImage (P := P) hX (unmopFunctor C)
    fun Y _ ↦ simple_obj _ Y).subset fun S ⟨n, f, hf⟩ ↦ ?_
  -- `(unmopFunctor C).obj` unfolds to `unmop`, and the zero morphisms of `Cᴹᵒᵖ` to those of `C`.
  exact ⟨n, (f ≫ (tensorPowMopIso X (n + 1)).hom).unmop, fun h ↦
    hf (zero_of_comp_mono _ (Quiver.Hom.unmop_inj h))⟩

/-- **Some positive tensor power contains the unit, for left duals.** The analogue of
`TauCeti.exists_unit_hom_tensorPow_ne_zero` for a nonzero object which has a left dual. -/
theorem TauCeti.exists_unit_hom_tensorPow_ne_zero_of_hasLeftDual {X : C} [HasLeftDual X]
    (hX₀ : ¬IsZero X)
    (hX : {S : SimpleClasses C | ∃ (n : ℕ) (f : S.repr ⟶ tensorPow X (n + 1)), f ≠ 0}.Finite) :
    ∃ (n : ℕ) (f : 𝟙_ C ⟶ tensorPow X (n + 1)), f ≠ 0 := by
  obtain ⟨n, f, hf⟩ := exists_unit_hom_tensorPow_ne_zero (X := mop X)
    (fun h ↦ hX₀ ((unmopFunctor C).map_isZero h)) (finite_constituents_mop hX)
  -- `unmop (𝟙_ Cᴹᵒᵖ)` unfolds to `𝟙_ C`, and the zero morphisms of `Cᴹᵒᵖ` to those of `C`.
  exact ⟨n, (f ≫ (tensorPowMopIso X (n + 1)).hom).unmop, fun h ↦
    hf (zero_of_comp_mono _ (Quiver.Hom.unmop_inj h))⟩

/-- **Left duals are retracts of tensor powers.** In a finite semisimple monoidal category with
simple unit and additive tensor product, let `X` be a left dual of an object `Y`. If the tensor
powers `Y^{⊗(n+1)}`, `n ≥ 0`, have only finitely many simple constituents up to isomorphism, then
`X` is a retract of one of them. -/
theorem TauCeti.exists_nonempty_retract_tensorPow_of_exactPairing_left {X Y : C} [ExactPairing X Y]
    (hY : {S : SimpleClasses C | ∃ (n : ℕ) (f : S.repr ⟶ tensorPow Y (n + 1)), f ≠ 0}.Finite) :
    ∃ n : ℕ, Nonempty (Retract X (tensorPow Y (n + 1))) := by
  obtain ⟨n, ⟨r⟩⟩ := exists_nonempty_retract_tensorPow_of_exactPairing (X := mop Y) (Y := mop X)
    (finite_constituents_mop hY)
  -- `(unmopFunctor C).obj (mop Z)` unfolds to `Z`.
  exact ⟨n, ⟨(r.trans (.ofIso (tensorPowMopIso Y (n + 1)))).map (unmopFunctor C)⟩⟩

namespace CategoryTheory.ObjectProperty

variable {P : ObjectProperty C} [P.IsStableUnderRetracts] [TensorLE P P P]

/-- **A subcategory with finitely many simple objects contains the unit, for left duals.** The
analogue of `CategoryTheory.ObjectProperty.prop_unit_of_finite` for a nonzero object which has a
left dual. -/
theorem prop_unit_of_finite_of_hasLeftDual (hP : {S : SimpleClasses C | P S.repr}.Finite) {X : C}
    [HasLeftDual X] (hX : P X) (hX₀ : ¬IsZero X) : P (𝟙_ C) :=
  -- At `mop X` and `𝟙_ Cᴹᵒᵖ` the inverse image of `P` unfolds to `P X` and `P (𝟙_ C)`.
  prop_unit_of_finite (P := P.inverseImage (unmopFunctor C)) (X := mop X)
    (finite_simpleClasses_inverseImage hP _ fun Y _ ↦ simple_obj _ Y) hX
    fun h ↦ hX₀ ((unmopFunctor C).map_isZero h)

/-- **A subcategory with finitely many simple objects contains the left duals of its objects.** The
analogue of `CategoryTheory.ObjectProperty.prop_of_exactPairing_of_finite` for left duals: if `P`
holds for `Y`, then it holds for every left dual of `Y`. -/
theorem prop_of_exactPairing_left_of_finite (hP : {S : SimpleClasses C | P S.repr}.Finite)
    {X Y : C} [ExactPairing X Y] (hY : P Y) : P X :=
  -- At `mop Y` and `mop X` the inverse image of `P` unfolds to `P Y` and `P X`.
  prop_of_exactPairing_of_finite (P := P.inverseImage (unmopFunctor C)) (X := mop Y) (Y := mop X)
    (finite_simpleClasses_inverseImage hP _ fun Y _ ↦ simple_obj _ Y) hY

end CategoryTheory.ObjectProperty

end LeftDual

end MonoidalPreadditive

namespace CategoryTheory.ObjectProperty

variable {P : ObjectProperty C} [P.IsStableUnderRetracts] [TensorLE P P P]

/-- **A subcategory with finitely many simple objects is closed under right duals.** In a finite
semisimple right rigid category with simple unit, let `P` be a property of objects which is closed
under tensor products and retracts, and holds for only finitely many simple objects up to
isomorphism. Then `P` is closed under right duals. -/
theorem isClosedUnderRightDuals_of_finite [RightRigidCategory C]
    (hP : {S : SimpleClasses C | P S.repr}.Finite) : P.IsClosedUnderRightDuals :=
  have := monoidalPreadditive_of_rightRigid C
  ⟨prop_of_exactPairing_of_finite hP⟩

/-- **A subcategory with finitely many simple objects is closed under left duals.** In a finite
semisimple left rigid category with simple unit, let `P` be a property of objects which is closed
under tensor products and retracts, and holds for only finitely many simple objects up to
isomorphism. Then `P` is closed under left duals. -/
theorem isClosedUnderLeftDuals_of_finite [LeftRigidCategory C]
    (hP : {S : SimpleClasses C | P S.repr}.Finite) : P.IsClosedUnderLeftDuals :=
  have := monoidalPreadditive_of_leftRigid C
  ⟨prop_of_exactPairing_left_of_finite hP⟩

end CategoryTheory.ObjectProperty
