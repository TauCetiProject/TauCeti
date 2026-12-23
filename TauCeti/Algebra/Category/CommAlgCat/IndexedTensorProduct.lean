/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.RingTheory.PiTensorProduct.Map
import Mathlib.RingTheory.FiniteStability

/-!
# Finite coproducts of commutative algebras

The tensor product of a finite family of commutative algebras is its categorical
coproduct. The inclusions are the maps inserting a single element among units.

So commutative `R`-algebras in each universe above that of `R` have finite coproducts. The tensor
product of two algebras is their binary coproduct, and the lifted base ring is initial.

A finite coproduct of algebras of finite type is of finite type, and a finite coproduct of finitely
presented algebras is finitely presented.
-/

public noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

namespace CommAlgCat

universe u v

variable {R : Type v} [CommRing R] {ι : Type u} [DecidableEq ι]
  (A : ι → CommAlgCat.{max u v} R)

/-- The cocone of the single-factor inclusions into the indexed tensor product. -/
abbrev tensorCofan : Cofan A :=
  Cofan.mk (CommAlgCat.of R (⨂[R] i, A i))
    (fun i ↦ CommAlgCat.ofHom (PiTensorProduct.singleAlgHom (R := R) (A := fun j ↦ A j) i))

/-- Each cocone leg inserts an element in its tensor factor. -/
@[simp]
theorem tensorCofan_inj (i : ι) :
    (tensorCofan A).inj i =
      CommAlgCat.ofHom (PiTensorProduct.singleAlgHom (R := R) (A := fun j ↦ A j) i) :=
  (rfl)

/-- The cocone of single-factor inclusions is a coproduct cocone. -/
def isColimitTensorCofan [Finite ι] : IsColimit (tensorCofan A) :=
  let := Fintype.ofFinite ι
  Cofan.IsColimit.mk _ (fun s ↦ CommAlgCat.ofHom (PiTensorProduct.productMap fun i ↦ (s.inj i).hom))
    (fun _s i ↦ CommAlgCat.hom_ext (PiTensorProduct.productMap_comp_singleAlgHom _ i))
    (fun _s _f h ↦ CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i ↦
      congrArg CommAlgCat.Hom.hom ((h i).trans
        (CommAlgCat.hom_ext (PiTensorProduct.productMap_comp_singleAlgHom _ i)).symm)))

section Finiteness

variable (R)

/-- The category of commutative `R`-algebras in a universe above that of `R` has finite
coproducts. -/
theorem hasFiniteCoproducts : HasFiniteCoproducts (CommAlgCat.{max u v} R) := ⟨fun n ↦ by
  have : HasColimitsOfShape (Discrete (ULift.{u} (Fin n))) (CommAlgCat.{max u v} R) :=
    ⟨fun F ↦
      have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
        ⟨⟨⟨_, isColimitTensorCofan (F.obj ∘ Discrete.mk)⟩⟩⟩
      hasColimit_of_iso Discrete.natIsoFunctor⟩
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift)⟩

/-- The base ring, lifted to the universe of the algebras, is an initial commutative algebra. -/
def isInitialULift : IsInitial (of R (ULift.{u} R)) :=
  .ofUniqueHom
    (fun A ↦ ofHom ((Algebra.ofId R A).comp (ULift.algEquiv : ULift.{u} R ≃ₐ[R] R).toAlgHom))
    -- Each element `x` of `ULift R` is the image of `x.down` under the structure map.
    fun _ g ↦ hom_ext (AlgHom.ext fun x ↦ g.hom.commutes x.down)

variable {R}

/-- The tensor product of two commutative algebras is their coproduct, for algebras in a universe
above that of `R`. Mathlib's `CommAlgCat.binaryCofanIsColimit` is the case of one universe. -/
def isColimitBinaryTensorCofan (A B : CommAlgCat.{max u v} R) :
    IsColimit (BinaryCofan.mk (P := of R (A ⊗[R] B)) (ofHom Algebra.TensorProduct.includeLeft)
      (ofHom Algebra.TensorProduct.includeRight)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦ ofHom (Algebra.TensorProduct.lift f.hom g.hom fun _ _ ↦ .all _ _))
    (fun _ _ ↦ hom_ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ ↦ .all _ _))
    (fun _ _ ↦ hom_ext (Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ ↦ .all _ _))
    (fun _ _ _ h₁ h₂ ↦ hom_ext (Algebra.TensorProduct.ext' fun a b ↦ by
      subst h₁ h₂
      simp [← map_mul]))

/-- A property of commutative algebras that holds for the base ring and is stable under isomorphisms
and under tensor products of two algebras is stable under finite coproducts. -/
theorem isClosedUnderFiniteCoproducts (P : ObjectProperty (CommAlgCat.{max u v} R))
    [P.IsClosedUnderIsomorphisms] (h₀ : P (of R (ULift.{u} R)))
    (h₂ : ∀ A B : CommAlgCat.{max u v} R, P A → P B → P (of R (A ⊗[R] B))) :
    P.IsClosedUnderFiniteCoproducts := by
  have : P.IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty) := ⟨by
    rintro X ⟨p⟩
    -- As in `Mathlib.CategoryTheory.ObjectProperty.FiniteProducts` (J. Riou), a colimit of an
    -- empty diagram is an initial object.
    have hX : IsInitial X := isColimitEquivIsInitialOfIsEmpty _ _ p.isColimit
    exact P.prop_of_iso ((isInitialULift R).uniqueUpToIso hX) h₀⟩
  have : P.IsClosedUnderBinaryCoproducts := ⟨by
    rintro X ⟨p⟩
    exact P.prop_of_iso ((isColimitBinaryTensorCofan _ _).coconePointsIsoOfNatIso p.isColimit
      (diagramIsoPair p.diag).symm) (h₂ _ _ (p.prop_diag_obj _) (p.prop_diag_obj _))⟩
  have := hasFiniteCoproducts.{u} R
  exact .mk'

end Finiteness

end CommAlgCat

namespace CategoryTheory.Limits.IsColimit

open CommAlgCat

universe u v

variable {R : Type v} [CommRing R] {κ : Type*} [Finite κ] {A : κ → CommAlgCat.{max u v} R}
  {c : Cofan A}

/-- A finite coproduct of commutative algebras of finite type is of finite type. -/
theorem finiteType_pt [∀ i, Algebra.FiniteType R (A i)] (hc : IsColimit c) :
    Algebra.FiniteType R c.pt := by
  let P : ObjectProperty (CommAlgCat.{max u v} R) := fun B ↦ Algebra.FiniteType R B
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦ Algebra.FiniteType.equiv h (algEquivOfIso e)⟩
  have : P.IsClosedUnderFiniteCoproducts :=
    isClosedUnderFiniteCoproducts.{u} P (.equiv inferInstance ULift.algEquiv.symm)
      fun B C hB (_ : Algebra.FiniteType R C) ↦
        Algebra.FiniteType.trans (S := B) (A := B ⊗[R] C) hB inferInstance
  exact P.prop_of_isColimit_cofan hc fun i ↦ ‹∀ i, Algebra.FiniteType R (A i)› i

/-- A finite coproduct of finitely presented commutative algebras is finitely presented. -/
theorem finitePresentation_pt [∀ i, Algebra.FinitePresentation R (A i)]
    (hc : IsColimit c) : Algebra.FinitePresentation R c.pt := by
  let P : ObjectProperty (CommAlgCat.{max u v} R) := fun B ↦ Algebra.FinitePresentation R B
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e (_ : Algebra.FinitePresentation R _) ↦
      Algebra.FinitePresentation.equiv (algEquivOfIso e)⟩
  have : P.IsClosedUnderFiniteCoproducts :=
    isClosedUnderFiniteCoproducts.{u} P (.equiv ULift.algEquiv.symm)
      fun B C (_ : Algebra.FinitePresentation R B) (_ : Algebra.FinitePresentation R C) ↦
        Algebra.FinitePresentation.trans R B (B ⊗[R] C)
  exact P.prop_of_isColimit_cofan hc fun i ↦ ‹∀ i, Algebra.FinitePresentation R (A i)› i

end CategoryTheory.Limits.IsColimit
