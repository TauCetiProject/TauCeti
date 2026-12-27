/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorSubquotientClosure
public import TauCeti.CategoryTheory.Tannaka.FiberFunctor.Pairing
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Bialgebra
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BijectiveEndOfPoint
import TauCeti.Algebra.Coalgebra.Subcomodule.PointsAction
import TauCeti.Algebra.HopfAlgebra.OfBijectiveEndOfPoint
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Rigidity from perfect pairings on fibres

Let `K` be a field, `C` an essentially small abelian `K`-linear braided monoidal category, and
`ω : C ⥤ ModuleCat K` a `K`-linear, exact and faithful braided monoidal functor with
finite-dimensional values. Suppose that `C` is generated, under tensor products, finite sums,
subobjects and quotients, by objects `X` with a morphism `X ⊗ Y ⟶ 𝟙_ C`, for some `Y`, that
becomes a perfect pairing of vector spaces after applying `ω`. Then `C` is rigid. The same holds
with morphisms `𝟙_ C ⟶ X ⊗ Y`, and with a mixture of both.

The morphisms are not assumed to be part of a duality in `C`, and the other objects of `C` are not
assumed to have any pairing: their duals are constructed. The category `C` is equivalent to the
finite comodules over the commutative bialgebra `B = ω.ReconstructionCoalgebra`. The universal point
of `B` acts bijectively on the generators, because it preserves their pairings, and hence on every
finite comodule. So `B` has an antipode, and its finite comodules have duals.

The base has to be a field. Finitely generated abelian groups are generated as above by the unit
`ℤ`, whose multiplication is a perfect pairing, but `ℤ/2` has no dual.

## Main declarations

* `CategoryTheory.Functor.rigidCategoryOfPerfectFiberPairing`: the rigid structure.
* `CategoryTheory.Functor.nonempty_rigidCategory_iff_perfectFiberPairing` and
  `CategoryTheory.Functor.nonempty_rigidCategory_iff_perfectFiberCopairing`: `C` is rigid exactly
  when objects with a perfect fibre pairing, or copairing, generate it.

## References

* A. Huber, S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*,
  arXiv:1105.0865v5 (2014), Proposition C.4 and Remark C.5.
* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.16 and Theorem 2.11.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Functor

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided]

private theorem μ_toLinearMap (X Y : C) :
    (μ ω.toReconstructionComodule X Y).hom.toLinearMap = (μ ω X Y).hom :=
  (markedMonoidal_μ _ _ _ ω.markedTensorColinear_toReconstructionComodule X Y).trans
    (ω.markedTensorIso_reconstructionFiberIso_hom_hom X Y)

private theorem δ_toLinearMap (X Y : C) :
    (δ ω.toReconstructionComodule X Y).hom.toLinearMap = (δ ω X Y).hom :=
  (markedMonoidal_δ _ _ _ ω.markedTensorColinear_toReconstructionComodule X Y).trans
    (ω.markedTensorIso_reconstructionFiberIso_inv_hom X Y)

private theorem ε_toLinearMap :
    (ε ω.toReconstructionComodule).hom.toLinearMap = (ε ω).hom :=
  (markedMonoidal_ε _ _ _ ω.markedTensorColinear_toReconstructionComodule).trans
    ω.markedUnitIso_reconstructionFiberIso_hom_hom

private theorem η_toLinearMap :
    (η ω.toReconstructionComodule).hom.toLinearMap = (η ω).hom :=
  (markedMonoidal_η _ _ _ ω.markedTensorColinear_toReconstructionComodule).trans
    ω.markedUnitIso_reconstructionFiberIso_inv_hom

variable {ω} in
/-- A point of the reconstructed bialgebra acts bijectively on the comodule of an object with a
perfect fibre pairing. -/
private theorem bijectiveEndOfPoint_of_perfectFiberPairing {A : Type u} [CommRing A] [Algebra K A]
    (g : ω.ReconstructionCoalgebra →ₐ[K] A) {X : C} (h : ω.perfectFiberPairing X) :
    FGComoduleCat.bijectiveEndOfPoint g (ω.toReconstructionComodule.obj X) := by
  obtain ⟨Y, e, he⟩ := ω.perfectFiberPairing_iff.1 h
  refine FGComoduleCat.bijectiveEndOfPoint_of_pairing g
    (μ ω.toReconstructionComodule X Y ≫ ω.toReconstructionComodule.map e ≫
      η ω.toReconstructionComodule) ?_
  have key : TensorProduct.curry ((μ ω.toReconstructionComodule X Y ≫
      ω.toReconstructionComodule.map e ≫ η ω.toReconstructionComodule).hom.toLinearMap :
        ω.toReconstructionComodule.obj X ⊗[K] ω.toReconstructionComodule.obj Y →ₗ[K] K) =
      ω.fiberPairing e := by
    -- The comodule of `X` has carrier `ω X`, on which a morphism `f` acts as `ω f`, by definition.
    refine LinearMap.ext₂ fun x y ↦ ?_
    exact (congrArg (fun z ↦ (η ω.toReconstructionComodule).hom.toLinearMap
      ((ω.toReconstructionComodule.map e).hom.toLinearMap z))
        (LinearMap.congr_fun (ω.μ_toLinearMap X Y) (x ⊗ₜ[K] y))).trans <|
      (LinearMap.congr_fun ω.η_toLinearMap _).trans (ω.fiberPairing_apply e x y).symm
  exact (congrArg (fun p : _ →ₗ[K] _ →ₗ[K] K ↦ Function.Bijective p) key).mpr he.bijective_left

variable {ω} in
/-- A point of the reconstructed bialgebra acts bijectively on the comodule of an object with a
perfect fibre copairing. -/
private theorem bijectiveEndOfPoint_of_perfectFiberCopairing {A : Type u} [CommRing A]
    [Algebra K A] (g : ω.ReconstructionCoalgebra →ₐ[K] A) {X : C}
    (h : ω.perfectFiberCopairing X) :
    FGComoduleCat.bijectiveEndOfPoint g (ω.toReconstructionComodule.obj X) := by
  obtain ⟨Y, c, hc⟩ := ω.perfectFiberCopairing_iff.1 h
  refine FGComoduleCat.bijectiveEndOfPoint_of_copairing g
    (ε ω.toReconstructionComodule ≫ ω.toReconstructionComodule.map c ≫
      δ ω.toReconstructionComodule X Y) ?_
  have key : (ε ω.toReconstructionComodule ≫ ω.toReconstructionComodule.map c ≫
      δ ω.toReconstructionComodule X Y).hom.toLinearMap (1 : K) = ω.fiberCopairing c := by
    rw [ω.fiberCopairing_def, ← δ_toLinearMap, ← ε_toLinearMap]
    -- A morphism `f` acts on the comodules attached to objects of `C` as `ω f`, by definition.
    rfl
  rw [key]
  exact hc.surjective

variable {ω} in
/-- If objects with a perfect fibre pairing or copairing generate `C`, the universal point of the
reconstructed bialgebra acts bijectively on the regular comodule. -/
private theorem bijective_endOfPoint_id
    (h : (ω.perfectFiberPairing ⊔ ω.perfectFiberCopairing).tensorSubquotientClosure = ⊤) :
    Function.Bijective (Comodule.endOfPoint ω.ReconstructionCoalgebra
      (AlgHom.id K ω.ReconstructionCoalgebra)) := by
  let P := FGComoduleCat.bijectiveEndOfPoint.{u, u, u} (AlgHom.id K ω.ReconstructionCoalgebra)
  have hP : ⊤ ≤ P.inverseImage ω.toReconstructionComodule := by
    rw [← h, ObjectProperty.tensorSubquotientClosure_le_iff]
    rintro X (hX | hX)
    · exact bijectiveEndOfPoint_of_perfectFiberPairing _ hX
    · exact bijectiveEndOfPoint_of_perfectFiberCopairing _ hX
  refine Comodule.bijective_endOfPoint_of_forall_finite _ fun N hN ↦ ?_
  let N' : FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra := ⟨ComoduleCat.of K _ N, hN⟩
  exact (FGComoduleCat.bijectiveEndOfPoint_iff _).1 <|
    P.prop_of_iso (ω.toReconstructionComodule.objObjPreimageIso N') (hP _ trivial)

/-- **Rigidity from perfect pairings on fibres.** If the objects of `C` with a perfect fibre pairing
or copairing generate `C` under tensor products, finite sums, subobjects and quotients, then `C` is
rigid. -/
@[instance_reducible]
noncomputable def rigidCategoryOfPerfectFiberPairing
    (h : (ω.perfectFiberPairing ⊔ ω.perfectFiberCopairing).tensorSubquotientClosure = ⊤) :
    RigidCategory C :=
  letI := HopfAlgebra.ofBijective (bijective_endOfPoint_id h)
  rigidCategoryOfEquivalence (F := ω.reconstructionEquivalence.functor)
    ω.reconstructionEquivalence.toAdjunction

/-- `C` is rigid exactly when the objects with a perfect fibre pairing generate it under tensor
products, finite sums, subobjects and quotients. -/
theorem nonempty_rigidCategory_iff_perfectFiberPairing :
    Nonempty (RigidCategory C) ↔ ω.perfectFiberPairing.tensorSubquotientClosure = ⊤ :=
  ⟨fun ⟨_⟩ ↦ top_le_iff.1 fun X _ ↦ .of_prop (ω.perfectFiberPairing_of_hasLeftDual X),
    fun h ↦ ⟨ω.rigidCategoryOfPerfectFiberPairing <| top_le_iff.1 <|
      h.ge.trans (ObjectProperty.tensorSubquotientClosure_mono le_sup_left)⟩⟩

/-- `C` is rigid exactly when the objects with a perfect fibre copairing generate it under tensor
products, finite sums, subobjects and quotients. -/
theorem nonempty_rigidCategory_iff_perfectFiberCopairing :
    Nonempty (RigidCategory C) ↔ ω.perfectFiberCopairing.tensorSubquotientClosure = ⊤ :=
  ⟨fun ⟨_⟩ ↦ top_le_iff.1 fun X _ ↦ .of_prop (ω.perfectFiberCopairing_of_hasRightDual X),
    fun h ↦ ⟨ω.rigidCategoryOfPerfectFiberPairing <| top_le_iff.1 <|
      h.ge.trans (ObjectProperty.tensorSubquotientClosure_mono le_sup_right)⟩⟩

end CategoryTheory.Functor
