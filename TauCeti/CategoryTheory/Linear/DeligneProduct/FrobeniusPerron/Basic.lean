/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Rigid
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Semisimple
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Frobenius–Perron dimensions of fusion Deligne products

The two factor functors preserve Frobenius–Perron dimensions by the additive strong
monoidal functor theorem. The monoidal comparison identifies a pure pair with the
tensor product of the two factor images. The matrix-envelope biproduct and the
equivalence of simple classes then give the finite-family and global formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BigOperators

universe w v₁ v₂ u₁ u₂ s₁ s₂ s

namespace TauCeti.DeligneProduct

noncomputable section

section Multiplicity

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- Hom multiplicities between pure pairs are products of the factor Hom dimensions. -/
theorem finrank_hom_purePairs (P Q : LinearTensor k C D) :
    Module.finrank k ((Mat_.embedding _).obj P ⟶ (Mat_.embedding _).obj Q) =
      Module.finrank k (P.fst ⟶ Q.fst) * Module.finrank k (P.snd ⟶ Q.snd) := by
  rw [← ((Mat_.embedding _).homLinearEquiv k P Q).finrank_eq]
  exact Module.finrank_tensorProduct

/-- Hom multiplicities from a pure pair into a matrix family are sums of the factor products. -/
theorem finrank_hom_purePair_family [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] (P : LinearTensor k C D) (M : DeligneProduct k C D) :
    Module.finrank k ((Mat_.embedding _).obj P ⟶ M) =
      ∑ i : M.ι, Module.finrank k (P.fst ⟶ (M.X i).fst) *
        Module.finrank k (P.snd ⟶ (M.X i).snd) := by
  have (i : M.ι) : Module.Finite k
      ((Mat_.embedding _).obj P ⟶ (Mat_.embedding _).obj (M.X i)) := by
    have : Module.Finite k (P ⟶ M.X i) := by
      change Module.Finite k (TensorProduct k (P.fst ⟶ (M.X i).fst) (P.snd ⟶ (M.X i).snd))
      infer_instance
    exact Module.Finite.equiv ((Mat_.embedding _).homLinearEquiv k P (M.X i))
  rw [(Linear.homCongr k (Iso.refl ((Mat_.embedding _).obj P))
    M.isoBiproductEmbedding).finrank_eq, finrank_homTo_biproduct]
  exact Finset.sum_congr rfl fun i _ ↦ finrank_hom_purePairs k P (M.X i)

end Multiplicity

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasFiniteBiproducts C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{s₁} C]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [HasFiniteBiproducts D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{s₂} D]
  [EssentiallySmall.{s} (DeligneProduct k C D)]

section Object

variable [Finite (SimpleClasses C)] [Finite (SimpleClasses D)]

/-- The Frobenius–Perron dimension of a pure pair is the product of the factor dimensions. -/
theorem frobeniusPerronDim_bifunctor_obj_obj (X : C) (Y : D) :
    frobeniusPerronDim.{s} k (((bifunctor k C D).obj X).obj Y) =
      frobeniusPerronDim.{s₁} k X * frobeniusPerronDim.{s₂} k Y := by
  let F := Functor.uncurry.obj (bifunctor k C D)
  let e : (leftFactor k C D).obj X ⊗ (rightFactor k C D).obj Y ≅
      ((bifunctor k C D).obj X).obj Y :=
    Functor.Monoidal.μIso F (X, 𝟙_ D) (𝟙_ C, Y) ≪≫ F.mapIso ((ρ_ X).prod (λ_ Y))
  rw [← frobeniusPerronDim_eq_of_iso k e, frobeniusPerronDim_tensorObj,
    Functor.frobeniusPerronDim_obj (leftFactor k C D),
    Functor.frobeniusPerronDim_obj (rightFactor k C D)]

/-- Every matrix-envelope object's dimension is the sum of the dimensions of its pure pairs. -/
theorem frobeniusPerronDim_family (M : DeligneProduct k C D) :
    frobeniusPerronDim.{s} k M =
      ∑ i : M.ι, frobeniusPerronDim.{s₁} k (M.X i).fst * frobeniusPerronDim.{s₂} k (M.X i).snd := by
  rw [frobeniusPerronDim_eq_of_iso k M.isoBiproductEmbedding, frobeniusPerronDim_biproduct]
  apply Finset.sum_congr rfl
  intro i _
  exact frobeniusPerronDim_bifunctor_obj_obj k C D (M.X i).fst (M.X i).snd

/-- Under the simple-class comparison, the dimension of a representative is the product
of the dimensions of the factor representatives. -/
theorem frobeniusPerronDim_simpleClassesEquiv_repr (p : SimpleClasses C × SimpleClasses D) :
    frobeniusPerronDim.{s} k ((simpleClassesEquiv k C D p).repr) =
      frobeniusPerronDim.{s₁} k p.1.repr * frobeniusPerronDim.{s₂} k p.2.repr :=
  (frobeniusPerronDim_eq_of_iso k (nonempty_iso_simpleClassesEquiv_repr p).some).trans
    (frobeniusPerronDim_bifunctor_obj_obj k C D p.1.repr p.2.repr)

/-- For a simple class of the product, both factor dimensions can be read from the inverse
simple-class equivalence. -/
theorem frobeniusPerronDim_repr (S : SimpleClasses (DeligneProduct k C D)) :
    frobeniusPerronDim.{s} k S.repr =
      frobeniusPerronDim.{s₁} k ((simpleClassesEquiv k C D).symm S).1.repr *
        frobeniusPerronDim.{s₂} k ((simpleClassesEquiv k C D).symm S).2.repr := by
  simpa only [Equiv.apply_symm_apply] using
    frobeniusPerronDim_simpleClassesEquiv_repr k C D ((simpleClassesEquiv k C D).symm S)

end Object

variable [Fintype (SimpleClasses C)] [Fintype (SimpleClasses D)]
  [Fintype (SimpleClasses (DeligneProduct k C D))]

/-- The global Frobenius–Perron dimension of a fusion Deligne product is multiplicative. -/
theorem _root_.TauCeti.frobeniusPerronGlobalDim_deligneProduct :
    frobeniusPerronGlobalDim.{s} k (DeligneProduct k C D) =
      frobeniusPerronGlobalDim.{s₁} k C * frobeniusPerronGlobalDim.{s₂} k D := by
  simp only [frobeniusPerronGlobalDim_def]
  rw [← (simpleClassesEquiv k C D).sum_comp]
  simp only [frobeniusPerronDim_simpleClassesEquiv_repr, mul_pow]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

end

end TauCeti.DeligneProduct
