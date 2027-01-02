/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Matrix
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Comap
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Pairing

/-!
# Row and column vectors over the matrix Q-system

Let `n` be a nonempty finite type with `N` elements, and let `Q` be the Q-system `M_n(𝕜)` in
`TauCeti.FDHilbertCat 𝕜`, `TauCeti.FDHilbertCat.matrixQSystem`: the matrix algebra with the inner
product `⟪a, b⟫ = N⁻¹ Tr(a* b)`, unit `N` times the identity matrix and multiplication
`a ⊗ b ↦ N⁻¹ • a b`. The column vectors `𝕜ⁿ` are a left `Q`-module by `a ⊗ v ↦ N⁻¹ • a v`, and the
row vectors, that is the functionals on `𝕜ⁿ`, are a right `Q`-module by `φ ⊗ a ↦ N⁻¹ • φ a`. The
factors `N⁻¹` are those of the multiplication of `Q`.

These are the two bimodules of the duality of `𝕜ⁿ` with its dual, normalized so that the evaluation
is a coisometry, restricted along the unitary isomorphism of Q-systems `M_n(𝕜) ≅ 𝕜ⁿ ⊗ (𝕜ⁿ)*`.
So they are dagger Frobenius bimodules, the balanced projector sends `φ ⊗ v` to
`N⁻¹ φ v • ∑ᵢ ⟪eᵢ, ·⟫ ⊗ eᵢ`, and the evaluation `φ ⊗ v ↦ φ v` is a split coequalizer of the two
actions of `Q`: the relative tensor product of the rows and the columns over `M_n(𝕜)` is `𝕜`. The
balanced projector has rank `1`, on a space of dimension `N ^ 2`.

## Main declarations

* `TauCeti.FDHilbertCat.matrixColumn`, `TauCeti.FDHilbertCat.matrixRow`: the bimodules of column
  and of row vectors, with actions `Matrix.matrixColumn_actLeft_hom_tmul` and
  `StrongDual.matrixRow_actRight_hom_tmul_apply`.
* `TauCeti.FDHilbertCat.matrixColumn_def`, `TauCeti.FDHilbertCat.matrixRow_def`: they are the
  bimodules of the normalized duality, restricted along the splitting of `M_n(𝕜)`.
* `TauCeti.FDHilbertCat.balancedProjector_matrixRow_matrixColumn`: the balanced projector.
* `TauCeti.FDHilbertCat.finrank_range_balancedProjector_matrixRow_matrixColumn`: its rank is `1`.
* `TauCeti.FDHilbertCat.isSplitCoequalizerMatrixEvaluation`: the evaluation is a split coequalizer
  of the two actions, with right section `N⁻¹ ev†`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module Limits
open scoped MonObj Matrix

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### Row and column vectors -/

variable (𝕜) (n : Type u) [Fintype n] [DecidableEq n] [Nonempty n]

/-- The column vectors `𝕜ⁿ` as a left module over the matrix Q-system. -/
@[expose, implicit_reducible, simps! X]
def matrixColumn : Bimod (matrixQSystem 𝕜 n) (Mon.mk (𝟙_ (FDHilbertCat.{u, u} 𝕜))) :=
  (Bimod.comap (P' := matrixQSystem 𝕜 n) (P := (normalizedEuclideanPairing 𝕜 n).mon)
    (tensorDualIsoMatrix 𝕜 n).inv (𝟙 _)).obj (normalizedEuclideanPairing 𝕜 n).leftBimod

/-- The row vectors, that is the functionals on `𝕜ⁿ`, as a right module over the matrix
Q-system. -/
@[expose, implicit_reducible, simps! X]
def matrixRow : Bimod (Mon.mk (𝟙_ (FDHilbertCat.{u, u} 𝕜))) (matrixQSystem 𝕜 n) :=
  (Bimod.comap (Q' := matrixQSystem 𝕜 n) (Q := (normalizedEuclideanPairing 𝕜 n).mon)
    (𝟙 _) (tensorDualIsoMatrix 𝕜 n).inv).obj (normalizedEuclideanPairing 𝕜 n).rightBimod

/-- The column vectors are the bimodule `𝕜ⁿ` of the normalized duality, restricted along the
splitting of the matrix Q-system. -/
theorem matrixColumn_def : matrixColumn 𝕜 n =
    (Bimod.comap (P' := matrixQSystem 𝕜 n) (P := (normalizedEuclideanPairing 𝕜 n).mon)
      (tensorDualIsoMatrix 𝕜 n).inv (𝟙 _)).obj (normalizedEuclideanPairing 𝕜 n).leftBimod := (rfl)

/-- The row vectors are the bimodule `(𝕜ⁿ)*` of the normalized duality, restricted along the
splitting of the matrix Q-system. -/
theorem matrixRow_def : matrixRow 𝕜 n =
    (Bimod.comap (Q' := matrixQSystem 𝕜 n) (Q := (normalizedEuclideanPairing 𝕜 n).mon)
      (𝟙 _) (tensorDualIsoMatrix 𝕜 n).inv).obj (normalizedEuclideanPairing 𝕜 n).rightBimod := (rfl)

/-- The matrix Q-system acts on the column vectors through its splitting `𝕜ⁿ ⊗ (𝕜ⁿ)*`. -/
theorem matrixColumn_actLeft : (matrixColumn 𝕜 n).actLeft =
    (tensorDualIsoMatrix 𝕜 n).inv ▷ euclidean 𝕜 n ≫
      (normalizedEuclideanPairing 𝕜 n).leftBimod.actLeft := (rfl)

/-- The matrix Q-system acts on the row vectors through its splitting `𝕜ⁿ ⊗ (𝕜ⁿ)*`. -/
theorem matrixRow_actRight : (matrixRow 𝕜 n).actRight =
    dual (euclidean 𝕜 n) ◁ (tensorDualIsoMatrix 𝕜 n).inv ≫
      (normalizedEuclideanPairing 𝕜 n).rightBimod.actRight := (rfl)

/-- The column vectors are a dagger Frobenius bimodule over the matrix Q-system. -/
instance daggerFrobeniusBimod_matrixColumn : DaggerFrobeniusBimod (matrixColumn 𝕜 n) := by
  rw [matrixColumn_def]
  infer_instance

/-- The row vectors are a dagger Frobenius bimodule over the matrix Q-system. -/
instance daggerFrobeniusBimod_matrixRow : DaggerFrobeniusBimod (matrixRow 𝕜 n) := by
  rw [matrixRow_def]
  infer_instance

variable {𝕜 n}

/-- The left action on column vectors before the identification of `M_n(𝕜)` with
`𝕜ⁿ ⊗ (𝕜ⁿ)*`. -/
private theorem leftBimod_actLeft_hom_tmul
    (t : EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (w : EuclideanSpace 𝕜 n) :
    ((normalizedEuclideanPairing 𝕜 n).leftBimod.actLeft.hom :
      (EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n)) ⊗[𝕜] EuclideanSpace 𝕜 n →L[𝕜]
        EuclideanSpace 𝕜 n) (t ⊗ₜ w) =
      (Fintype.card n : 𝕜)⁻¹ • WithLp.toLp 2 (ofMatrix.symm
        (((tensorDualIsoMatrix 𝕜 n).hom.hom : EuclideanSpace 𝕜 n ⊗[𝕜]
          StrongDual 𝕜 (EuclideanSpace 𝕜 n) →L[𝕜] matrix 𝕜 n) t) *ᵥ w.ofLp) := by
  induction t with
  | add t₁ t₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add, h₁, h₂, Matrix.add_mulVec, WithLp.toLp_add,
      smul_add]
  | tmul v φ =>
    have hs := RCLike.val_inv_ofRealSqrtUnit 𝕜 (d := Fintype.card n)
      (Nat.cast_pos.2 Fintype.card_pos)
    rw [RCLike.ofReal_natCast] at hs
    rw [v.tensorDualIsoMatrix_hom_hom_tmul_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp, smul_smul,
      ← mul_assoc, ← hs]
    -- The vectors of `euclidean 𝕜 n` are those of `EuclideanSpace 𝕜 n`, by `of_carrier`.
    exact exactPairing_rescale_leftBimod_actLeft_hom_tmul (euclidean 𝕜 n) _ v w φ

/-- The matrix Q-system acts on column vectors by `a ⊗ v ↦ N⁻¹ • a v`. -/
@[simp↓] theorem _root_.Matrix.matrixColumn_actLeft_hom_tmul (a : Matrix n n 𝕜)
    (v : EuclideanSpace 𝕜 n) :
    ((matrixColumn 𝕜 n).actLeft.hom : matrix 𝕜 n ⊗[𝕜] EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)
      (ofMatrix a ⊗ₜ v) = (Fintype.card n : 𝕜)⁻¹ • WithLp.toLp 2 (a *ᵥ v.ofLp) := by
  rw [matrixColumn_actLeft]
  -- By `rTensor_tmul`, which does not rewrite: the goal applies the map through
  -- `ConcreteCategory.hom`.
  refine (leftBimod_actLeft_hom_tmul (((tensorDualIsoMatrix 𝕜 n).inv.hom : matrix 𝕜 n →L[𝕜]
    EuclideanSpace 𝕜 n ⊗[𝕜] StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (ofMatrix a)) v).trans ?_
  have h : ((tensorDualIsoMatrix 𝕜 n).hom.hom : EuclideanSpace 𝕜 n ⊗[𝕜]
      StrongDual 𝕜 (EuclideanSpace 𝕜 n) →L[𝕜] matrix 𝕜 n)
        (((tensorDualIsoMatrix 𝕜 n).inv.hom : matrix 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n ⊗[𝕜]
          StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (ofMatrix a)) = ofMatrix a := by
    rw [← ConcreteCategory.comp_apply, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, ConcreteCategory.id_apply]
  rw [h, LinearEquiv.symm_apply_apply]

/-! ### The balanced projector -/

variable (𝕜 n)

/-- The balanced projector of the row and the column vectors over the matrix Q-system is
`N⁻¹ ev† ev`, for the evaluation `ev : φ ⊗ v ↦ φ v`. -/
theorem balancedProjector_matrixRow_matrixColumn :
    Bimod.balancedProjector (matrixRow 𝕜 n) (matrixColumn 𝕜 n) =
      (Fintype.card n : 𝕜)⁻¹ • (euclideanEvaluation 𝕜 n ≫ dagger (euclideanEvaluation 𝕜 n)) := by
  have h : Bimod.balancedProjector (normalizedEuclideanPairing 𝕜 n).rightBimod
      (normalizedEuclideanPairing 𝕜 n).leftBimod =
        (Fintype.card n : 𝕜)⁻¹ • (euclideanEvaluation 𝕜 n ≫ dagger (euclideanEvaluation 𝕜 n)) := by
    rw [ExactPairing.balancedProjector_rightBimod_leftBimod, ExactPairing.rescale_evaluation,
      dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, Units.val_inv_eq_inv_val,
      star_inv₀, ← mul_inv, mul_comm, RCLike.star_ofRealSqrtUnit_mul_self, RCLike.ofReal_natCast]
  -- The two bimodules are restrictions of scalars by `matrixRow_def` and `matrixColumn_def`. These
  -- do not rewrite here, since the type of the right side also depends on the bimodules.
  exact (Bimod.balancedProjector_comap _ _ _ _ _).trans h

/-- **Rows times columns over the matrix Q-system.** The evaluation `φ ⊗ v ↦ φ v` is a split
coequalizer of the two actions of `M_n(𝕜)` on the tensor product of the row and the column vectors,
so their relative tensor product is `𝕜`. The right section is `N⁻¹ ev†`, which sends `1` to
`N⁻¹ ∑ᵢ ⟪eᵢ, ·⟫ ⊗ eᵢ` by `OrthonormalBasis.dagger_evaluation_hom_apply_one_eq_sum`. -/
def isSplitCoequalizerMatrixEvaluation :
    IsSplitCoequalizer ((matrixRow 𝕜 n).actRight ▷ (matrixColumn 𝕜 n).X)
      ((α_ (matrixRow 𝕜 n).X (matrixQSystem 𝕜 n).X (matrixColumn 𝕜 n).X).hom ≫
        (matrixRow 𝕜 n).X ◁ (matrixColumn 𝕜 n).actLeft)
      (euclideanEvaluation 𝕜 n) :=
  Bimod.isSplitCoequalizerOfBalancedProjector (matrixRow 𝕜 n) (matrixColumn 𝕜 n) _
    ((Fintype.card n : 𝕜)⁻¹ • dagger (euclideanEvaluation 𝕜 n))
    (inv_card_smul_dagger_euclideanEvaluation_comp 𝕜 n)
    (by rw [balancedProjector_matrixRow_matrixColumn, Linear.comp_smul])

/-- The right section of `isSplitCoequalizerMatrixEvaluation` is `N⁻¹ ev†`. -/
@[simp]
theorem isSplitCoequalizerMatrixEvaluation_rightSection :
    (isSplitCoequalizerMatrixEvaluation 𝕜 n).rightSection =
      (Fintype.card n : 𝕜)⁻¹ • dagger (euclideanEvaluation 𝕜 n) :=
  Bimod.isSplitCoequalizerOfBalancedProjector_rightSection _ _ _ _ _ _

/-- The left section of `isSplitCoequalizerMatrixEvaluation` is `1 ⊗ λ†`, for the left action `λ` on
the column vectors. -/
theorem isSplitCoequalizerMatrixEvaluation_leftSection :
    (isSplitCoequalizerMatrixEvaluation 𝕜 n).leftSection =
      (matrixRow 𝕜 n).X ◁ dagger (matrixColumn 𝕜 n).actLeft ≫
        (α_ (matrixRow 𝕜 n).X (matrixQSystem 𝕜 n).X (matrixColumn 𝕜 n).X).inv := by
  rw [DaggerFrobeniusBimod.dagger_actLeft]
  -- By definition of `isSplitCoequalizerMatrixEvaluation`.
  exact Bimod.isSplitCoequalizerOfBalancedProjector_leftSection _ _ _ _ _ _

/-- The tensor product of the row and the column vectors has dimension `N ^ 2`. -/
theorem finrank_matrixRow_tensor_matrixColumn :
    finrank 𝕜 ((matrixRow 𝕜 n).X ⊗ (matrixColumn 𝕜 n).X : FDHilbertCat.{u, u} 𝕜) =
      Fintype.card n ^ 2 := by
  -- The vectors of this object are those of `StrongDual 𝕜 (EuclideanSpace 𝕜 n) ⊗[𝕜]
  -- EuclideanSpace 𝕜 n`, by `tensorObj_carrier`, `matrixRow_X` and `matrixColumn_X`. These do not
  -- rewrite, since the module structure depends on the type.
  refine (Module.finrank_tensorProduct (R := 𝕜) (S := 𝕜)
    (M := StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (M' := EuclideanSpace 𝕜 n)).trans ?_
  rw [finrank_eq_card_basis (EuclideanSpace.basisFun n 𝕜).strongDualBasis.toBasis,
    finrank_euclideanSpace, sq]

/-- The balanced projector of the row and the column vectors over the matrix Q-system has
one-dimensional range. -/
theorem finrank_range_balancedProjector_matrixRow_matrixColumn :
    finrank 𝕜 (LinearMap.range ((Bimod.balancedProjector (matrixRow 𝕜 n) (matrixColumn 𝕜 n)).hom :
      ((matrixRow 𝕜 n).X ⊗ (matrixColumn 𝕜 n).X : FDHilbertCat.{u, u} 𝕜) →L[𝕜]
        ((matrixRow 𝕜 n).X ⊗ (matrixColumn 𝕜 n).X : FDHilbertCat.{u, u} 𝕜)).toLinearMap) = 1 := by
  -- The projector is `s ∘ r` for the evaluation `r` and its section `s = N⁻¹ ev†`.
  have h (c : 𝕜) : ((euclideanEvaluation 𝕜 n).hom :
      (dual (euclidean 𝕜 n) ⊗ euclidean 𝕜 n : FDHilbertCat.{u, u} 𝕜) →L[𝕜] 𝕜)
        ((((Fintype.card n : 𝕜)⁻¹ • dagger (euclideanEvaluation 𝕜 n)).hom :
          𝕜 →L[𝕜] (dual (euclidean 𝕜 n) ⊗ euclidean 𝕜 n : FDHilbertCat.{u, u} 𝕜)) c) = c := by
    rw [← ConcreteCategory.comp_apply, ← ObjectProperty.FullSubcategory.comp_hom,
      inv_card_smul_dagger_euclideanEvaluation_comp, ObjectProperty.FullSubcategory.id_hom,
      ConcreteCategory.id_apply]
  simp only [HilbertCat.hom_eq] at h
  rw [balancedProjector_matrixRow_matrixColumn, ← Linear.comp_smul,
    ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (Function.LeftInverse.surjective h))]
  -- The vectors of `𝟙_` are the scalars, by `tensorUnit_carrier`. This does not rewrite, since the
  -- module structure depends on the type.
  exact (LinearMap.finrank_range_of_inj (Function.LeftInverse.injective h)).trans (finrank_self 𝕜)

variable {𝕜 n}

/-- The matrix Q-system acts on row vectors, regarded as functionals on column vectors, by
`φ ⊗ a ↦ N⁻¹ • φ a`. This is the dual of the action on column vectors, since the evaluation is
balanced. -/
@[simp↓] theorem _root_.StrongDual.matrixRow_actRight_hom_tmul_apply
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (a : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    DFunLike.coe (F := StrongDual 𝕜 (EuclideanSpace 𝕜 n))
      (((matrixRow 𝕜 n).actRight.hom : StrongDual 𝕜 (EuclideanSpace 𝕜 n) ⊗[𝕜] matrix 𝕜 n →L[𝕜]
        StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (φ ⊗ₜ ofMatrix a)) v =
      (Fintype.card n : 𝕜)⁻¹ * φ (WithLp.toLp 2 (a *ᵥ v.ofLp)) := by
  rw [hom_tmul_apply_of_whiskerRight_evaluation (X := euclidean 𝕜 n) (Q := matrix 𝕜 n)
    ((isSplitCoequalizerMatrixEvaluation 𝕜 n).condition.trans (Category.assoc _ _ _)),
    a.matrixColumn_actLeft_hom_tmul v, map_smul, smul_eq_mul]

/-- The balanced projector of the row and the column vectors over the matrix Q-system sends `φ ⊗ v`
to `N⁻¹ φ v • ∑ᵢ ⟪eᵢ, ·⟫ ⊗ eᵢ`. -/
@[simp↓] theorem _root_.StrongDual.balancedProjector_matrixRow_matrixColumn_hom_tmul
    (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 n)) (v : EuclideanSpace 𝕜 n) :
    ((Bimod.balancedProjector (matrixRow 𝕜 n) (matrixColumn 𝕜 n)).hom :
      StrongDual 𝕜 (EuclideanSpace 𝕜 n) ⊗[𝕜] EuclideanSpace 𝕜 n →L[𝕜]
        StrongDual 𝕜 (EuclideanSpace 𝕜 n) ⊗[𝕜] EuclideanSpace 𝕜 n) (φ ⊗ₜ v) =
      ((Fintype.card n : 𝕜)⁻¹ * φ v) • ∑ i, innerSL 𝕜 (EuclideanSpace.basisFun n 𝕜 i) ⊗ₜ[𝕜]
        EuclideanSpace.basisFun n 𝕜 i := by
  rw [balancedProjector_matrixRow_matrixColumn, smul_hom_apply, mul_smul,
    (EuclideanSpace.basisFun n 𝕜).evaluation_comp_dagger_evaluation_hom_tmul
      (X := euclidean 𝕜 n) φ v]

end TauCeti.FDHilbertCat
