/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Antilinear
public import TauCeti.Analysis.InnerProductSpace.Category.Dimension
public import TauCeti.Analysis.InnerProductSpace.Dual.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Standard duality of finite-dimensional Hilbert spaces

The dual of a finite-dimensional Hilbert space `X` in `TauCeti.FDHilbertCat 𝕜` is its dual Hilbert
space `X* = StrongDual 𝕜 X`. The cup `𝟙 ⟶ X ⊗ X*` sends `1` to `∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`, for any
orthonormal basis `b`, and the cap `X* ⊗ X ⟶ 𝟙` is `φ ⊗ x ↦ φ x`. They solve the conjugate
equations, and make `FDHilbertCat 𝕜` a rigid category. The left dual is the same space `X*`, with
the daggers of the cap and the cup as cup and cap.

Both closures of an endomorphism are its linear trace, so this solution is standard, and the squared
norms of the cup and the cap are the Hilbert dimension of `X`. Over `ℂ` the Hilbert dimension is
therefore the intrinsic dimension. The mate of `f : X ⟶ Y` is the transpose `φ ↦ φ ∘ f`, whose
matrix in dual orthonormal bases is the transposed matrix of `f`.

The canonical comparison `Y* ⊗ X* ≅ (X ⊗ Y)*` sends `ψ ⊗ φ` to the functional
`x ⊗ y ↦ φ x * ψ y`, and `⟪y, ·⟫ ⊗ ⟪x, ·⟫` to `⟪x ⊗ y, ·⟫`.

## Main declarations

* `TauCeti.FDHilbertCat.dual`: the dual Hilbert space as an object.
* `TauCeti.FDHilbertCat.exactPairing`, `TauCeti.FDHilbertCat.rigidCategory`: the duality of `X`
  and `X*`, and the rigid structure.
* `OrthonormalBasis.coevaluation_hom_apply_one_eq_sum`, `StrongDual.evaluation_hom_tmul`:
  the cup and the cap.
* `TauCeti.FDHilbertCat.hom_apply_apply_of_whiskerRight_evaluation`,
  `StrongDual.tensor_evaluation_hom_tmul`: arrows into `X*` from their composites with
  the cap, and the cap of a tensor product.
* `TauCeti.FDHilbertCat.dagger_coevaluation_hom_tmul`,
  `OrthonormalBasis.dagger_evaluation_hom_apply_one_eq_sum`: the daggers of the cup and the cap.
* `OrthonormalBasis.evaluation_comp_dagger_evaluation_hom_tmul`,
  `OrthonormalBasis.dagger_coevaluation_comp_coevaluation_hom_tmul`: the composites `ev† ev` and
  `coev coev†`.
* `TauCeti.FDHilbertCat.coevaluation_comp_whiskerRight_comp_dagger_coevaluation`,
  `TauCeti.FDHilbertCat.dagger_evaluation_comp_whiskerLeft_comp_evaluation`: closing an endomorphism
  on either side gives its trace.
* `TauCeti.FDHilbertCat.coevaluation_comp_dagger_coevaluation`,
  `TauCeti.FDHilbertCat.dagger_evaluation_comp_evaluation`: the two loop values are the Hilbert
  dimension.
* `TauCeti.FDHilbertCat.isStandard_exactPairing`: the pairing is standard.
* `TauCeti.FDHilbertCat.norm_coevaluation_sq`, `TauCeti.FDHilbertCat.norm_evaluation_sq`,
  `TauCeti.FDHilbertCat.intrinsicDimension_eq_finrank`: the squared norms and, over `ℂ`, the
  intrinsic dimension are the Hilbert dimension.
* `TauCeti.FDHilbertCat.rightAdjointMate_hom`, `TauCeti.FDHilbertCat.leftAdjointMate_hom`,
  `OrthonormalBasis.toMatrix_rightAdjointMate`: mates are transposes.
* `TauCeti.FDHilbertCat.leftAdjointMate_eq_rightAdjointMate`: the two mates agree.
* `StrongDual.rightDualTensorIso_inv_hom_tmul_apply_tmul`,
  `TauCeti.FDHilbertCat.rightDualTensorIso_inv_hom_innerSL_tmul_innerSL`,
  `TauCeti.FDHilbertCat.rightDualTensorIso_hom_hom_innerSL_tmul`: the tensor comparison.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Definition 3.21 (balanced duals).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module InnerProductSpace

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### The duality -/

/-- The dual Hilbert space of a finite-dimensional Hilbert space, as an object of
`FDHilbertCat 𝕜`. -/
abbrev dual (X : FDHilbertCat.{u, u} 𝕜) : FDHilbertCat.{u, u} 𝕜 := of 𝕜 (StrongDual 𝕜 X)

/-- The duality of a finite-dimensional Hilbert space `X` with its dual Hilbert space, given by the
Riesz isomorphism: the coevaluation sends `1` to `∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`, and the evaluation sends
`φ ⊗ x` to `φ x`. -/
instance exactPairing (X : FDHilbertCat.{u, u} 𝕜) : ExactPairing X (dual X) :=
  LinearEquiv.exactPairingFDHilbertCat (Y := dual X) (toDual 𝕜 X).toLinearEquiv

/-- The right dual of a finite-dimensional Hilbert space is its dual Hilbert space. -/
instance rightDual (X : FDHilbertCat.{u, u} 𝕜) : HasRightDual X := ⟨dual X⟩

/-- The left dual of a finite-dimensional Hilbert space is its dual Hilbert space, paired through
the daggers of the evaluation and the coevaluation. -/
instance leftDual (X : FDHilbertCat.{u, u} 𝕜) : HasLeftDual X where
  leftDual := dual X
  exact := (exactPairing X).dagger

/-- Finite-dimensional Hilbert spaces form a right rigid category. -/
instance rightRigidCategory : RightRigidCategory (FDHilbertCat.{u, u} 𝕜) where

/-- Finite-dimensional Hilbert spaces form a left rigid category. -/
instance leftRigidCategory : LeftRigidCategory (FDHilbertCat.{u, u} 𝕜) where

/-- Finite-dimensional Hilbert spaces form a rigid category, with the dual Hilbert space on both
sides. -/
instance rigidCategory : RigidCategory (FDHilbertCat.{u, u} 𝕜) where

/-- The chosen right dual is the dual Hilbert space. -/
@[simp] theorem rightDual_eq (X : FDHilbertCat.{u, u} 𝕜) : Xᘁ = dual X := (rfl)

/-- The chosen left dual is the dual Hilbert space. -/
@[simp] theorem leftDual_eq (X : FDHilbertCat.{u, u} 𝕜) :
    @HasLeftDual.leftDual _ _ _ X (leftDual X) = dual X := (rfl)

/-! ### The cup and the cap -/

variable (X : FDHilbertCat.{u, u} 𝕜)

/-- The coevaluation is the cup of the Riesz isomorphism. -/
-- Not a simp lemma: `simp` proves it by `LinearEquiv.exactPairingFDHilbertCat_coevaluation`.
theorem coevaluation_eq_cup :
    η_ X (dual X) = LinearMap.cup (X := X) (Y := dual X) (toDual 𝕜 X).toLinearEquiv.toLinearMap :=
  LinearEquiv.exactPairingFDHilbertCat_coevaluation (Y := dual X) (toDual 𝕜 X).toLinearEquiv

/-- The evaluation is the dagger of the cup of the inverse Riesz isomorphism. -/
-- Not a simp lemma: `simp` proves it by `LinearEquiv.exactPairingFDHilbertCat_evaluation`.
theorem evaluation_eq_dagger_cup :
    ε_ X (dual X) = dagger (LinearMap.cup (X := dual X) (Y := X)
      (toDual 𝕜 X).symm.toLinearEquiv.toLinearMap) :=
  LinearEquiv.exactPairingFDHilbertCat_evaluation (Y := dual X) (toDual 𝕜 X).toLinearEquiv

variable {X}

/-- The coevaluation in any orthonormal basis: it sends `1` to `∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`. -/
theorem _root_.OrthonormalBasis.coevaluation_hom_apply_one_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 X) :
    ((η_ X (dual X)).hom : 𝕜 →L[𝕜] X ⊗[𝕜] StrongDual 𝕜 X) 1 =
      ∑ i, b i ⊗ₜ[𝕜] innerSL 𝕜 (b i) := by
  rw [coevaluation_eq_cup]
  refine (b.cup_hom_apply_one_eq_sum (Y := dual X) _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, toDual_eq_innerSL]

/-- The evaluation sends `φ ⊗ x` to `φ x`. -/
-- Not a simp lemma: `simp` proves it by
-- `LinearEquiv.exactPairingFDHilbertCat_evaluation_hom_tmul`.
theorem _root_.StrongDual.evaluation_hom_tmul (φ : StrongDual 𝕜 X) (x : X) :
    ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ x) = φ x := by
  refine (LinearEquiv.exactPairingFDHilbertCat_evaluation_hom_tmul (Y := dual X)
    (toDual 𝕜 X).toLinearEquiv φ x).trans ?_
  rw [LinearIsometryEquiv.coe_symm_toLinearEquiv, toDual_symm_apply]

/-- An arrow `g : Z ⟶ X*` is determined by its composite with the evaluation of `X`: if
`g ▷ X ≫ ε_X = k`, then `g z` is the functional `x ↦ k (z ⊗ x)`. -/
theorem hom_apply_apply_of_whiskerRight_evaluation {Z : FDHilbertCat.{u, u} 𝕜} {g : Z ⟶ dual X}
    {k : Z ⊗ X ⟶ 𝟙_ (FDHilbertCat.{u, u} 𝕜)} (h : g ▷ X ≫ ε_ X (dual X) = k) (z : Z) (x : X) :
    (g.hom : Z →L[𝕜] StrongDual 𝕜 X) z x = (k.hom : Z ⊗[𝕜] X →L[𝕜] 𝕜) (z ⊗ₜ x) := by
  subst h
  -- The right-hand side is the evaluation at `g z ⊗ₜ x`, by `ContinuousLinearMap.rTensor_tmul`.
  exact (StrongDual.evaluation_hom_tmul ((g.hom : Z →L[𝕜] StrongDual 𝕜 X) z) x).symm

/-- A right action `g` on `X*` which the evaluation balances with a left action `l` on `X` is the
dual action: `(φ ⋅ q) x = φ (q ⋅ x)`. The object `Q` which acts need not be a monoid object. -/
theorem hom_tmul_apply_of_whiskerRight_evaluation {Q : FDHilbertCat.{u, u} 𝕜}
    {g : dual X ⊗ Q ⟶ dual X} {l : Q ⊗ X ⟶ X}
    (h : g ▷ X ≫ ε_ X (dual X) = (α_ (dual X) Q X).hom ≫ dual X ◁ l ≫ ε_ X (dual X))
    (φ : StrongDual 𝕜 X) (q : Q) (x : X) :
    (g.hom : StrongDual 𝕜 X ⊗[𝕜] Q →L[𝕜] StrongDual 𝕜 X) (φ ⊗ₜ q) x =
      φ ((l.hom : Q ⊗[𝕜] X →L[𝕜] X) (q ⊗ₜ x)) := by
  rw [hom_apply_apply_of_whiskerRight_evaluation h]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerLeft_hom,
    associator_hom_hom]
  -- The left side is the evaluation at `φ ⊗ₜ l (q ⊗ₜ x)`, by `assoc_tmul` and `lTensor_tmul`. These
  -- do not rewrite, since the goal applies the maps through `ConcreteCategory.hom`.
  exact StrongDual.evaluation_hom_tmul φ ((l.hom : Q ⊗[𝕜] X →L[𝕜] X) (q ⊗ₜ x))

/-- The evaluation of the tensor product of the pairings of `X` and `Y` sends
`(ψ ⊗ φ) ⊗ (x ⊗ y)` to `φ x * ψ y`. -/
@[simp↓] theorem _root_.StrongDual.tensor_evaluation_hom_tmul {Y : FDHilbertCat.{u, u} 𝕜}
    (ψ : StrongDual 𝕜 Y) (φ : StrongDual 𝕜 X) (x : X) (y : Y) :
    ((ε_ (X ⊗ Y : FDHilbertCat.{u, u} 𝕜) (dual Y ⊗ dual X : FDHilbertCat.{u, u} 𝕜)).hom :
      (dual Y ⊗ dual X : FDHilbertCat.{u, u} 𝕜) ⊗[𝕜] (X ⊗ Y : FDHilbertCat.{u, u} 𝕜) →L[𝕜] 𝕜)
        ((ψ ⊗ₜ[𝕜] φ : dual Y ⊗[𝕜] dual X) ⊗ₜ[𝕜] (x ⊗ₜ[𝕜] y : X ⊗[𝕜] Y)) = φ x * ψ y := by
  rw [ExactPairing.tensor_evaluation_eq_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerLeft_hom,
    whiskerRight_hom, associator_hom_hom, associator_inv_hom, leftUnitor_hom_hom]
  -- The same composite on plain tensor products, where the simp lemmas for pure tensors apply.
  have h {A B E F : Type u} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
      [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
      (a : A ⊗[𝕜] E →L[𝕜] 𝕜) (b : B ⊗[𝕜] F →L[𝕜] 𝕜) (ψ : B) (φ : A) (x : E) (y : F) :
      ((((b ∘L (lidIsometry 𝕜 F : 𝕜 ⊗[𝕜] F →L[𝕜] F).lTensor B) ∘L (a.rTensor F).lTensor B) ∘L
          ((assocIsometry 𝕜 A E F).symm : A ⊗[𝕜] (E ⊗[𝕜] F) →L[𝕜] _).lTensor B) ∘L
            (assocIsometry 𝕜 B A (E ⊗[𝕜] F) : (B ⊗[𝕜] A) ⊗[𝕜] (E ⊗[𝕜] F) →L[𝕜] _))
        ((ψ ⊗ₜ φ) ⊗ₜ (x ⊗ₜ y)) = a (φ ⊗ₜ x) * b (ψ ⊗ₜ y) := by simp
  -- This step only identifies carriers, as in `tensorObj_carrier` and `tensorUnit_carrier`: that of
  -- `X ⊗ Y` is `X ⊗[𝕜] Y`, that of `dual Y ⊗ dual X` is `dual Y ⊗[𝕜] dual X`, that of `𝟙_` is `𝕜`.
  exact (h ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜)
    ((ε_ Y (dual Y)).hom : StrongDual 𝕜 Y ⊗[𝕜] Y →L[𝕜] 𝕜) ψ φ x y).trans
    (congrArg₂ (· * ·) (StrongDual.evaluation_hom_tmul φ x) (StrongDual.evaluation_hom_tmul ψ y))

/-- The dagger of the coevaluation is the flipped evaluation: it sends `x ⊗ φ` to `φ x`. -/
@[simp↓] theorem dagger_coevaluation_hom_tmul (x : X) (φ : StrongDual 𝕜 X) :
    ((dagger (η_ X (dual X))).hom : X ⊗[𝕜] StrongDual 𝕜 X →L[𝕜] 𝕜) (x ⊗ₜ φ) = φ x := by
  rw [coevaluation_eq_cup]
  refine (LinearMap.dagger_cup_hom_tmul (Y := dual X) _ x φ).trans ?_
  rw [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, toDual_eq_innerSL,
    inner_innerSL_left]

/-- The dagger of the evaluation is the flipped coevaluation: it sends `1` to
`∑ᵢ ⟪bᵢ, ·⟫ ⊗ bᵢ`. -/
theorem _root_.OrthonormalBasis.dagger_evaluation_hom_apply_one_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 X) :
    ((dagger (ε_ X (dual X))).hom : 𝕜 →L[𝕜] StrongDual 𝕜 X ⊗[𝕜] X) 1 =
      ∑ i, innerSL 𝕜 (b i) ⊗ₜ[𝕜] b i := by
  rw [evaluation_eq_dagger_cup, dagger_dagger]
  refine (OrthonormalBasis.cup_hom_apply_one_eq_sum (X := dual X) b.strongDualBasis _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, b.strongDualBasis_apply,
    toDual_symm_innerSL]

/-- The composite `ev† ev`, in any orthonormal basis: it sends `φ ⊗ x` to
`φ x • ∑ᵢ ⟪bᵢ, ·⟫ ⊗ bᵢ`. -/
theorem _root_.OrthonormalBasis.evaluation_comp_dagger_evaluation_hom_tmul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 X) (φ : StrongDual 𝕜 X) (x : X) :
    ((ε_ X (dual X) ≫ dagger (ε_ X (dual X))).hom :
      StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] StrongDual 𝕜 X ⊗[𝕜] X) (φ ⊗ₜ x) =
      φ x • ∑ i, innerSL 𝕜 (b i) ⊗ₜ[𝕜] b i := by
  rw [ObjectProperty.FullSubcategory.comp_hom, ConcreteCategory.comp_apply,
    StrongDual.evaluation_hom_tmul, ← b.dagger_evaluation_hom_apply_one_eq_sum, ← map_smul,
    smul_eq_mul, mul_one]

/-- The composite `coev coev†`, in any orthonormal basis: it sends `x ⊗ φ` to
`φ x • ∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`. -/
theorem _root_.OrthonormalBasis.dagger_coevaluation_comp_coevaluation_hom_tmul {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι 𝕜 X) (x : X) (φ : StrongDual 𝕜 X) :
    ((dagger (η_ X (dual X)) ≫ η_ X (dual X)).hom :
      X ⊗[𝕜] StrongDual 𝕜 X →L[𝕜] X ⊗[𝕜] StrongDual 𝕜 X) (x ⊗ₜ φ) =
      φ x • ∑ i, b i ⊗ₜ[𝕜] innerSL 𝕜 (b i) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, ConcreteCategory.comp_apply,
    dagger_coevaluation_hom_tmul, ← b.coevaluation_hom_apply_one_eq_sum, ← map_smul, smul_eq_mul,
    mul_one]

/-! ### Closures, standardness and dimension -/

/-- Closing an endomorphism with the coevaluation and its dagger gives its linear trace. -/
theorem coevaluation_comp_whiskerRight_comp_dagger_coevaluation (f : X ⟶ X) :
    η_ X (dual X) ≫ f ▷ dual X ≫ dagger (η_ X (dual X)) =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [coevaluation_eq_cup, ← (toDual 𝕜 X).toLinearIsometry_toLinearMap]
  exact LinearIsometry.cup_comp_whiskerRight_comp_dagger_cup (Y := dual X)
    (toDual 𝕜 X).toLinearIsometry f

/-- Closing an endomorphism with the evaluation and its dagger gives its linear trace. -/
theorem dagger_evaluation_comp_whiskerLeft_comp_evaluation (f : X ⟶ X) :
    dagger (ε_ X (dual X)) ≫ dual X ◁ f ≫ ε_ X (dual X) =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [evaluation_eq_dagger_cup, dagger_dagger]
  exact LinearIsometryEquiv.cup_comp_whiskerLeft_comp_dagger_cup (Y := dual X) (toDual 𝕜 X).symm f

variable (X)

/-- The duality of a finite-dimensional Hilbert space with its dual Hilbert space is a standard
solution of the conjugate equations. -/
theorem isStandard_exactPairing : (exactPairing X).IsStandard :=
  LinearIsometryEquiv.isStandard_exactPairingFDHilbertCat (Y := dual X) (toDual 𝕜 X)

private theorem trace_id_hom :
    LinearMap.trace 𝕜 X ((𝟙 X : X ⟶ X).hom : X →L[𝕜] X).toLinearMap = finrank 𝕜 X := by
  rw [ObjectProperty.FullSubcategory.id_hom, HilbertCat.id_eq_id]
  exact LinearMap.trace_id 𝕜 X

/-- The loop value `coev† coev` of the duality of `X` is the Hilbert dimension of `X`. -/
theorem coevaluation_comp_dagger_coevaluation :
    η_ X (dual X) ≫ dagger (η_ X (dual X)) =
      (finrank 𝕜 X : 𝕜) • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  have h := coevaluation_comp_whiskerRight_comp_dagger_coevaluation (𝟙 X)
  rwa [id_whiskerRight, Category.id_comp, trace_id_hom] at h

/-- The loop value `ev ev†` of the duality of `X` is the Hilbert dimension of `X`. -/
theorem dagger_evaluation_comp_evaluation :
    dagger (ε_ X (dual X)) ≫ ε_ X (dual X) =
      (finrank 𝕜 X : 𝕜) • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [← (isStandard_exactPairing X).coevaluation_comp_dagger, coevaluation_comp_dagger_coevaluation]

/-- The squared norm of the coevaluation is the Hilbert dimension. -/
theorem norm_coevaluation_sq : ‖η_ X (dual X)‖ ^ 2 = finrank 𝕜 X := by
  rw [coevaluation_eq_cup, ← (toDual 𝕜 X).toLinearIsometry_toLinearMap]
  exact LinearIsometry.norm_cup_sq (Y := dual X) (toDual 𝕜 X).toLinearIsometry

/-- The squared norm of the evaluation is the Hilbert dimension. -/
theorem norm_evaluation_sq : ‖ε_ X (dual X)‖ ^ 2 = finrank 𝕜 X := by
  rw [evaluation_eq_dagger_cup, LinearMap.norm_dagger_cup, LinearIsometryEquiv.toLinearEquiv_symm,
    (toDual 𝕜 X).norm_symm_cupVector, ← (toDual 𝕜 X).toLinearIsometry_toLinearMap,
    (toDual 𝕜 X).toLinearIsometry.norm_cupVector_sq]

/-- The intrinsic dimension of a finite-dimensional complex Hilbert space, the infimum of the norm
products of the solutions of its conjugate equations, is its Hilbert dimension. -/
@[simp] theorem intrinsicDimension_eq_finrank (X : FDHilbertCat.{0, 0} ℂ) :
    intrinsicDimension X = finrank ℂ X := by
  refine le_antisymm ?_ ((𝟭 (FDHilbertCat.{0, 0} ℂ)).finrank_obj_le_intrinsicDimension X)
  refine (exactPairing X).intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation.trans_eq ?_
  rw [← (isStandard_exactPairing X).norm_coevaluation_eq_norm_evaluation, ← sq,
    norm_coevaluation_sq]

/-! ### Mates -/

variable {X} {Y : FDHilbertCat.{u, u} 𝕜}

/-- The dagger of the coevaluation is the evaluation precomposed with the flip. -/
private theorem dagger_coevaluation_hom_tmul_eq (x : X) (φ : StrongDual 𝕜 X) :
    ((dagger (η_ X (dual X))).hom : X ⊗[𝕜] StrongDual 𝕜 X →L[𝕜] 𝕜) (x ⊗ₜ φ) =
      ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ x) :=
  (dagger_coevaluation_hom_tmul x φ).trans (StrongDual.evaluation_hom_tmul φ x).symm

/-- A map `g : Y* → X*` with `ε_X ∘ (g ⊗ 1) = ε_Y ∘ (1 ⊗ f)` is the transpose of `f`. -/
private theorem eq_precomp_of_forall_evaluation {f : X →L[𝕜] Y}
    {g : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X} (h : ∀ (φ : StrongDual 𝕜 Y) (x : X),
      ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (g φ ⊗ₜ x) =
        ((ε_ Y (dual Y)).hom : StrongDual 𝕜 Y ⊗[𝕜] Y →L[𝕜] 𝕜) (φ ⊗ₜ f x)) :
    g = ContinuousLinearMap.precomp 𝕜 f :=
  ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun x ↦
    (StrongDual.evaluation_hom_tmul (g φ) x).symm.trans
      ((h φ x).trans (StrongDual.evaluation_hom_tmul φ (f x)))

/-- The mate of `f` is its transpose `φ ↦ φ ∘ f`. -/
@[simp] theorem rightAdjointMate_hom (f : X ⟶ Y) :
    (fᘁ).hom = ContinuousLinearMap.precomp 𝕜 (f.hom : X →L[𝕜] Y) := by
  have h := congrArg InducedCategory.Hom.hom (rightAdjointMate_comp_evaluation f)
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerRight_hom,
    whiskerLeft_hom] at h
  -- Both sides of `h` send `φ ⊗ₜ x` to the two evaluations, by `rTensor_tmul` and `lTensor_tmul`.
  exact eq_precomp_of_forall_evaluation fun φ x ↦ congr($h (φ ⊗ₜ x))

/-- The mate of `f` for the left duals is also its transpose `φ ↦ φ ∘ f`. -/
-- Not a simp lemma: `simp` proves it by `leftAdjointMate_eq_rightAdjointMate` and
-- `rightAdjointMate_hom`.
theorem leftAdjointMate_hom (f : X ⟶ Y) :
    (@leftAdjointMate _ _ _ X Y (leftDual X) (leftDual Y) f).hom =
      ContinuousLinearMap.precomp 𝕜 (f.hom : X →L[𝕜] Y) := by
  -- The left duals are paired by `(exactPairing _).dagger`, whose evaluation is the dagger of the
  -- coevaluation of `exactPairing _`.
  have hf : X ◁ @leftAdjointMate _ _ _ X Y (leftDual X) (leftDual Y) f ≫
      dagger (η_ X (dual X)) = f ▷ dual Y ≫ dagger (η_ Y (dual Y)) := by
    rw [← ExactPairing.dagger_evaluation (exactPairing X),
      ← ExactPairing.dagger_evaluation (exactPairing Y)]
    exact @leftAdjointMate_comp_evaluation _ _ _ X Y (leftDual X) (leftDual Y) f
  have h := congrArg InducedCategory.Hom.hom hf
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerRight_hom,
    whiskerLeft_hom] at h
  -- `h` compares the flipped evaluations at `x ⊗ₜ φ`, by `lTensor_tmul` and `rTensor_tmul`.
  exact eq_precomp_of_forall_evaluation fun φ x ↦
    (dagger_coevaluation_hom_tmul_eq x _).symm.trans
      ((congr($h (x ⊗ₜ φ))).trans (dagger_coevaluation_hom_tmul_eq _ φ))

/-- The mates of `f` for the left and for the right duals agree. -/
@[simp] theorem leftAdjointMate_eq_rightAdjointMate (f : X ⟶ Y) :
    @leftAdjointMate _ _ _ X Y (leftDual X) (leftDual Y) f = fᘁ := by
  ext1
  exact (leftAdjointMate_hom f).trans (rightAdjointMate_hom f).symm

/-- In dual orthonormal bases the matrix of the mate of `f` is the transposed matrix of `f`. -/
theorem _root_.OrthonormalBasis.toMatrix_rightAdjointMate {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (b : OrthonormalBasis ι 𝕜 X)
    (c : OrthonormalBasis κ 𝕜 Y) (f : X ⟶ Y) :
    LinearMap.toMatrix c.strongDualBasis.toBasis b.strongDualBasis.toBasis
        ((fᘁ).hom : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).toLinearMap =
      (LinearMap.toMatrix b.toBasis c.toBasis (f.hom : X →L[𝕜] Y).toLinearMap).transpose := by
  have h (T : X →L[𝕜] Y) (i : ι) (j : κ) :
      LinearMap.toMatrix c.strongDualBasis.toBasis b.strongDualBasis.toBasis
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).toLinearMap i j =
        LinearMap.toMatrix b.toBasis c.toBasis T.toLinearMap j i := by
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  rw [rightAdjointMate_hom]
  ext i j
  exact h _ i j

/-! ### The tensor comparison -/

/-- The inverse tensor comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*` sends `ψ ⊗ φ` to the functional
`x ⊗ y ↦ φ x * ψ y`. -/
@[simp↓] theorem _root_.StrongDual.rightDualTensorIso_inv_hom_tmul_apply_tmul
    (ψ : StrongDual 𝕜 Y) (φ : StrongDual 𝕜 X) (x : X) (y : Y) :
    DFunLike.coe (F := StrongDual 𝕜 (X ⊗[𝕜] Y))
      (((rightDualTensorIso X Y).inv.hom : dual Y ⊗[𝕜] dual X →L[𝕜] StrongDual 𝕜 (X ⊗[𝕜] Y))
        (ψ ⊗ₜ[𝕜] φ)) (x ⊗ₜ[𝕜] y) = φ x * ψ y :=
  (hom_apply_apply_of_whiskerRight_evaluation (X := X ⊗ Y) (Z := dual Y ⊗ dual X)
    (rightDualTensorIso_inv_whiskerRight_evaluation X Y) (ψ ⊗ₜ[𝕜] φ) (x ⊗ₜ[𝕜] y)).trans
    (StrongDual.tensor_evaluation_hom_tmul ψ φ x y)

/-- The inverse tensor comparison `Y* ⊗ X* ⟶ (X ⊗ Y)*` sends `⟪y, ·⟫ ⊗ ⟪x, ·⟫` to
`⟪x ⊗ y, ·⟫`. -/
@[simp↓] theorem rightDualTensorIso_inv_hom_innerSL_tmul_innerSL (x : X) (y : Y) :
    ((rightDualTensorIso X Y).inv.hom : dual Y ⊗[𝕜] dual X →L[𝕜] StrongDual 𝕜 (X ⊗[𝕜] Y))
      (innerSL 𝕜 y ⊗ₜ[𝕜] innerSL 𝕜 x) = innerSL 𝕜 (x ⊗ₜ[𝕜] y) := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x' y' ↦ ?_)
  refine (StrongDual.rightDualTensorIso_inv_hom_tmul_apply_tmul _ _ x' y').trans ?_
  simp

/-- The tensor comparison `(X ⊗ Y)* ⟶ Y* ⊗ X*` sends `⟪x ⊗ y, ·⟫` to `⟪y, ·⟫ ⊗ ⟪x, ·⟫`. -/
@[simp↓] theorem rightDualTensorIso_hom_hom_innerSL_tmul (x : X) (y : Y) :
    ((rightDualTensorIso X Y).hom.hom : StrongDual 𝕜 (X ⊗[𝕜] Y) →L[𝕜] dual Y ⊗[𝕜] dual X)
      (innerSL 𝕜 (x ⊗ₜ[𝕜] y)) = innerSL 𝕜 y ⊗ₜ[𝕜] innerSL 𝕜 x := by
  rw [← rightDualTensorIso_inv_hom_innerSL_tmul_innerSL]
  exact Iso.inv_hom_id_apply (rightDualTensorIso X Y) _

end TauCeti.FDHilbertCat
