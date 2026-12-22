/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Antilinear
public import TauCeti.Analysis.InnerProductSpace.Category.Dimension
public import TauCeti.Analysis.InnerProductSpace.Dual.InnerProduct

/-!
# Standard duality of finite-dimensional Hilbert spaces

The dual of a finite-dimensional Hilbert space `X` in `TauCeti.FDHilbertCat 𝕜` is its dual Hilbert
space `X* = StrongDual 𝕜 X`. The cup `𝟙 ⟶ X ⊗ X*` sends `1` to `∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`, for any
orthonormal basis `b`, and the cap `X* ⊗ X ⟶ 𝟙` is `φ ⊗ x ↦ φ x`. They solve the conjugate
equations, and make `FDHilbertCat 𝕜` a rigid category. The left dual is the same space `X*`, with
the daggers of the cap and the cup as cup and cap.

Both closures of an endomorphism are its linear trace, so this solution is standard, and the
squared norms of the cup and the cap are the Hilbert dimension of `X`. Over `ℂ` the Hilbert
dimension is therefore the intrinsic dimension. The mate of `f : X ⟶ Y` is the transpose
`φ ↦ φ ∘ f`, whose matrix in dual orthonormal bases is the transposed matrix of `f`, and taking
mates commutes with the dagger.

## Main declarations

* `TauCeti.FDHilbertCat.dual`: the dual Hilbert space as an object, with the Riesz isomorphism
  `TauCeti.FDHilbertCat.riesz`.
* `TauCeti.FDHilbertCat.exactPairing`, `TauCeti.FDHilbertCat.rigidCategory`: the duality of `X`
  and `X*`, and the rigid structure.
* `TauCeti.FDHilbertCat.coevaluation_hom_one_eq_sum`, `TauCeti.FDHilbertCat.evaluation_hom_tmul`:
  the cup and the cap.
* `TauCeti.FDHilbertCat.dagger_coevaluation_hom_tmul`,
  `TauCeti.FDHilbertCat.dagger_evaluation_hom_one_eq_sum`: their daggers.
* `TauCeti.FDHilbertCat.coevaluation_closure`, `TauCeti.FDHilbertCat.evaluation_closure`: the
  closures of an endomorphism are its trace.
* `TauCeti.FDHilbertCat.isStandard_exactPairing`: the pairing is standard.
* `TauCeti.FDHilbertCat.norm_coevaluation_sq`, `TauCeti.FDHilbertCat.norm_evaluation_sq`,
  `TauCeti.FDHilbertCat.intrinsicDimension_eq_finrank`: the dimension.
* `TauCeti.FDHilbertCat.rightAdjointMate_hom`, `TauCeti.FDHilbertCat.leftAdjointMate_hom`,
  `TauCeti.FDHilbertCat.toMatrix_rightAdjointMate`: mates are transposes.
* `TauCeti.FDHilbertCat.dagger_rightAdjointMate`: mates commute with the dagger.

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
@[expose] def dual (X : FDHilbertCat.{u, u} 𝕜) : FDHilbertCat.{u, u} 𝕜 := of 𝕜 (StrongDual 𝕜 X)

/-- The carrier of the dual object is the strong dual. -/
@[simp] theorem dual_carrier (X : FDHilbertCat.{u, u} 𝕜) :
    (dual X : Type u) = StrongDual 𝕜 X := (rfl)

/-- The Riesz isomorphism `x ↦ ⟪x, ·⟫` of a finite-dimensional Hilbert space with its dual
object. -/
def riesz (X : FDHilbertCat.{u, u} 𝕜) : X ≃ₗᵢ⋆[𝕜] dual X := toDual 𝕜 X

/-- The Riesz isomorphism sends `x` to the functional `⟪x, ·⟫`. -/
@[simp] theorem riesz_apply (X : FDHilbertCat.{u, u} 𝕜) (x : X) : riesz X x = innerSL 𝕜 x := (rfl)

/-- The inverse Riesz isomorphism represents a functional by a vector. -/
@[simp] theorem inner_riesz_symm_left (X : FDHilbertCat.{u, u} 𝕜) (φ : StrongDual 𝕜 X) (x : X) :
    inner 𝕜 ((riesz X).symm φ) x = φ x :=
  toDual_symm_apply

/-- The duality of a finite-dimensional Hilbert space `X` with its dual Hilbert space, given by the
Riesz isomorphism: the coevaluation sends `1` to `∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`, and the evaluation sends
`φ ⊗ x` to `φ x`. -/
instance exactPairing (X : FDHilbertCat.{u, u} 𝕜) : ExactPairing X (dual X) :=
  (riesz X).toLinearEquiv.exactPairingFDHilbertCat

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
theorem coevaluation_eq_cup :
    η_ X (dual X) = cup (riesz X : X →ₗ⋆[𝕜] dual X) :=
  (riesz X).toLinearEquiv.exactPairingFDHilbertCat_coevaluation

/-- The evaluation is the dagger of the cup of the inverse Riesz isomorphism. -/
theorem evaluation_eq_dagger_cup :
    ε_ X (dual X) = dagger (cup ((riesz X).symm : dual X →ₗ⋆[𝕜] X)) :=
  (riesz X).toLinearEquiv.exactPairingFDHilbertCat_evaluation

variable {X}

/-- The coevaluation in any orthonormal basis: it sends `1` to `∑ᵢ bᵢ ⊗ ⟪bᵢ, ·⟫`. -/
theorem coevaluation_hom_one_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 X) :
    ((η_ X (dual X)).hom : 𝕜 →L[𝕜] X ⊗[𝕜] StrongDual 𝕜 X) 1 =
      ∑ i, b i ⊗ₜ[𝕜] innerSL 𝕜 (b i) := by
  rw [coevaluation_eq_cup]
  exact cup_hom_one_eq_sum b (riesz X : X →ₗ⋆[𝕜] dual X)

/-- The evaluation sends `φ ⊗ x` to `φ x`. -/
theorem evaluation_hom_tmul (φ : StrongDual 𝕜 X) (x : X) :
    ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ x) = φ x := by
  rw [evaluation_eq_dagger_cup]
  exact (dagger_cup_hom_tmul ((riesz X).symm : dual X →ₗ⋆[𝕜] X) φ x).trans
    (inner_riesz_symm_left X φ x)

/-- The dagger of the coevaluation is the flipped evaluation: it sends `x ⊗ φ` to `φ x`. -/
theorem dagger_coevaluation_hom_tmul (x : X) (φ : StrongDual 𝕜 X) :
    ((dagger (η_ X (dual X))).hom : X ⊗[𝕜] StrongDual 𝕜 X →L[𝕜] 𝕜) (x ⊗ₜ φ) = φ x := by
  rw [coevaluation_eq_cup]
  exact (dagger_cup_hom_tmul (riesz X : X →ₗ⋆[𝕜] dual X) x φ).trans (inner_innerSL_left x φ)

/-- The dagger of the evaluation is the flipped coevaluation: it sends `1` to
`∑ᵢ ⟪bᵢ, ·⟫ ⊗ bᵢ`. -/
theorem dagger_evaluation_hom_one_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 X) :
    ((dagger (ε_ X (dual X))).hom : 𝕜 →L[𝕜] StrongDual 𝕜 X ⊗[𝕜] X) 1 =
      ∑ i, innerSL 𝕜 (b i) ⊗ₜ[𝕜] b i := by
  have h (i : ι) : (riesz X).symm (b.strongDual i) = b i :=
    (riesz X).symm_apply_eq.2 (b.strongDual_apply i)
  rw [evaluation_eq_dagger_cup, dagger_dagger]
  refine (cup_hom_one_eq_sum (X := dual X) b.strongDual _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg₂ (· ⊗ₜ[𝕜] ·) (b.strongDual_apply i) (h i)

/-! ### Closures, standardness and dimension -/

/-- Closing an endomorphism with the coevaluation and its dagger gives its linear trace. -/
theorem coevaluation_closure (f : X ⟶ X) :
    η_ X (dual X) ≫ f ▷ dual X ≫ dagger (η_ X (dual X)) =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [coevaluation_eq_cup]
  exact (riesz X).cup_comp_whiskerRight_comp_dagger_cup f

/-- Closing an endomorphism with the evaluation and its dagger gives its linear trace. -/
theorem evaluation_closure (f : X ⟶ X) :
    dagger (ε_ X (dual X)) ≫ dual X ◁ f ≫ ε_ X (dual X) =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [evaluation_eq_dagger_cup, dagger_dagger]
  exact (riesz X).symm.cup_comp_whiskerLeft_comp_dagger_cup f

variable (X)

/-- The duality of a finite-dimensional Hilbert space with its dual Hilbert space is a standard
solution of the conjugate equations. -/
theorem isStandard_exactPairing : (exactPairing X).IsStandard :=
  (riesz X).isStandard_exactPairingFDHilbertCat

/-- The squared norm of the coevaluation is the Hilbert dimension. -/
theorem norm_coevaluation_sq : ‖η_ X (dual X)‖ ^ 2 = finrank 𝕜 X := by
  rw [coevaluation_eq_cup, LinearIsometryEquiv.norm_cup_sq]

/-- The squared norm of the evaluation is the Hilbert dimension. -/
theorem norm_evaluation_sq : ‖ε_ X (dual X)‖ ^ 2 = finrank 𝕜 X := by
  rw [evaluation_eq_dagger_cup, norm_dagger_cup, LinearIsometryEquiv.norm_symm_cupVector,
    LinearIsometryEquiv.norm_cupVector_sq]

/-- The intrinsic dimension of a finite-dimensional complex Hilbert space, the infimum of the norm
products of the solutions of its conjugate equations, is its Hilbert dimension. -/
@[simp] theorem intrinsicDimension_eq_finrank (X : FDHilbertCat.{0, 0} ℂ) :
    intrinsicDimension X = finrank ℂ X := by
  refine le_antisymm ?_ ((le_intrinsicDimension_iff _).2 fun Y _ ↦
    finrank_le_norm_coevaluation_mul_norm_evaluation X Y)
  refine (exactPairing X).intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation.trans_eq ?_
  have h : ‖η_ X (dual X)‖ = ‖ε_ X (dual X)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((norm_coevaluation_sq X).trans (norm_evaluation_sq X).symm)
  rw [← h, ← sq, norm_coevaluation_sq]

/-! ### Mates -/

variable {X} {Y : FDHilbertCat.{u, u} 𝕜}

/-- The mate of `f` is its transpose `φ ↦ φ ∘ f`. -/
@[simp] theorem rightAdjointMate_hom (f : X ⟶ Y) :
    (fᘁ).hom = ContinuousLinearMap.precomp 𝕜 (f.hom : X →L[𝕜] Y) := by
  refine ContinuousLinearMap.ext fun (φ : StrongDual 𝕜 Y) ↦ ContinuousLinearMap.ext fun x ↦ ?_
  have h := congrArg (fun g : dual Y ⊗ X ⟶ 𝟙_ (FDHilbertCat.{u, u} 𝕜) ↦
    (g.hom : StrongDual 𝕜 Y ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ x)) (rightAdjointMate_comp_evaluation f)
  exact (evaluation_hom_tmul _ x).symm.trans
    (h.trans (evaluation_hom_tmul φ ((f.hom : X →L[𝕜] Y) x)))

/-- The mate of `f` for the left duals is also its transpose `φ ↦ φ ∘ f`. -/
@[simp] theorem leftAdjointMate_hom (f : X ⟶ Y) :
    (@leftAdjointMate _ _ _ X Y (leftDual X) (leftDual Y) f).hom =
      ContinuousLinearMap.precomp 𝕜 (f.hom : X →L[𝕜] Y) := by
  refine ContinuousLinearMap.ext fun (φ : StrongDual 𝕜 Y) ↦ ContinuousLinearMap.ext fun x ↦ ?_
  have hf : X ◁ @leftAdjointMate _ _ _ X Y (leftDual X) (leftDual Y) f ≫
      dagger (η_ X (dual X)) = f ▷ dual Y ≫ dagger (η_ Y (dual Y)) := by
    rw [← ExactPairing.dagger_evaluation (exactPairing X),
      ← ExactPairing.dagger_evaluation (exactPairing Y)]
    exact @leftAdjointMate_comp_evaluation _ _ _ X Y (leftDual X) (leftDual Y) f
  have h := congrArg (fun g : X ⊗ dual Y ⟶ 𝟙_ (FDHilbertCat.{u, u} 𝕜) ↦
    (g.hom : X ⊗[𝕜] StrongDual 𝕜 Y →L[𝕜] 𝕜) (x ⊗ₜ φ)) hf
  exact (dagger_coevaluation_hom_tmul x _).symm.trans
    (h.trans (dagger_coevaluation_hom_tmul ((f.hom : X →L[𝕜] Y) x) φ))

/-- Taking mates commutes with the dagger. -/
@[simp] theorem dagger_rightAdjointMate (f : X ⟶ Y) : dagger (fᘁ) = (dagger f)ᘁ := by
  ext1
  refine (congrArg (ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := StrongDual 𝕜 Y)
    (F := StrongDual 𝕜 X)) (rightAdjointMate_hom f)).trans ?_
  exact (ContinuousLinearMap.adjoint_precomp _).trans (rightAdjointMate_hom (dagger f)).symm

/-- In dual orthonormal bases the matrix of the mate of `f` is the transposed matrix of `f`. -/
theorem toMatrix_rightAdjointMate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (b : OrthonormalBasis ι 𝕜 X) (c : OrthonormalBasis κ 𝕜 Y) (f : X ⟶ Y) :
    LinearMap.toMatrix c.strongDual.toBasis b.strongDual.toBasis
        ((fᘁ).hom : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).toLinearMap =
      (LinearMap.toMatrix b.toBasis c.toBasis (f.hom : X →L[𝕜] Y).toLinearMap).transpose := by
  rw [rightAdjointMate_hom]
  ext i j
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

end TauCeti.FDHilbertCat
