/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Monoidal
public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure.Standard
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Antilinear
public import TauCeti.CategoryTheory.Dagger.SignedCup
public import TauCeti.CategoryTheory.Dagger.Standard

/-!
# Conjugate-linear maps and the conjugate equations for Hilbert spaces

A conjugate-linear map `J : X → Y` of finite-dimensional Hilbert spaces gives a cup
`𝟙 ⟶ X ⊗ Y`, which sends `1` to `∑ᵢ bᵢ ⊗ J bᵢ` for any orthonormal basis `b` of `X`. Contracting
the cup of `K : Y → X` against the dagger of the cup of `J` acts on `X` as the linear map `K ∘ J`.
Two instances of this formula are the conjugate equations and the signed self-dualities:

* an invertible `J` gives an exact pairing of `X` with `Y`, with the cup of `J` as coevaluation and
  the dagger of the cup of `J⁻¹` as evaluation, and the dagger of this pairing is the pairing of
  `J⁻¹`;
* the cup of `J : X → X` has zigzag sign `s` exactly when `J² = s`.

If `J` is antiunitary then both closures of an endomorphism are its linear trace. Hence the
pairing is standard, and the squared norms of the cup and the cap are the Hilbert dimension.

## Main declarations

* `TauCeti.FDHilbertCat.cup`: the cup of a conjugate-linear map.
* `TauCeti.FDHilbertCat.whiskerLeft_cup_comp_dagger_cup`: the contraction of two cups.
* `TauCeti.FDHilbertCat.isSignedCup_cup_iff`: the zigzag sign of the cup of `J` is the sign of `J²`.
* `TauCeti.FDHilbertCat.isSignedCup_cup_stdQuaternionicStructure`: the cup of
  `J(a, b) = (-conj b, conj a)` on `ℂ²` has sign `-1`.
* `LinearEquiv.exactPairingFDHilbertCat`: the pairing of an invertible conjugate-linear map, with
  `LinearEquiv.dagger_exactPairingFDHilbertCat`.
* `LinearIsometryEquiv.cup_comp_whiskerRight_comp_dagger_cup`,
  `LinearIsometryEquiv.isStandard_exactPairingFDHilbertCat`: the trace formula and standardness.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Definition 3.21 (balanced duals).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module
open scoped InnerProductSpace

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜}

/-- The cup `𝟙 ⟶ X ⊗ Y` of a conjugate-linear map `J : X → Y`: it sends `1` to `∑ᵢ bᵢ ⊗ J bᵢ`, for
any orthonormal basis `b` of `X`. -/
def cup (J : X →ₗ⋆[𝕜] Y) : 𝟙_ (FDHilbertCat.{u, u} 𝕜) ⟶ X ⊗ Y :=
  ObjectProperty.homMk (ContinuousLinearMap.toSpanSingleton 𝕜 J.cupVector)

/-- The cup of `J` is the map `t ↦ t • J.cupVector`. -/
@[simp] theorem cup_hom (J : X →ₗ⋆[𝕜] Y) :
    (cup J).hom = ContinuousLinearMap.toSpanSingleton 𝕜 J.cupVector := (rfl)

/-- The cup of `J` sends `1` to `∑ᵢ bᵢ ⊗ J bᵢ`, for any orthonormal basis `b`. -/
theorem cup_hom_one_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 X)
    (J : X →ₗ⋆[𝕜] Y) :
    ((cup J).hom : 𝕜 →L[𝕜] X ⊗[𝕜] Y) 1 = ∑ i, b i ⊗ₜ[𝕜] J (b i) := by
  rw [← J.cupVector_eq_sum b]
  exact one_smul 𝕜 _

/-- The dagger of the cup of `J` is the inner product with its vector. -/
@[simp high] theorem dagger_cup_hom (J : X →ₗ⋆[𝕜] Y) :
    (dagger (cup J)).hom = innerSL 𝕜 J.cupVector := by
  have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Y)
  rw [ObjectProperty.dagger_hom, HilbertCat.dagger_eq_adjoint, cup_hom,
    ContinuousLinearMap.adjoint_toSpanSingleton]

/-- The dagger of the cup of `J` sends `x ⊗ y` to `⟪J x, y⟫`. -/
theorem dagger_cup_hom_tmul (J : X →ₗ⋆[𝕜] Y) (x : X) (y : Y) :
    ((dagger (cup J)).hom : X ⊗[𝕜] Y →L[𝕜] 𝕜) (x ⊗ₜ y) = ⟪J x, y⟫_𝕜 := by
  rw [dagger_cup_hom]
  exact J.inner_cupVector_tmul x y

/-- The norm of the cup of `J` is the norm of its vector. -/
@[simp] theorem norm_cup (J : X →ₗ⋆[𝕜] Y) : ‖cup J‖ = ‖J.cupVector‖ := by
  rw [ObjectProperty.norm_def, cup_hom]
  exact ContinuousLinearMap.norm_toSpanSingleton _

/-- The norm of the dagger of the cup of `J` is the norm of its vector. -/
@[simp] theorem norm_dagger_cup (J : X →ₗ⋆[𝕜] Y) : ‖dagger (cup J)‖ = ‖J.cupVector‖ := by
  rw [ObjectProperty.norm_def, dagger_cup_hom]
  exact innerSL_apply_norm 𝕜 J.cupVector

/-- The contraction of two cups, evaluated at a vector. -/
private theorem rTensor_assocIsometry_symm_tmul_cupVector (J : X →ₗ⋆[𝕜] Y) (K : Y →ₗ⋆[𝕜] X)
    (x : X) :
    (innerSL 𝕜 J.cupVector).rTensor X ((assocIsometry 𝕜 X Y X).symm (x ⊗ₜ K.cupVector)) =
      (1 : 𝕜) ⊗ₜ K (J x) := by
  let c := stdOrthonormalBasis 𝕜 Y
  rw [K.cupVector_eq_sum c]
  conv_rhs => rw [← c.sum_repr' (J x)]
  simp [tmul_sum, smul_tmul']

/-- Inserting the cup of `K : Y → X` to the right of `X` and contracting the first two factors
against the dagger of the cup of `J : X → Y` acts on `X` as the linear map `K ∘ J`, up to the
unitors. -/
theorem whiskerLeft_cup_comp_dagger_cup (J : X →ₗ⋆[𝕜] Y) (K : Y →ₗ⋆[𝕜] X) :
    X ◁ cup K ≫ (α_ X Y X).inv ≫ dagger (cup J) ▷ X =
      (ρ_ X).hom ≫ ObjectProperty.homMk (LinearMap.toContinuousLinearMap (K.comp J)) ≫
        (λ_ X).inv := by
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id_assoc]
  ext1
  ext x
  have h := rTensor_assocIsometry_symm_tmul_cupVector J K x
  rw [← one_smul 𝕜 K.cupVector] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp,
    whiskerRight_hom, whiskerLeft_hom, associator_inv_hom, leftUnitor_inv_hom, rightUnitor_inv_hom,
    dagger_cup_hom, cup_hom]
  exact h

/-- If `K ∘ J` is the identity, the contraction of the cups of `J` and `K` is the unitor
composite. -/
private theorem whiskerLeft_cup_comp_dagger_cup_of_leftInverse {J : X →ₗ⋆[𝕜] Y}
    {K : Y →ₗ⋆[𝕜] X} (h : ∀ x, K (J x) = x) :
    X ◁ cup K ≫ (α_ X Y X).inv ≫ dagger (cup J) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  have hid : (ObjectProperty.homMk (LinearMap.toContinuousLinearMap (K.comp J)) : X ⟶ X) = 𝟙 X := by
    ext1
    ext x
    exact h x
  rw [whiskerLeft_cup_comp_dagger_cup, hid, Category.id_comp]

/-- The cup of a conjugate-linear endomap `J` has zigzag sign `s` exactly when `J² = s`. -/
theorem isSignedCup_cup_iff {s : ℤˣ} (J : X →ₗ⋆[𝕜] X) :
    IsSignedCup s (cup J) ↔ ∀ x, J (J x) = (s : ℤ) • x := by
  have hs : (s : ℤ) • ((ρ_ X).hom ≫ (λ_ X).inv) =
      (ρ_ X).hom ≫ ((s : ℤ) • 𝟙 X) ≫ (λ_ X).inv := by simp
  rw [isSignedCup_iff, whiskerLeft_cup_comp_dagger_cup, hs, cancel_epi, cancel_mono]
  constructor
  · intro h x
    exact congrArg (fun g : X ⟶ X ↦ (g.hom : X →L[𝕜] X) x) h
  · intro h
    ext1
    ext x
    exact h x

/-- The antiunitary `J(a, b) = (-conj b, conj a)` of `ℂ²` squares to `-1`, so its cup is a
self-duality of `ℂ²` with sign `-1`. -/
theorem isSignedCup_cup_stdQuaternionicStructure :
    IsSignedCup (-1) (cup (X := of ℂ (EuclideanSpace ℂ (Fin 2)))
      (Y := of ℂ (EuclideanSpace ℂ (Fin 2))) stdQuaternionicStructure.toLinearMap) :=
  (isSignedCup_cup_iff _).2 fun x ↦
    (stdQuaternionicStructure_stdQuaternionicStructure x).trans (by simp)

end TauCeti.FDHilbertCat

open TauCeti FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜}

namespace LinearEquiv

/-- An invertible conjugate-linear map `J : X → Y` gives a solution of the conjugate equations,
with coevaluation the cup of `J` and evaluation the dagger of the cup of `J⁻¹`. -/
@[instance_reducible]
def exactPairingFDHilbertCat (J : X ≃ₗ⋆[𝕜] Y) : ExactPairing X Y where
  coevaluation' := cup (J : X →ₗ⋆[𝕜] Y)
  evaluation' := dagger (cup (J.symm : Y →ₗ⋆[𝕜] X))
  coevaluation_evaluation' :=
    whiskerLeft_cup_comp_dagger_cup_of_leftInverse J.apply_symm_apply
  evaluation_coevaluation' := by
    simpa [Category.assoc] using congrArg dagger
      (whiskerLeft_cup_comp_dagger_cup_of_leftInverse (J := (J : X →ₗ⋆[𝕜] Y))
        (K := (J.symm : Y →ₗ⋆[𝕜] X)) J.symm_apply_apply)

/-- The coevaluation of the pairing of `J` is the cup of `J`. -/
@[simp] theorem exactPairingFDHilbertCat_coevaluation (J : X ≃ₗ⋆[𝕜] Y) :
    @ExactPairing.coevaluation _ _ _ X Y J.exactPairingFDHilbertCat = cup (J : X →ₗ⋆[𝕜] Y) := (rfl)

/-- The evaluation of the pairing of `J` is the dagger of the cup of `J⁻¹`. -/
@[simp] theorem exactPairingFDHilbertCat_evaluation (J : X ≃ₗ⋆[𝕜] Y) :
    @ExactPairing.evaluation _ _ _ X Y J.exactPairingFDHilbertCat =
      dagger (cup (J.symm : Y →ₗ⋆[𝕜] X)) := (rfl)

/-- The dagger of the pairing of `J` is the pairing of `J⁻¹`. -/
theorem dagger_exactPairingFDHilbertCat (J : X ≃ₗ⋆[𝕜] Y) :
    J.exactPairingFDHilbertCat.dagger = J.symm.exactPairingFDHilbertCat := by
  refine ExactPairing.ext_of_evaluation_eq _ _ ?_
  rw [ExactPairing.dagger_evaluation]
  rfl

end LinearEquiv

namespace LinearIsometryEquiv

/-- Closing an endomorphism with the cup of an antiunitary map and its dagger gives its linear
trace. -/
theorem cup_comp_whiskerRight_comp_dagger_cup (J : X ≃ₗᵢ⋆[𝕜] Y) (f : X ⟶ X) :
    cup (J : X →ₗ⋆[𝕜] Y) ≫ f ▷ Y ≫ dagger (cup (J : X →ₗ⋆[𝕜] Y)) =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  ext1
  refine ContinuousLinearMap.ext_ring ?_
  have h := J.inner_cupVector_rTensor_cupVector (f.hom : X →L[𝕜] X)
  nth_rw 2 [← one_smul 𝕜 (J : X →ₗ⋆[𝕜] Y).cupVector] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, dagger_cup_hom, cup_hom, whiskerRight_hom]
  exact h.trans (mul_one _).symm

/-- Closing an endomorphism of `X` on the second factor with the cup of an antiunitary map
`Y → X` and its dagger gives its linear trace. -/
theorem cup_comp_whiskerLeft_comp_dagger_cup (K : Y ≃ₗᵢ⋆[𝕜] X) (f : X ⟶ X) :
    cup (K : Y →ₗ⋆[𝕜] X) ≫ Y ◁ f ≫ dagger (cup (K : Y →ₗ⋆[𝕜] X)) =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  ext1
  refine ContinuousLinearMap.ext_ring ?_
  have h := K.inner_cupVector_lTensor_cupVector (f.hom : X →L[𝕜] X)
  nth_rw 2 [← one_smul 𝕜 (K : Y →ₗ⋆[𝕜] X).cupVector] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, dagger_cup_hom, cup_hom, whiskerLeft_hom]
  exact h.trans (mul_one _).symm

/-- The pairing of an antiunitary map is a standard solution of the conjugate equations. -/
theorem isStandard_exactPairingFDHilbertCat (J : X ≃ₗᵢ⋆[𝕜] Y) :
    J.toLinearEquiv.exactPairingFDHilbertCat.IsStandard := by
  rw [ExactPairing.isStandard_iff]
  intro f
  rw [LinearEquiv.exactPairingFDHilbertCat_coevaluation,
    LinearEquiv.exactPairingFDHilbertCat_evaluation, dagger_dagger]
  exact (J.cup_comp_whiskerRight_comp_dagger_cup f).trans
    (J.symm.cup_comp_whiskerLeft_comp_dagger_cup f).symm

/-- The squared norm of the cup of an antiunitary map is the Hilbert dimension. -/
theorem norm_cup_sq (J : X ≃ₗᵢ⋆[𝕜] Y) : ‖cup (J : X →ₗ⋆[𝕜] Y)‖ ^ 2 = finrank 𝕜 X := by
  rw [norm_cup, J.norm_cupVector_sq]

end LinearIsometryEquiv
