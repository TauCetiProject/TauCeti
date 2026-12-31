/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Monoidal
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Antilinear
public import TauCeti.CategoryTheory.Dagger.SignedCup
public import TauCeti.CategoryTheory.Dagger.Standard
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# Conjugate-linear maps and the conjugate equations for Hilbert spaces

A conjugate-linear map `J : X → Y` of finite-dimensional Hilbert spaces gives a cup
`𝟙 ⟶ X ⊗ Y`, which sends `1` to `∑ᵢ bᵢ ⊗ J bᵢ` for any orthonormal basis `b` of `X`. Contracting
the cup of `K : Y → Z` against the dagger of the cup of `J` gives the linear map `K ∘ J : X → Z`.
Two instances of this formula are the conjugate equations and the signed self-dualities:

* an invertible `J` gives an exact pairing of `X` with `Y`, with the cup of `J` as coevaluation and
  the dagger of the cup of `J⁻¹` as evaluation, and the dagger of this pairing is the pairing of
  `J⁻¹`;
* the cup of `J : X → X` has zigzag sign `s` exactly when `J² = s`.

If `J` is isometric then closing an endomorphism of `X` with its cup gives the linear trace, and the
squared norm of the cup is the Hilbert dimension of `X`. If `J` is antiunitary then the same holds
for the other closure, and the pairing is standard.

## Main declarations

* `LinearMap.cup`: the cup of a conjugate-linear map, linear in the map by `LinearMap.cup_add` and
  `LinearMap.cup_smul`, with value the vector of the map at `1` by `LinearMap.cup_hom_apply_one`.
* `LinearMap.whiskerLeft_cup_comp_dagger_cup`: the contraction of two cups.
* `LinearMap.cup_comp_comp_dagger_cup`: the closure of a morphism with two cups, a scalar
  endomorphism, with value at `1` given by
  `LinearMap.cup_comp_comp_dagger_cup_hom_apply_one`.
* `LinearMap.isSignedCup_cup_iff`: the zigzag sign of the cup of `J` is the sign of `J²`.
* `OrthonormalBasis.isSignedCup_cup_conjugation`: conjugating the coordinates in an orthonormal
  basis gives a cup of sign `1`.
* `LinearEquiv.exactPairingFDHilbertCat`: the pairing of an invertible conjugate-linear map, with
  `LinearEquiv.dagger_exactPairingFDHilbertCat`. Its values are given by
  `LinearEquiv.exactPairingFDHilbertCat_coevaluation_hom_apply_one` and
  `LinearEquiv.exactPairingFDHilbertCat_evaluation_hom_tmul`.
* `LinearIsometry.cup_comp_whiskerRight_comp_dagger_cup`,
  `LinearIsometryEquiv.isStandard_exactPairingFDHilbertCat`: the trace formula for a
  conjugate-linear isometry, and standardness of the pairing of an antiunitary map.

## Implementation notes

The cup and its contraction formula generalize `Matrix.cup` and
`Matrix.whiskerLeft_cup_comp_dagger_cup` of `TauCeti.QuantumGroups.FreeOrthogonal.Cup` from square
matrices to conjugate-linear maps. There, the cup of a matrix `F` is the cup of the map
`x ↦ F (conj x)` on `EuclideanSpace 𝕜 n`.

The source of `J.cup.hom` is the carrier of `𝟙_`, which is `𝕜` only after unfolding. Lemmas about
maps out of `𝕜`, such as those on `ContinuousLinearMap.toSpanSingleton`, therefore do not rewrite,
and the proofs below apply them with `exact`.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Definition 3.21 (balanced duals).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module
open scoped InnerProductSpace

universe u

namespace LinearMap

open TauCeti FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y Z : FDHilbertCat.{u, u} 𝕜}

/-- The cup `𝟙 ⟶ X ⊗ Y` of a conjugate-linear map `J : X → Y`: it sends `1` to `∑ᵢ bᵢ ⊗ J bᵢ`, for
any orthonormal basis `b` of `X`. -/
def cup (J : X →ₗ⋆[𝕜] Y) : 𝟙_ (FDHilbertCat.{u, u} 𝕜) ⟶ X ⊗ Y :=
  ObjectProperty.homMk (ContinuousLinearMap.toSpanSingleton 𝕜 J.cupVector)

/-- The cup of `J` is the map `t ↦ t • J.cupVector`. -/
@[simp] theorem cup_hom (J : X →ₗ⋆[𝕜] Y) :
    J.cup.hom = ContinuousLinearMap.toSpanSingleton 𝕜 J.cupVector := (rfl)

/-- The cup of `J` sends `1` to the vector of `J`. -/
@[simp↓] theorem cup_hom_apply_one (J : X →ₗ⋆[𝕜] Y) :
    (J.cup.hom : 𝕜 →L[𝕜] X ⊗[𝕜] Y) 1 = J.cupVector := by
  rw [cup_hom]
  -- `rw` does not apply here, because the source of `J.cup.hom` is the carrier of `𝟙_`, which has
  -- to be unfolded to `𝕜`.
  exact ContinuousLinearMap.toSpanSingleton_apply_one 𝕜 _

/-- The cup of `J` sends `1` to `∑ᵢ bᵢ ⊗ J bᵢ`, for any orthonormal basis `b`. -/
theorem _root_.OrthonormalBasis.cup_hom_apply_one_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 X) (J : X →ₗ⋆[𝕜] Y) :
    (J.cup.hom : 𝕜 →L[𝕜] X ⊗[𝕜] Y) 1 = ∑ i, b i ⊗ₜ[𝕜] J (b i) := by
  rw [LinearMap.cup_hom_apply_one, J.cupVector_eq_sum b]

/-- The cup of the zero map is zero. -/
@[simp] theorem cup_zero : (0 : X →ₗ⋆[𝕜] Y).cup = 0 := by
  ext1
  rw [cup_hom, cupVector_zero]
  exact ContinuousLinearMap.toSpanSingleton_zero 𝕜

/-- The cup of a sum is the sum of the cups. -/
@[simp] theorem cup_add (J K : X →ₗ⋆[𝕜] Y) : (J + K).cup = J.cup + K.cup := by
  ext1
  rw [ObjectProperty.add_hom, cup_hom, cup_hom, cup_hom, cupVector_add]
  exact ContinuousLinearMap.toSpanSingleton_add 𝕜 _ _

/-- The cup of `J` is linear in `J`, although `J` is conjugate linear. -/
@[simp] theorem cup_smul (r : 𝕜) (J : X →ₗ⋆[𝕜] Y) : (r • J).cup = r • J.cup := by
  ext1
  rw [ObjectProperty.smul_hom, cup_hom, cup_hom, cupVector_smul]
  exact ContinuousLinearMap.toSpanSingleton_smul 𝕜 _ _

/-- The dagger of the cup of `J` is the inner product with its vector. -/
@[simp high] theorem dagger_cup_hom (J : X →ₗ⋆[𝕜] Y) :
    (dagger J.cup).hom = innerSL 𝕜 J.cupVector := by
  have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Y)
  rw [ObjectProperty.dagger_hom, HilbertCat.dagger_eq_adjoint, cup_hom,
    ContinuousLinearMap.adjoint_toSpanSingleton]

/-- The dagger of the cup of `J` sends `x ⊗ y` to `⟪J x, y⟫`. -/
@[simp↓] theorem dagger_cup_hom_tmul (J : X →ₗ⋆[𝕜] Y) (x : X) (y : Y) :
    ((dagger J.cup).hom : X ⊗[𝕜] Y →L[𝕜] 𝕜) (x ⊗ₜ y) = ⟪J x, y⟫_𝕜 := by
  rw [dagger_cup_hom]
  exact J.inner_cupVector_tmul x y

/-- The norm of the cup of `J` is the norm of its vector. -/
@[simp] theorem norm_cup (J : X →ₗ⋆[𝕜] Y) : ‖J.cup‖ = ‖J.cupVector‖ := by
  rw [ObjectProperty.norm_def, cup_hom]
  exact ContinuousLinearMap.norm_toSpanSingleton _

/-- The norm of the dagger of the cup of `J` is the norm of its vector. -/
@[simp] theorem norm_dagger_cup (J : X →ₗ⋆[𝕜] Y) : ‖dagger J.cup‖ = ‖J.cupVector‖ := by
  rw [ObjectProperty.norm_def, dagger_cup_hom]
  exact innerSL_apply_norm 𝕜 J.cupVector

/-- Inserting the cup of `K : Y → Z` to the right of `X` and contracting the first two factors
against the dagger of the cup of `J : X → Y` is the linear map `K ∘ J : X → Z`, up to the
unitors. -/
theorem whiskerLeft_cup_comp_dagger_cup (J : X →ₗ⋆[𝕜] Y) (K : Y →ₗ⋆[𝕜] Z) :
    X ◁ K.cup ≫ (α_ X Y Z).inv ≫ dagger J.cup ▷ Z =
      (ρ_ X).hom ≫ ObjectProperty.homMk (LinearMap.toContinuousLinearMap (K.comp J)) ≫
        (λ_ Z).inv := by
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id_assoc]
  ext1
  ext x
  have h := J.rTensor_innerSL_cupVector_tmul_cupVector K x
  rw [← K.cup_hom_apply_one] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp,
    whiskerRight_hom, whiskerLeft_hom, associator_inv_hom, leftUnitor_inv_hom, rightUnitor_inv_hom,
    dagger_cup_hom, ObjectProperty.homMk_hom, HilbertCat.hom_eq,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    TensorProduct.lidIsometry_symm_apply, TensorProduct.symm_ridIsometry_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  rw [ContinuousLinearMap.lTensor_tmul]
  exact h

/-- If `K ∘ J` is the identity, the contraction of the cups of `J` and `K` is the unitor
composite. -/
theorem whiskerLeft_cup_comp_dagger_cup_of_leftInverse {J : X →ₗ⋆[𝕜] Y}
    {K : Y →ₗ⋆[𝕜] X} (h : ∀ x, K (J x) = x) :
    X ◁ K.cup ≫ (α_ X Y X).inv ≫ dagger J.cup ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  have hid : (ObjectProperty.homMk (LinearMap.toContinuousLinearMap (K.comp J)) : X ⟶ X) = 𝟙 X := by
    ext1
    ext x
    simpa only [ObjectProperty.homMk_hom, HilbertCat.hom_eq, ObjectProperty.FullSubcategory.id_hom,
      HilbertCat.id_eq_id, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using h x
  rw [whiskerLeft_cup_comp_dagger_cup, hid, Category.id_comp]

/-- The cup of a conjugate-linear endomap `J` has zigzag sign `s` exactly when `J² = s`. -/
@[simp] theorem isSignedCup_cup_iff {s : ℤˣ} (J : X →ₗ⋆[𝕜] X) :
    IsSignedCup s J.cup ↔ ∀ x, J (J x) = (s : ℤ) • x := by
  have hs : (s : ℤ) • ((ρ_ X).hom ≫ (λ_ X).inv) =
      (ρ_ X).hom ≫ ((s : ℤ) • 𝟙 X) ≫ (λ_ X).inv := by simp
  rw [isSignedCup_iff, whiskerLeft_cup_comp_dagger_cup, hs, cancel_epi, cancel_mono]
  have hx (x : X) : ConcreteCategory.hom ((s : ℤ) • 𝟙 X : X ⟶ X).hom x = (s : ℤ) • x := by
    simp only [ObjectProperty.zsmul_hom, ObjectProperty.FullSubcategory.id_hom,
      HilbertCat.hom_zsmul, hom_id, smul_apply, id_eq]
  have hJ (x : X) : ConcreteCategory.hom
      (ObjectProperty.homMk (LinearMap.toContinuousLinearMap (J.comp J)) : X ⟶ X).hom x =
        J (J x) := by
    rw [ObjectProperty.homMk_hom, HilbertCat.hom_eq, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply]
  constructor
  · intro h x
    rw [← hx, ← h, hJ]
  · intro h
    ext1
    ext x
    rw [hx, ← h, hJ]

/-- Closing a morphism `g : X ⊗ Y ⟶ X' ⊗ Y'` with the cups of `J : X → Y` and `J' : X' → Y'` gives
an endomorphism of `𝟙_` whose value at `1` is the matrix coefficient of `g` between the vectors of
`J'` and `J`. -/
theorem cup_comp_comp_dagger_cup_hom_apply_one {X' Y' : FDHilbertCat.{u, u} 𝕜} (J : X →ₗ⋆[𝕜] Y)
    (J' : X' →ₗ⋆[𝕜] Y') (g : X ⊗ Y ⟶ X' ⊗ Y') :
    ((J.cup ≫ g ≫ dagger J'.cup).hom : 𝕜 →L[𝕜] 𝕜) 1 =
      ⟪J'.cupVector, (g.hom : X ⊗[𝕜] Y →L[𝕜] X' ⊗[𝕜] Y') J.cupVector⟫_𝕜 := by
  rw [← J.cup_hom_apply_one]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, dagger_cup_hom]
  -- The simp lemmas for evaluation do not apply, because the carrier of `𝟙_` has to be unfolded to
  -- `𝕜`. After that, a composite is evaluated, and `innerSL` gives the inner product, by `rfl`.
  exact rfl

/-- Closing a morphism `g : X ⊗ Y ⟶ X' ⊗ Y'` with the cups of `J : X → Y` and `J' : X' → Y'` gives
the identity of `𝟙_` times the matrix coefficient of `g` between the vectors of `J'` and `J`. -/
theorem cup_comp_comp_dagger_cup {X' Y' : FDHilbertCat.{u, u} 𝕜} (J : X →ₗ⋆[𝕜] Y)
    (J' : X' →ₗ⋆[𝕜] Y') (g : X ⊗ Y ⟶ X' ⊗ Y') :
    J.cup ≫ g ≫ dagger J'.cup =
      ⟪J'.cupVector, (g.hom : X ⊗[𝕜] Y →L[𝕜] X' ⊗[𝕜] Y') J.cupVector⟫_𝕜 •
        𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  ext1
  refine ContinuousLinearMap.ext_ring ((cup_comp_comp_dagger_cup_hom_apply_one J J' g).trans ?_)
  rw [ObjectProperty.smul_hom, ObjectProperty.FullSubcategory.id_hom, HilbertCat.id_eq_id]
  -- The identity acts on the carrier of `𝟙_`, which has to be unfolded to `𝕜` to evaluate at `1`.
  exact (mul_one _).symm

end LinearMap

open TauCeti FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜}

/-- Conjugation of the coordinates in an orthonormal basis of `X` is an involution, so its cup is a
self-duality of `X` with sign `1`. In `ℂ²`, the standard basis gives `(a, b) ↦ (conj a, conj b)`,
and the basis `(1, 1) / √2`, `(i, -i) / √2` gives `(a, b) ↦ (conj b, conj a)`. -/
theorem OrthonormalBasis.isSignedCup_cup_conjugation {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι 𝕜 X) :
    IsSignedCup 1 (LinearMap.cup (X := X) (Y := X) e.conjugation.toLinearEquiv.toLinearMap) :=
  (LinearMap.isSignedCup_cup_iff _).2 fun x ↦ (e.conjugation_conjugation x).trans (by simp)

namespace LinearEquiv

/-- An invertible conjugate-linear map `J : X → Y` gives a solution of the conjugate equations,
with coevaluation the cup of `J` and evaluation the dagger of the cup of `J⁻¹`. -/
@[instance_reducible]
def exactPairingFDHilbertCat (J : X ≃ₗ⋆[𝕜] Y) : ExactPairing X Y where
  coevaluation' := (J : X →ₗ⋆[𝕜] Y).cup
  evaluation' := dagger (J.symm : Y →ₗ⋆[𝕜] X).cup
  coevaluation_evaluation' :=
    LinearMap.whiskerLeft_cup_comp_dagger_cup_of_leftInverse J.apply_symm_apply
  evaluation_coevaluation' := by
    simpa [Category.assoc] using congrArg dagger
      (LinearMap.whiskerLeft_cup_comp_dagger_cup_of_leftInverse (J := (J : X →ₗ⋆[𝕜] Y))
        (K := (J.symm : Y →ₗ⋆[𝕜] X)) J.symm_apply_apply)

/-- The coevaluation of the pairing of `J` is the cup of `J`. -/
@[simp] theorem exactPairingFDHilbertCat_coevaluation (J : X ≃ₗ⋆[𝕜] Y) :
    @ExactPairing.coevaluation _ _ _ X Y J.exactPairingFDHilbertCat = (J : X →ₗ⋆[𝕜] Y).cup := (rfl)

/-- The evaluation of the pairing of `J` is the dagger of the cup of `J⁻¹`. -/
@[simp] theorem exactPairingFDHilbertCat_evaluation (J : X ≃ₗ⋆[𝕜] Y) :
    @ExactPairing.evaluation _ _ _ X Y J.exactPairingFDHilbertCat =
      dagger (J.symm : Y →ₗ⋆[𝕜] X).cup := (rfl)

/-- The coevaluation of the pairing of `J` sends `1` to the vector of `J`. -/
@[simp↓] theorem exactPairingFDHilbertCat_coevaluation_hom_apply_one (J : X ≃ₗ⋆[𝕜] Y) :
    ((@ExactPairing.coevaluation _ _ _ X Y J.exactPairingFDHilbertCat).hom :
      𝕜 →L[𝕜] X ⊗[𝕜] Y) 1 = (J : X →ₗ⋆[𝕜] Y).cupVector := by
  rw [exactPairingFDHilbertCat_coevaluation, LinearMap.cup_hom_apply_one]

/-- The evaluation of the pairing of `J` sends `y ⊗ x` to `⟪J⁻¹ y, x⟫`. -/
@[simp↓] theorem exactPairingFDHilbertCat_evaluation_hom_tmul (J : X ≃ₗ⋆[𝕜] Y) (y : Y) (x : X) :
    ((@ExactPairing.evaluation _ _ _ X Y J.exactPairingFDHilbertCat).hom :
      Y ⊗[𝕜] X →L[𝕜] 𝕜) (y ⊗ₜ x) = ⟪J.symm y, x⟫_𝕜 := by
  rw [exactPairingFDHilbertCat_evaluation, LinearMap.dagger_cup_hom_tmul, coe_toLinearMap]

/-- The dagger of the pairing of `J` is the pairing of `J⁻¹`. -/
@[simp] theorem dagger_exactPairingFDHilbertCat (J : X ≃ₗ⋆[𝕜] Y) :
    J.exactPairingFDHilbertCat.dagger = J.symm.exactPairingFDHilbertCat := by
  refine ExactPairing.ext_of_evaluation_eq _ _ ?_
  rw [ExactPairing.dagger_evaluation, exactPairingFDHilbertCat_coevaluation,
    exactPairingFDHilbertCat_evaluation, LinearEquiv.symm_symm]

end LinearEquiv

namespace LinearIsometry

/-- Closing an endomorphism of `X` on the first factor with the cup of a conjugate-linear isometry
`X → Y` and its dagger gives its linear trace. -/
theorem cup_comp_whiskerRight_comp_dagger_cup (J : X →ₗᵢ⋆[𝕜] Y) (f : X ⟶ X) :
    J.toLinearMap.cup ≫ f ▷ Y ≫ dagger J.toLinearMap.cup =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [LinearMap.cup_comp_comp_dagger_cup, whiskerRight_hom, HilbertCat.hom_eq,
    J.inner_cupVector_rTensor_cupVector]

/-- The squared norm of the cup of a conjugate-linear isometry is the Hilbert dimension of its
source. -/
theorem norm_cup_sq (J : X →ₗᵢ⋆[𝕜] Y) : ‖J.toLinearMap.cup‖ ^ 2 = finrank 𝕜 X := by
  rw [LinearMap.norm_cup, J.norm_cupVector_sq]

end LinearIsometry

namespace LinearIsometryEquiv

/-- Closing an endomorphism of `X` on the second factor with the cup of an antiunitary map
`Y → X` and its dagger gives its linear trace. -/
theorem cup_comp_whiskerLeft_comp_dagger_cup (K : Y ≃ₗᵢ⋆[𝕜] X) (f : X ⟶ X) :
    K.toLinearEquiv.toLinearMap.cup ≫ Y ◁ f ≫ dagger K.toLinearEquiv.toLinearMap.cup =
      LinearMap.trace 𝕜 X (f.hom : X →L[𝕜] X).toLinearMap • 𝟙 (𝟙_ (FDHilbertCat.{u, u} 𝕜)) := by
  rw [LinearMap.cup_comp_comp_dagger_cup, whiskerLeft_hom, HilbertCat.hom_eq,
    K.inner_cupVector_lTensor_cupVector]

/-- The pairing of an antiunitary map is a standard solution of the conjugate equations. -/
theorem isStandard_exactPairingFDHilbertCat (J : X ≃ₗᵢ⋆[𝕜] Y) :
    J.toLinearEquiv.exactPairingFDHilbertCat.IsStandard := by
  rw [ExactPairing.isStandard_iff]
  intro f
  rw [LinearEquiv.exactPairingFDHilbertCat_coevaluation,
    LinearEquiv.exactPairingFDHilbertCat_evaluation, dagger_dagger]
  rw [← J.toLinearIsometry_toLinearMap, J.toLinearIsometry.cup_comp_whiskerRight_comp_dagger_cup,
    ← J.toLinearEquiv_symm, J.symm.cup_comp_whiskerLeft_comp_dagger_cup]

end LinearIsometryEquiv
