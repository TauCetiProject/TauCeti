/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Maps induced on interior tensor products by adjointable maps of the first factor

Let `E` and `E'` be right Hilbert `B`-modules and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F`. An adjointable map `T : E → E'` induces an adjointable map
`T ⊗ 1 : E ⊗_B F → E' ⊗_B F`, `x ⊗ y ↦ T x ⊗ y`, with adjoint `T* ⊗ 1` and `‖T ⊗ 1‖ ≤ ‖T‖`
(Raeburn–Williams, Chapter 2). The bound comes from the inequality
`⟨(T ⊗ 1) t, (T ⊗ 1) t⟩ ≤ ‖T‖² ⟨t, t⟩` on the algebraic tensor product, proved by writing
`‖T‖² - T* T = R* R` in the C⋆-algebra of adjointable maps of `E`. For `E = E'` this gives a
unital `⋆`-homomorphism `L_B(E) → L_A(E ⊗_B F)`, which makes `E ⊗_B F` an `A'`–`A`
correspondence whenever `E` is an `A'`–`B` correspondence.

## Main declarations

* `TauCeti.InteriorTensor.mapLeft`, `innerForm_mapLeft_left`, `innerForm_mapLeft_mapLeft_le`:
  `T ⊗ 1` on the algebraic tensor product, its adjoint identity and the `‖T‖²` bound.
* `TauCeti.InteriorTensorProduct.mapLeft T : AdjointableMap A (E ⊗_B F) (E' ⊗_B F)`, with
  `mapLeft_tmul`, `adjoint_mapLeft`, `norm_mapLeft_le`, `mapLeft_comp`, `mapLeft_id`.
* `TauCeti.InteriorTensorProduct.leftActionHom`: the unital `⋆`-homomorphism
  `L_B(E) →⋆ₐ[ℂ] L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct UniformSpace

namespace TauCeti

namespace InteriorTensor

variable {A B E E' E'' F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Bᵐᵒᵖ E''] [CStarModule Bᵐᵒᵖ E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

variable (F) in
/-- The map `T ⊗ 1 : E ⊗[ℂ] F → E' ⊗[ℂ] F` induced by an adjointable map `T : E → E'`. -/
noncomputable def mapLeft (T : AdjointableMap Bᵐᵒᵖ E E') : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F :=
  T.toContinuousLinearMap.toLinearMap.rTensor F

@[simp] theorem mapLeft_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    mapLeft F T (x ⊗ₜ y) = T x ⊗ₜ y := by
  simp [mapLeft]

theorem mapLeft_comp (S : AdjointableMap Bᵐᵒᵖ E' E'') (T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft F (S.comp T) = mapLeft F S ∘ₗ mapLeft F T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem mapLeft_one :
    mapLeft F (1 : AdjointableMap Bᵐᵒᵖ E E) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem mapLeft_sub (S T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft F (S - T) = mapLeft F S - mapLeft F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.sub_tmul]

theorem mapLeft_smul (c : ℂ) (T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft F (c • T) = c • mapLeft F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul']

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The adjoint identity `⟨(T ⊗ 1) t, t'⟩ = ⟨t, (T* ⊗ 1) t'⟩` on the algebraic tensor product. -/
theorem innerForm_mapLeft_left (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F)
    (t' : E' ⊗[ℂ] F) :
    innerForm φ (mapLeft F T t) t' = innerForm φ t (mapLeft F T.adjoint t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' => simp [AdjointableMap.unop_adjoint_inner_right]

variable [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace E]

/-- **The `‖T‖²` bound.** For an adjointable `T : E → E'`,
`⟨(T ⊗ 1) t, (T ⊗ 1) t⟩ ≤ ‖T‖² ⟨t, t⟩` on the algebraic tensor product. -/
theorem innerForm_mapLeft_mapLeft_le (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    innerForm φ (mapLeft F T t) (mapLeft F T t) ≤ (‖T‖ ^ 2 : ℝ) • innerForm φ t t := by
  set Q : AdjointableMap Bᵐᵒᵖ E E := ((‖T‖ ^ 2 : ℝ) : ℂ) • 1 - T.adjoint.comp T with hQ
  have hQ0 : 0 ≤ Q := by
    refine AdjointableMap.nonneg_iff_forall_unop_inner_nonneg.mpr fun x => ?_
    have h := AdjointableMap.unop_inner_map_map_le_norm_sq_smul T x
    rw [← AdjointableMap.unop_adjoint_inner_right, ← Complex.coe_smul] at h
    simpa [hQ, CStarModule.inner_sub_right, CStarModule.inner_smul_right_complex] using h
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ0
  have hRR : 0 ≤ innerForm φ t (mapLeft F Q t) := by
    rw [hR, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def, mapLeft_comp,
      LinearMap.comp_apply, ← AdjointableMap.adjoint_adjoint R, ← innerForm_mapLeft_left,
      AdjointableMap.adjoint_adjoint]
    exact innerForm_self_nonneg φ _
  rw [hQ, mapLeft_sub, mapLeft_smul, mapLeft_one, mapLeft_comp] at hRR
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_mapLeft_left, sub_nonneg] using hRR

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

variable {A B E E' E'' F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Bᵐᵒᵖ E''] [CStarModule Bᵐᵒᵖ E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

omit [CompleteSpace E] in
/-- The seminorm of the algebraic interior tensor product. -/
private theorem pre_norm_eq (t : Pre E φ) : ‖t‖ = √‖innerForm φ t.toTensor t.toTensor‖ := by
  rw [PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A) t, Pre.inner_def]

omit [CompleteSpace E] in
/-- The inclusion of the algebraic interior tensor product into its completion. -/
private noncomputable def toInterior : Pre E φ →L[ℂ] InteriorTensorProduct E φ :=
  LinearMap.mkContinuous (ofTensor E φ ∘ₗ (Pre.linearEquivTensor E φ).toLinearMap) 1 fun t => by
    simp [norm_ofTensor]

omit [CompleteSpace E] in
@[simp] private theorem toInterior_ofTensor (t : E ⊗[ℂ] F) :
    toInterior (φ := φ) (Pre.ofTensor t) = ofTensor E φ t := by
  simp [toInterior]

/-- `T ⊗ 1` on the algebraic interior tensor product, bounded by `‖T‖`. -/
private noncomputable def preMapLeft (T : AdjointableMap Bᵐᵒᵖ E E') :
    Pre E φ →L[ℂ] Pre E' φ :=
  LinearMap.mkContinuous
    ((Pre.linearEquivTensor E' φ).symm.toLinearMap ∘ₗ mapLeft F T ∘ₗ
      (Pre.linearEquivTensor E φ).toLinearMap) ‖T‖ fun t => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Pre.linearEquivTensor_apply, Pre.linearEquivTensor_symm_apply]
    rw [pre_norm_eq, pre_norm_eq]
    rw [← Real.sqrt_sq (norm_nonneg T), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ‖innerForm φ (mapLeft F T t.toTensor) (mapLeft F T t.toTensor)‖
        ≤ ‖(‖T‖ ^ 2 : ℝ) • innerForm φ t.toTensor t.toTensor‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg
            (innerForm_mapLeft_mapLeft_le φ T _) (innerForm_self_nonneg φ _)
      _ = ‖T‖ ^ 2 * ‖innerForm φ t.toTensor t.toTensor‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

@[simp] private theorem preMapLeft_ofTensor (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    preMapLeft (φ := φ) T (Pre.ofTensor t) = Pre.ofTensor (mapLeft F T t) := by
  simp [preMapLeft]

/-- `T ⊗ 1 : E ⊗_B F → E' ⊗_B F` as a continuous linear map. -/
private noncomputable def mapLeftCLM (T : AdjointableMap Bᵐᵒᵖ E E') :
    InteriorTensorProduct E φ →L[ℂ] InteriorTensorProduct E' φ :=
  liftCLM (toInterior.comp (preMapLeft T))

private theorem mapLeftCLM_ofTensor (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    mapLeftCLM (φ := φ) T (ofTensor E φ t) = ofTensor E' φ (mapLeft F T t) := by
  simp [mapLeftCLM]

private theorem inner_mapLeftCLM_left [CompleteSpace E'] (T : AdjointableMap Bᵐᵒᵖ E E')
    (z : InteriorTensorProduct E φ) (w : InteriorTensorProduct E' φ) :
    inner A (mapLeftCLM T z) w = inner A z (mapLeftCLM T.adjoint w) := by
  have hc₁ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct E' φ)
  have hc₂ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct E φ)
  refine induction_on z (isClosed_eq (hc₁.comp ((mapLeftCLM T).continuous.prodMk
    continuous_const)) (hc₂.comp (continuous_id.prodMk continuous_const))) fun t => ?_
  refine induction_on w (isClosed_eq (hc₁.comp (continuous_const.prodMk continuous_id))
    (hc₂.comp (continuous_const.prodMk (mapLeftCLM _).continuous))) fun t' => ?_
  rw [mapLeftCLM_ofTensor, mapLeftCLM_ofTensor, inner_ofTensor_ofTensor,
    inner_ofTensor_ofTensor, innerForm_mapLeft_left]

variable [CompleteSpace E']

variable (φ) in
/-- **The induced map** `T ⊗ 1 : E ⊗_B F → E' ⊗_B F`, `x ⊗ y ↦ T x ⊗ y`, of an adjointable map
`T : E → E'`; its adjoint is `T* ⊗ 1` (`adjoint_mapLeft`). -/
noncomputable def mapLeft (T : AdjointableMap Bᵐᵒᵖ E E') :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) where
  toContinuousLinearMap := mapLeftCLM T
  adjoint' := mapLeftCLM T.adjoint
  inner_map_eq' := inner_mapLeftCLM_left T

theorem mapLeft_ofTensor (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    mapLeft φ T (ofTensor E φ t) = ofTensor E' φ (InteriorTensor.mapLeft F T t) :=
  mapLeftCLM_ofTensor T t

@[simp] theorem mapLeft_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    mapLeft φ T (tmul E φ x y) = tmul E' φ (T x) y := by
  rw [← ofTensor_tmul, mapLeft_ofTensor, InteriorTensor.mapLeft_tmul, ofTensor_tmul]

/-- `(T ⊗ 1)* = T* ⊗ 1`. -/
@[simp] theorem adjoint_mapLeft (T : AdjointableMap Bᵐᵒᵖ E E') :
    (mapLeft φ T).adjoint = mapLeft φ T.adjoint :=
  AdjointableMap.ext fun w => AdjointableMap.adjoint_mk_apply _ _ _ w

/-- `‖T ⊗ 1‖ ≤ ‖T‖`. -/
theorem norm_mapLeft_le (T : AdjointableMap Bᵐᵒᵖ E E') : ‖mapLeft φ T‖ ≤ ‖T‖ := by
  rw [AdjointableMap.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  refine induction_on z (isClosed_le ((mapLeftCLM T).continuous.norm)
    (continuous_const.mul continuous_norm)) fun t => ?_
  change ‖mapLeftCLM T (ofTensor E φ t)‖ ≤ ‖T‖ * ‖ofTensor E φ t‖
  rw [mapLeftCLM_ofTensor, norm_ofTensor, norm_ofTensor]
  simpa using (preMapLeft (φ := φ) T).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (Pre.ofTensor t)

/-- `(S T) ⊗ 1 = (S ⊗ 1) (T ⊗ 1)`. -/
theorem mapLeft_comp [CompleteSpace E''] (S : AdjointableMap Bᵐᵒᵖ E' E'')
    (T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft φ (S.comp T) = (mapLeft φ S).comp (mapLeft φ T) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ 1 = 1`. -/
@[simp] theorem mapLeft_one :
    mapLeft φ (1 : AdjointableMap Bᵐᵒᵖ E E) = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

variable (E φ) in
/-- **The induced left action** `L_B(E) → L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, a unital
`⋆`-homomorphism. Composed with the left action of an `A'`–`B` correspondence `E`, it makes
`E ⊗_B F` an `A'`–`A` correspondence. -/
noncomputable def leftActionHom :
    AdjointableMap Bᵐᵒᵖ E E →⋆ₐ[ℂ] AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ) where
  toFun := mapLeft φ
  map_one' := mapLeft_one
  map_mul' S T := mapLeft_comp S T
  map_zero' := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp
  map_add' S T := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by
    simp [add_tmul]
  commutes' c := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' T := (adjoint_mapLeft T).symm

@[simp] theorem leftActionHom_apply (T : AdjointableMap Bᵐᵒᵖ E E) :
    leftActionHom E φ T = mapLeft φ T :=
  (rfl)

end InteriorTensorProduct

end TauCeti
