/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.WedgeNorm
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Adjoint
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Algebra.Module.TransferInstance

/-!
# Covectors with the Gram norm

`TauCeti.Covector V k` wraps continuous alternating real-valued forms. On a finite-dimensional
real inner product space it carries the Hilbert norm transported from the exterior power via
`TauCeti.alternatingFormEquiv`. Its native-form equivalence compares this norm with the operator
norm, while its musical isometry identifies it with the exterior power. This supplies Hilbert
fibres for spaces of square-integrable differential forms.

The wrapper and algebraic transport follow Mathlib's `WithLp` construction.
-/

public section

noncomputable section

open Module exteriorPower Set
open scoped RealInnerProductSpace

namespace TauCeti

section Normed

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)

/-- Continuous alternating real-valued forms, with a separate carrier for the Gram norm. -/
structure Covector where
  /-- Wrap a continuous alternating form as a covector. -/
  toCovector ::
  /-- The underlying continuous alternating form. -/
  ofCovector : V [⋀^Fin k]→L[ℝ] ℝ

namespace Covector

instance : AddCommGroup (Covector V k) :=
  ({ toFun := ofCovector
     invFun := toCovector
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } : Covector V k ≃ (V [⋀^Fin k]→L[ℝ] ℝ)).addCommGroup

instance : SMul ℝ (Covector V k) where
  smul c α := toCovector (c • α.ofCovector)

instance : Module ℝ (Covector V k) :=
  ({ toFun := ofCovector
     invFun := toCovector
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } :
      Covector V k ≃+ (V [⋀^Fin k]→L[ℝ] ℝ)).module ℝ

variable {V k}

@[simp] theorem ofCovector_toCovector (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (toCovector α).ofCovector = α := (rfl)

@[simp] theorem toCovector_ofCovector (α : Covector V k) :
    toCovector α.ofCovector = α := (rfl)

@[ext] theorem ext {α β : Covector V k} (h : α.ofCovector = β.ofCovector) : α = β := by
  cases α
  cases β
  cases h
  rfl

@[simp] theorem ofCovector_zero : (0 : Covector V k).ofCovector = 0 := (rfl)

@[simp] theorem ofCovector_add (α β : Covector V k) :
    (α + β).ofCovector = α.ofCovector + β.ofCovector := (rfl)

@[simp] theorem ofCovector_smul (c : ℝ) (α : Covector V k) :
    (c • α).ofCovector = c • α.ofCovector := (rfl)

@[simp] theorem ofCovector_neg (α : Covector V k) :
    (-α).ofCovector = -α.ofCovector := (rfl)

@[simp] theorem ofCovector_sub (α β : Covector V k) :
    (α - β).ofCovector = α.ofCovector - β.ofCovector := (rfl)

@[simp] theorem toCovector_zero : toCovector (0 : V [⋀^Fin k]→L[ℝ] ℝ) = 0 := (rfl)

@[simp] theorem toCovector_add (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    toCovector (α + β) = toCovector α + toCovector β := (rfl)

@[simp] theorem toCovector_smul (c : ℝ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    toCovector (c • α) = c • toCovector α := (rfl)

@[simp] theorem toCovector_neg (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    toCovector (-α) = -toCovector α := (rfl)

@[simp] theorem toCovector_sub (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    toCovector (α - β) = toCovector α - toCovector β := (rfl)

variable (V k)

/-- Forgetting the wrapper is a linear equivalence with the native continuous forms. -/
def ofCovectorₗ : Covector V k ≃ₗ[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) where
  toFun := ofCovector
  invFun := toCovector
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp] theorem ofCovectorₗ_apply (α : Covector V k) :
    ofCovectorₗ V k α = α.ofCovector := by
  simp [ofCovectorₗ]

@[simp] theorem ofCovectorₗ_symm_apply (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (ofCovectorₗ V k).symm α = toCovector α := by
  simp [ofCovectorₗ]

end Covector
end Normed

namespace Covector

section Hilbert

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (k : ℕ)

/-- The Gram norm is induced by the musical identification with the exterior power. -/
instance : NormedAddCommGroup (Covector V k) :=
  NormedAddCommGroup.induced _ _
    ((ofCovectorₗ V k).trans (alternatingFormEquiv V k).symm)
    ((ofCovectorₗ V k).trans (alternatingFormEquiv V k).symm).injective

instance : NormedSpace ℝ (Covector V k) := by
  exact NormedSpace.induced ℝ _ _ ((ofCovectorₗ V k).trans (alternatingFormEquiv V k).symm)

/-- The inner product of covectors is the Gram inner product of alternating forms. -/
instance : InnerProductSpace ℝ (Covector V k) := by
  exact InnerProductSpace.induced ((ofCovectorₗ V k).trans (alternatingFormEquiv V k).symm)

instance : FiniteDimensional ℝ (Covector V k) :=
  ((ofCovectorₗ V k).trans (alternatingFormEquiv V k).symm).symm.finiteDimensional

/-- The musical identification of covectors with the exterior power, as a surjective isometry. -/
def toExteriorPower : Covector V k ≃ₗᵢ[ℝ] ⋀[ℝ]^k V where
  __ := (ofCovectorₗ V k).trans (alternatingFormEquiv V k).symm
  norm_map' _ := (rfl)

@[simp] theorem toExteriorPower_apply (α : Covector V k) :
    toExteriorPower V k α = (alternatingFormEquiv V k).symm α.ofCovector := by
  simp [toExteriorPower]

@[simp] theorem toExteriorPower_symm_apply (α : ⋀[ℝ]^k V) :
    (toExteriorPower V k).symm α = toCovector (alternatingFormEquiv V k α) := by
  apply (toExteriorPower V k).injective
  rw [LinearIsometryEquiv.apply_symm_apply, toExteriorPower_apply, ofCovector_toCovector,
    LinearEquiv.symm_apply_apply]

variable {V k}

/-- The Hilbert inner product is the pointwise Gram inner product of the native forms. -/
theorem inner_eq_alternatingFormInner (α β : Covector V k) :
    ⟪α, β⟫ = alternatingFormInner V k α.ofCovector β.ofCovector := by
  rw [← (toExteriorPower V k).inner_map_map, toExteriorPower_apply, toExteriorPower_apply,
    alternatingFormInner_apply]

/-- The Hilbert norm is the square root of the Gram quadratic form. -/
theorem norm_eq_sqrt_alternatingFormInner (α : Covector V k) :
    ‖α‖ = √(alternatingFormInner V k α.ofCovector α.ofCovector) := by
  rw [← (toExteriorPower V k).norm_map, toExteriorPower_apply]
  exact α.ofCovector.sqrt_alternatingFormInner_self.symm

/-- The operator norm of the underlying form is bounded by its Hilbert norm. -/
theorem norm_ofCovector_le (α : Covector V k) : ‖α.ofCovector‖ ≤ ‖α‖ := by
  rw [norm_eq_sqrt_alternatingFormInner]
  exact α.ofCovector.norm_le_sqrt_alternatingFormInner_self

/-- The Hilbert norm is bounded by `√(dim V choose k)` times the operator norm. -/
theorem norm_le_sqrt_choose_mul_norm_ofCovector (α : Covector V k) :
    ‖α‖ ≤ √((finrank ℝ V).choose k) * ‖α.ofCovector‖ := by
  rw [norm_eq_sqrt_alternatingFormInner]
  exact α.ofCovector.sqrt_alternatingFormInner_self_le

variable (V k)

/-- Forgetting the wrapper is a continuous linear equivalence for the Gram and operator norms. -/
def ofCovectorL : Covector V k ≃L[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (ofCovectorₗ V k).toContinuousLinearEquiv

@[simp] theorem ofCovectorL_apply (α : Covector V k) :
    ofCovectorL V k α = α.ofCovector := by
  simp [ofCovectorL]

@[simp] theorem ofCovectorL_symm_apply (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (ofCovectorL V k).symm α = toCovector α := by
  simp [ofCovectorL]

variable {V k}

/-- Evaluation of a Gram-normed covector on a fixed tuple of vectors, as a continuous linear
functional. -/
def coefficientCLM (v : Fin k → V) : Covector V k →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.apply ℝ V ℝ v).comp (ofCovectorL V k).toContinuousLinearMap

/-- The coefficient functional evaluates the underlying alternating form on the fixed tuple. -/
@[simp] theorem coefficientCLM_apply (v : Fin k → V) (α : Covector V k) :
    coefficientCLM v α = α.ofCovector v := by
  simp [coefficientCLM]

/-- In an orthonormal basis the Gram inner product is the sum of products of coefficients. -/
theorem inner_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V) (α β : Covector V k) :
    ⟪α, β⟫ = ∑ s : powersetCard ι k,
      α.ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
        β.ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  rw [inner_eq_alternatingFormInner]
  exact alternatingFormInner_eq_sum b _ _

/-- A covector of degree zero, the constant `c`, has Gram norm `|c|`. -/
@[simp]
theorem norm_toCovector_constOfIsEmpty (c : ℝ) :
    ‖toCovector (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c)‖ = |c| := by
  rw [norm_eq_sqrt_alternatingFormInner, alternatingFormInner_zero_apply _ _ Fin.elim0,
    ofCovector_toCovector]
  simp [Real.sqrt_mul_self_eq_abs]

variable (V) in
/-- Scalars as degree-zero covectors, with the Gram norm. -/
def ofReal : ℝ ≃ₗᵢ[ℝ] Covector V 0 where
  toLinearEquiv := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V ℝ (Fin 0)).toLinearEquiv.trans
    (ofCovectorₗ V 0).symm
  norm_map' c := by simp [Real.norm_eq_abs]

@[simp]
theorem ofReal_apply (c : ℝ) :
    ofReal V c = toCovector (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c) := by
  simp [ofReal]

@[simp]
theorem ofReal_symm_apply (α : Covector V 0) :
    (ofReal V).symm α = α.ofCovector 0 := by
  obtain ⟨c, rfl⟩ := (ofReal V).surjective α
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp

variable (V) in
/-- The metric duality sending a vector to the one-form given by its inner product.
In degree one the Gram norm agrees with the operator norm. -/
def ofVector : V ≃ₗᵢ[ℝ] Covector V 1 where
  toLinearEquiv := ((InnerProductSpace.toDual ℝ V).toLinearEquiv.trans
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearEquiv).trans
      (ofCovectorₗ V 1).symm
  norm_map' v := by
    rw [norm_eq_sqrt_alternatingFormInner,
      ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one]
    simp

@[simp]
theorem ofVector_apply (v : V) :
    ofVector V v = toCovector
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ v)) := by
  apply ext
  ext w
  simp [ofVector]

/-- The vector dual to a one-form represents its evaluation by the inner product. -/
@[simp]
theorem inner_ofVector_symm_apply (α : Covector V 1) (v : V) :
    ⟪(ofVector V).symm α, v⟫ = α.ofCovector ![v] := by
  obtain ⟨u, rfl⟩ := (ofVector V).surjective α
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp

end Hilbert

section Pullback

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] (k : ℕ)

variable {k} in
/-- Pullback of a covector is jointly continuous in the covector and the linear map. -/
theorem continuous_toCovector_compContinuousLinearMap :
    Continuous (fun p : Covector W k × (V →L[ℝ] W) ↦
      toCovector (p.1.ofCovector.compContinuousLinearMap p.2)) := by
  simpa only [Function.comp_def, ofCovectorL_apply, ofCovectorL_symm_apply]
    using (ofCovectorL V k).symm.continuous.comp
      (((ofCovectorL W k).continuous.comp continuous_fst).compContinuousLinearMap continuous_snd)

variable {k} in
/-- Musical identification sends pullback by a linear map to the exterior power of its adjoint. -/
theorem toExteriorPower_compContinuousLinearMap (α : Covector W k) (L : V →L[ℝ] W) :
    toExteriorPower V k (toCovector (α.ofCovector.compContinuousLinearMap L)) =
      exteriorPower.map k L.toLinearMap.adjoint (toExteriorPower W k α) := by
  refine exteriorPower.ext_inner_ιMulti fun v ↦ ?_
  rw [← exteriorPower.adjoint_map, LinearMap.adjoint_inner_left]
  simp [exteriorPower.map_apply_ιMulti]

variable {k} in
/-- The Gram norm of a pullback is controlled by the exterior power of the adjoint. -/
theorem norm_compContinuousLinearMap_le_wedgeNorm (α : Covector W k) (L : V →L[ℝ] W) :
    ‖toCovector (α.ofCovector.compContinuousLinearMap L)‖ ≤
      ContinuousLinearMap.wedgeNorm k L.adjoint * ‖α‖ := by
  rw [← (toExteriorPower V k).norm_map, toExteriorPower_compContinuousLinearMap,
    ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.wedgeNorm_def]
  simpa only [LinearMap.coe_toContinuousLinearMap', LinearIsometryEquiv.norm_map] using
    (exteriorPower.map k L.adjoint.toLinearMap).toContinuousLinearMap.le_opNorm
      (toExteriorPower W k α)

variable {k} in
/-- Pullback on degree-`k` covectors increases the Gram norm by at most a factor of `‖L‖ ^ k`. -/
theorem norm_compContinuousLinearMap_le (α : Covector W k) (L : V →L[ℝ] W) :
    ‖toCovector (α.ofCovector.compContinuousLinearMap L)‖ ≤ ‖L‖ ^ k * ‖α‖ := by
  refine (α.norm_compContinuousLinearMap_le_wedgeNorm L).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [ContinuousLinearMap.adjoint.norm_map] using
    ContinuousLinearMap.wedgeNorm_le_norm_pow k L.adjoint

/-- Pullback by a linear isometric equivalence acts isometrically on the Gram norm. -/
def pullback (e : V ≃ₗᵢ[ℝ] W) : Covector W k ≃ₗᵢ[ℝ] Covector V k :=
  (toExteriorPower W k).trans
    (((e.symm.toLinearEquiv.exteriorPower k).isometryOfInner
      (fun x y ↦ exteriorPower.inner_map_map e.symm.toLinearIsometry x y)).trans
        (toExteriorPower V k).symm)

/-- Musical identification sends pullback to the exterior power of the inverse isometry. -/
theorem toExteriorPower_pullback (e : V ≃ₗᵢ[ℝ] W) (α : Covector W k) :
    toExteriorPower V k (pullback k e α) =
      exteriorPower.map k e.symm.toLinearMap (toExteriorPower W k α) := by
  simp [pullback, LinearEquiv.exteriorPower]

/-- Pullback of a covector is precomposition of its native form with the isometry. -/
@[simp] theorem ofCovector_pullback (e : V ≃ₗᵢ[ℝ] W) (α : Covector W k) :
    (pullback k e α).ofCovector =
      α.ofCovector.compContinuousLinearMap e.toContinuousLinearMap := by
  have h := e.symm.toLinearIsometry.alternatingFormEquiv_map (toExteriorPower W k α)
  have hα : alternatingFormEquiv W k (toExteriorPower W k α) = α.ofCovector := by
    simp
  have he : e.symm.toLinearIsometry.toLinearMap = e.symm.toLinearMap := by
    ext x
    rfl
  rw [hα, he, ← toExteriorPower_pullback] at h
  simp only [toExteriorPower_apply, LinearEquiv.apply_symm_apply] at h
  ext v
  have hv := DFunLike.congr_fun h (e ∘ v)
  simpa [Function.comp_def] using hv

end Pullback
end Covector
end TauCeti

namespace LinearIsometryEquiv

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Pulling alternating forms back along a linear isometric equivalence preserves their pointwise
inner product. -/
@[simp]
theorem alternatingFormInner_compContinuousLinearMap (e : V ≃ₗᵢ[ℝ] W) {k : ℕ}
    (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (α.compContinuousLinearMap e.toContinuousLinearMap)
        (β.compContinuousLinearMap e.toContinuousLinearMap) =
      alternatingFormInner W k α β := by
  rw [← Covector.ofCovector_toCovector α, ← Covector.ofCovector_toCovector β,
    ← Covector.ofCovector_pullback, ← Covector.ofCovector_pullback,
    ← Covector.inner_eq_alternatingFormInner, ← Covector.inner_eq_alternatingFormInner,
    LinearIsometryEquiv.inner_map_map]

/-- **Forms read in an isometric frame.** If, through the linear isometric equivalence
`e : V ≃ W`, the `k`-vectors `a` and `b` of `W` represent the `k`-forms `α` and `β` of `V`, in the
sense that `α (v₁, …, vₖ) = ⟪a, e v₁ ∧ ⋯ ∧ e vₖ⟫` and `β (v₁, …, vₖ) = ⟪b, e v₁ ∧ ⋯ ∧ e vₖ⟫`, then
the inner product of the `k`-vectors is the pointwise inner product of the forms. -/
theorem inner_eq_alternatingFormInner_of_inner_ιMulti_eq (e : V ≃ₗᵢ[ℝ] W) {k : ℕ}
    {α β : V [⋀^Fin k]→L[ℝ] ℝ} {a b : ⋀[ℝ]^k W}
    (ha : ∀ v, ⟪a, ιMulti ℝ k (e ∘ v)⟫ = α v) (hb : ∀ v, ⟪b, ιMulti ℝ k (e ∘ v)⟫ = β v) :
    ⟪a, b⟫ = alternatingFormInner V k α β := by
  rw [e.eq_compContinuousLinearMap_alternatingFormEquiv ha,
    e.eq_compContinuousLinearMap_alternatingFormEquiv hb,
    alternatingFormInner_compContinuousLinearMap, alternatingFormInner_alternatingFormEquiv]

end LinearIsometryEquiv
