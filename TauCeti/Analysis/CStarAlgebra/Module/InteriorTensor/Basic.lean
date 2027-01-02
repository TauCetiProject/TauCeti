/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Action
public import TauCeti.Analysis.CStarAlgebra.Module.Completion
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Form
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Topology.Algebra.Module.Span

/-!
# The interior tensor product of Hilbert C⋆-modules

Let `E` be a right Hilbert `B`-module (`CStarModule Bᵐᵒᵖ E`), `F` a Hilbert C⋆-module over `A`
(`CStarModule A F`; for a right Hilbert `C`-module take `A = Cᵐᵒᵖ`), and
`φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F` a left action of `B` on `F`. The interior tensor product
`E ⊗_B F` is the completion of the algebraic tensor product `E ⊗[ℂ] F` for the positive form
`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A` of `TauCeti.InteriorTensor.innerForm`, with the
coefficient action `a • (x ⊗ y) = x ⊗ (a • y)` (Raeburn–Williams, Chapter 2). Null vectors are
identified in the completion, which is Hausdorff.

## Main declarations

* `TauCeti.InteriorTensor.coeffAction`, `innerForm_coeffAction_right`: the coefficient action on
  `E ⊗[ℂ] F` and the identity `⟨t, a • t'⟩ = a * ⟨t, t'⟩`.
* `TauCeti.InteriorTensor.Pre E φ`: the algebraic tensor product as a positive semidefinite
  `A`-module, built from `TauCeti.InteriorTensor.core` (`PosSemidefCStarModule.Core`).
* `TauCeti.InteriorTensorProduct E φ`: its completion, a Hilbert `A`-module (`CStarModule A`,
  `CompleteSpace`).
* `TauCeti.InteriorTensorProduct.instModuleMulOpposite`: over a unital C⋆-algebra `C`, an
  interior tensor product with a right Hilbert `C`-module is a right `C`-module.
* `TauCeti.InteriorTensorProduct.ofTensor : E ⊗[ℂ] F →ₗ[ℂ] E ⊗_B F` and `tmul`, with
  `inner_ofTensor_ofTensor`, `inner_tmul_tmul`, `smul_ofTensor`, `coeff_smul_tmul`.
* `TauCeti.InteriorTensorProduct.op_smul_tmul`: the balancing identity
  `x b ⊗ y = x ⊗ φ b y`.
* `TauCeti.InteriorTensorProduct.norm_tmul_le`, `continuous_tmul`: `‖x ⊗ y‖ ≤ ‖x‖ ‖y‖` and
  continuity of the elementary tensor.
* `TauCeti.InteriorTensorProduct.denseRange_ofTensor`, `topologicalClosure_span_range_tmul`:
  density of the algebraic tensor product and of the span of the elementary tensors.
* `TauCeti.InteriorTensorProduct.induction_on`, `TauCeti.InteriorTensorProduct.ext`: closed
  properties and continuous (semi)linear maps out of `E ⊗_B F` are determined on the algebraic
  tensor product, respectively on the elementary tensors.
* `TauCeti.InteriorTensorProduct.tmulRight E φ y`: the continuous linear map `x ↦ x ⊗ y`.
* `TauCeti.InteriorTensorProduct.topologicalClosure_span_image2_tmul`: elementary tensors of
  vectors from two sets with dense spans have dense span.
* `TauCeti.InteriorTensorProduct.ext_tmul_tmul`: continuous (semi)linear maps out of an iterated
  interior tensor product `(E ⊗_B M) ⊗_C F` are determined on the elementary tensors `x ⊗ m ⊗ y`.
* `TauCeti.InteriorTensorProduct.liftCLM`: the universal property of the completion, extending a
  continuous (semi)linear map on `Pre E φ` to `E ⊗_B F`, without changing its operator norm
  (`norm_liftCLM`).
* `TauCeti.InteriorTensorProduct.mapCLM`: a continuous linear map `Pre E φ →L[ℂ] Pre E' ψ`
  extended to `E ⊗_B F →L[ℂ] E' ⊗_B' F'`.
* `TauCeti.InteriorTensorProduct.unitaryOfInner`: an inner-product-preserving linear map with
  dense range from `Pre E φ` to a Hilbert `A`-module `G` extends to a module unitary
  `E ⊗_B F ≅ G`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct UniformSpace

namespace TauCeti

namespace InteriorTensor

section CoeffAction

variable {A B E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

variable (E) in
/-- The coefficient action `x ⊗ y ↦ x ⊗ (a • y)` of `a : A` on `E ⊗[ℂ] F`. -/
noncomputable def coeffAction (a : A) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F :=
  (CStarModule.smulCLM (E := F) a).toLinearMap.lTensor E

@[simp] theorem coeffAction_tmul (a : A) (x : E) (y : F) :
    coeffAction E a (x ⊗ₜ y) = x ⊗ₜ (a • y) := by
  simp [coeffAction]

variable [NonUnitalCStarAlgebra B] [PartialOrder B] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The form is `A`-linear in the second variable: `⟨t, a • t'⟩ = a * ⟨t, t'⟩`. -/
theorem innerForm_coeffAction_right (a : A) (t t' : E ⊗[ℂ] F) :
    innerForm φ t (coeffAction E a t') = a * innerForm φ t t' := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, mul_add]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | tmul x' y' => simp [AdjointableMap.map_smul_coeff]

end CoeffAction

section Pre

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The algebraic interior tensor product: `E ⊗[ℂ] F`, wrapped so that it can carry the
seminorm and the coefficient action of the interior tensor product of `E` and `(F, φ)`. -/
structure Pre (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) where
  /-- An element of `E ⊗[ℂ] F` as an element of the algebraic interior tensor product. -/
  ofTensor ::
  /-- The underlying element of `E ⊗[ℂ] F`. -/
  toTensor : E ⊗[ℂ] F

namespace Pre

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- `Pre E φ` is a copy of `E ⊗[ℂ] F`. -/
def equivTensor : Pre E φ ≃ E ⊗[ℂ] F where
  toFun := toTensor
  invFun := ofTensor
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instAddCommGroup : AddCommGroup (Pre E φ) :=
  (equivTensor E φ).addCommGroup

noncomputable instance instModule : Module ℂ (Pre E φ) :=
  (equivTensor E φ).addEquiv.module ℂ

/-- `Pre E φ` is linearly equivalent to `E ⊗[ℂ] F`. -/
noncomputable def linearEquivTensor : Pre E φ ≃ₗ[ℂ] E ⊗[ℂ] F :=
  (equivTensor E φ).addEquiv.linearEquiv ℂ

variable {E φ}

@[ext] theorem ext {t t' : Pre E φ} (h : t.toTensor = t'.toTensor) : t = t' :=
  (equivTensor E φ).injective h

@[simp] theorem toTensor_zero : (0 : Pre E φ).toTensor = 0 := (rfl)

@[simp] theorem toTensor_add (t t' : Pre E φ) : (t + t').toTensor = t.toTensor + t'.toTensor :=
  (rfl)

@[simp] theorem toTensor_neg (t : Pre E φ) : (-t).toTensor = -t.toTensor := (rfl)

@[simp] theorem toTensor_sub (t t' : Pre E φ) : (t - t').toTensor = t.toTensor - t'.toTensor :=
  (rfl)

@[simp] theorem toTensor_smul (c : ℂ) (t : Pre E φ) : (c • t).toTensor = c • t.toTensor :=
  (rfl)

@[simp] theorem ofTensor_zero : (ofTensor 0 : Pre E φ) = 0 := (rfl)

@[simp] theorem ofTensor_add (t t' : E ⊗[ℂ] F) :
    (ofTensor (t + t') : Pre E φ) = ofTensor t + ofTensor t' :=
  (rfl)

@[simp] theorem ofTensor_neg (t : E ⊗[ℂ] F) : (ofTensor (-t) : Pre E φ) = -ofTensor t := (rfl)

@[simp] theorem ofTensor_sub (t t' : E ⊗[ℂ] F) :
    (ofTensor (t - t') : Pre E φ) = ofTensor t - ofTensor t' :=
  (rfl)

@[simp] theorem ofTensor_smul (c : ℂ) (t : E ⊗[ℂ] F) :
    (ofTensor (c • t) : Pre E φ) = c • ofTensor t :=
  (rfl)

@[simp] theorem equivTensor_apply (t : Pre E φ) : equivTensor E φ t = t.toTensor := (rfl)

@[simp] theorem equivTensor_symm_apply (t : E ⊗[ℂ] F) :
    (equivTensor E φ).symm t = ofTensor t :=
  (rfl)

@[simp] theorem linearEquivTensor_apply (t : Pre E φ) : linearEquivTensor E φ t = t.toTensor :=
  (rfl)

@[simp] theorem linearEquivTensor_symm_apply (t : E ⊗[ℂ] F) :
    (linearEquivTensor E φ).symm t = ofTensor t :=
  (rfl)

variable [StarOrderedRing A]

noncomputable instance instSMul : SMul A (Pre E φ) :=
  ⟨fun a t ↦ ofTensor (coeffAction E a t.toTensor)⟩

@[simp] theorem toTensor_coeff_smul (a : A) (t : Pre E φ) :
    (a • t).toTensor = coeffAction E a t.toTensor :=
  (rfl)

@[simp] theorem ofTensor_coeff_smul (a : A) (t : E ⊗[ℂ] F) :
    (ofTensor (coeffAction E a t) : Pre E φ) = a • ofTensor t :=
  (rfl)

end Pre

end Pre

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The positive semidefinite `A`-valued inner product of `TauCeti.InteriorTensor.innerForm` on
the algebraic interior tensor product. -/
noncomputable def core : PosSemidefCStarModule.Core A (Pre E φ) where
  inner t t' := innerForm φ t.toTensor t'.toTensor
  inner_add_right := by simp
  inner_self_nonneg := innerForm_self_nonneg φ _
  inner_smul_right {a x y} := innerForm_coeffAction_right φ a x.toTensor y.toTensor
  inner_smul_right_complex := by simp
  star_inner x y := star_innerForm φ x.toTensor y.toTensor

noncomputable instance Pre.instSeminormedAddCommGroup : SeminormedAddCommGroup (Pre E φ) :=
  (core E φ).toSeminormedAddCommGroup denseRange_id

noncomputable instance Pre.instNormedSpace : NormedSpace ℂ (Pre E φ) :=
  (core E φ).toNormedSpace denseRange_id

noncomputable instance Pre.instPosSemidefCStarModule : PosSemidefCStarModule A (Pre E φ) :=
  (core E φ).toPosSemidefCStarModule

@[simp] theorem Pre.inner_def (t t' : Pre E φ) :
    inner A t t' = innerForm φ t.toTensor t'.toTensor :=
  (rfl)

end InteriorTensor

open InteriorTensor

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The interior tensor product `E ⊗_B F` of a right Hilbert `B`-module `E` and a Hilbert
`A`-module `F` with a left action `φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F`: the completion of the
algebraic tensor product `E ⊗[ℂ] F` for `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A`, a Hilbert
`A`-module. -/
def InteriorTensorProduct : Type _ := Completion (Pre E φ)

namespace InteriorTensorProduct

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (InteriorTensorProduct E φ) :=
  inferInstanceAs (NormedAddCommGroup (Completion (Pre E φ)))

noncomputable instance instNormedSpace : NormedSpace ℂ (InteriorTensorProduct E φ) :=
  inferInstanceAs (NormedSpace ℂ (Completion (Pre E φ)))

instance instCompleteSpace : CompleteSpace (InteriorTensorProduct E φ) :=
  inferInstanceAs (CompleteSpace (Completion (Pre E φ)))

noncomputable instance instSMul : SMul A (InteriorTensorProduct E φ) :=
  inferInstanceAs (SMul A (Completion (Pre E φ)))

noncomputable instance instCStarModule : CStarModule A (InteriorTensorProduct E φ) :=
  inferInstanceAs (CStarModule A (Completion (Pre E φ)))

/-- Over a unital C⋆-algebra `C`, the interior tensor product `E ⊗_B G` with a right Hilbert
`C`-module `G` is a right `C`-module. This is `CStarModule.module`. It is an instance for right
modules only, so that for `C = ℂ` it does not compete with the complex vector space structure. -/
noncomputable instance instModuleMulOpposite {C G : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Cᵐᵒᵖ G] [CStarModule Cᵐᵒᵖ G]
    (ψ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ G G) : Module Cᵐᵒᵖ (InteriorTensorProduct E ψ) :=
  CStarModule.module Cᵐᵒᵖ (InteriorTensorProduct E ψ)

/-- The algebraic tensor product `E ⊗[ℂ] F` mapped into the interior tensor product. -/
noncomputable def ofTensor : E ⊗[ℂ] F →ₗ[ℂ] InteriorTensorProduct E φ :=
  (Completion.toComplₗᵢ (𝕜 := ℂ) (E := Pre E φ)).toLinearMap ∘ₗ
    (Pre.linearEquivTensor E φ).symm.toLinearMap

variable {E φ}

private theorem ofTensor_apply (t : E ⊗[ℂ] F) :
    ofTensor E φ t = ((Pre.ofTensor t : Pre E φ) : Completion (Pre E φ)) :=
  (rfl)

/-- The norm of the interior tensor product on the algebraic tensor product is the seminorm of
`TauCeti.InteriorTensor.Pre`. -/
theorem norm_ofTensor (t : E ⊗[ℂ] F) : ‖ofTensor E φ t‖ = ‖(Pre.ofTensor t : Pre E φ)‖ := by
  rw [ofTensor_apply]
  exact Completion.norm_coe _

/-- The inner product of the interior tensor product on the algebraic tensor product is
`TauCeti.InteriorTensor.innerForm`. -/
@[simp] theorem inner_ofTensor_ofTensor (t t' : E ⊗[ℂ] F) :
    inner A (ofTensor E φ t) (ofTensor E φ t') = innerForm φ t t' := by
  rw [ofTensor_apply, ofTensor_apply]
  -- The synonym `InteriorTensorProduct E φ` carries the inner product of `Completion (Pre E φ)`.
  exact (PosSemidefCStarModule.inner_coe (A := A) _ _).trans (Pre.inner_def ..)

/-- The coefficient action on the algebraic tensor product: `a • ofTensor t = ofTensor (a • t)`. -/
@[simp] theorem smul_ofTensor (a : A) (t : E ⊗[ℂ] F) :
    a • ofTensor E φ t = ofTensor E φ (coeffAction E a t) :=
  -- `ofTensor E φ t` is the coercion `↑(Pre.ofTensor t)` into `Completion (Pre E φ)`
  -- (`ofTensor_apply`), whose `A`-action the synonym `InteriorTensorProduct E φ` inherits, and
  -- `a • Pre.ofTensor t` is `Pre.ofTensor (coeffAction E a t)` by definition of `Pre.instSMul`.
  (Completion.coe_smul a (Pre.ofTensor t : Pre E φ)).symm

/-- An element of the algebraic tensor product vanishes in the interior tensor product exactly
when it is a null vector of `TauCeti.InteriorTensor.innerForm`. -/
theorem ofTensor_eq_zero_iff {t : E ⊗[ℂ] F} : ofTensor E φ t = 0 ↔ innerForm φ t t = 0 := by
  rw [← CStarModule.inner_self (A := A), inner_ofTensor_ofTensor]

/-- Two elements of the algebraic tensor product agree in the interior tensor product exactly
when their difference is a null vector of `TauCeti.InteriorTensor.innerForm`. -/
theorem ofTensor_eq_ofTensor_iff {t t' : E ⊗[ℂ] F} :
    ofTensor E φ t = ofTensor E φ t' ↔ innerForm φ (t - t') (t - t') = 0 := by
  rw [← sub_eq_zero, ← map_sub, ofTensor_eq_zero_iff]

variable (E φ) in
/-- The elementary tensor `x ⊗ y` in the interior tensor product. -/
noncomputable def tmul (x : E) (y : F) : InteriorTensorProduct E φ := ofTensor E φ (x ⊗ₜ y)

@[simp] theorem ofTensor_tmul (x : E) (y : F) : ofTensor E φ (x ⊗ₜ y) = tmul E φ x y := (rfl)

/-- The inner product of elementary tensors: `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A`. -/
@[simp] theorem inner_tmul_tmul (x x' : E) (y y' : F) :
    inner A (tmul E φ x y) (tmul E φ x' y') = inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y') := by
  simp [← ofTensor_tmul]

@[simp] theorem zero_tmul (y : F) : tmul E φ (0 : E) y = 0 := by
  simp [← ofTensor_tmul]

@[simp] theorem tmul_zero (x : E) : tmul E φ x (0 : F) = 0 := by
  simp [← ofTensor_tmul]

theorem add_tmul (x₁ x₂ : E) (y : F) :
    tmul E φ (x₁ + x₂) y = tmul E φ x₁ y + tmul E φ x₂ y := by
  simp [← ofTensor_tmul, TensorProduct.add_tmul]

theorem tmul_add (x : E) (y₁ y₂ : F) :
    tmul E φ x (y₁ + y₂) = tmul E φ x y₁ + tmul E φ x y₂ := by
  simp [← ofTensor_tmul, TensorProduct.tmul_add]

theorem neg_tmul (x : E) (y : F) : tmul E φ (-x) y = -tmul E φ x y := by
  simp [← ofTensor_tmul, TensorProduct.neg_tmul]

theorem tmul_neg (x : E) (y : F) : tmul E φ x (-y) = -tmul E φ x y := by
  simp [← ofTensor_tmul, TensorProduct.tmul_neg]

theorem sub_tmul (x₁ x₂ : E) (y : F) :
    tmul E φ (x₁ - x₂) y = tmul E φ x₁ y - tmul E φ x₂ y := by
  simp [← ofTensor_tmul, TensorProduct.sub_tmul]

theorem tmul_sub (x : E) (y₁ y₂ : F) :
    tmul E φ x (y₁ - y₂) = tmul E φ x y₁ - tmul E φ x y₂ := by
  simp [← ofTensor_tmul, TensorProduct.tmul_sub]

theorem smul_tmul' (c : ℂ) (x : E) (y : F) :
    c • tmul E φ x y = tmul E φ (c • x) y := by
  rw [← ofTensor_tmul, ← ofTensor_tmul, ← map_smul, TensorProduct.smul_tmul']

@[simp] theorem tmul_smul (c : ℂ) (x : E) (y : F) :
    tmul E φ x (c • y) = c • tmul E φ x y := by
  simp [← ofTensor_tmul, TensorProduct.tmul_smul]

/-- `‖x ⊗ y‖ ≤ ‖x‖ ‖y‖` in the interior tensor product. -/
theorem norm_tmul_le (x : E) (y : F) : ‖tmul E φ x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, CStarModule.norm_sq_eq A, inner_tmul_tmul, CStarModule.norm_sq_eq Bᵐᵒᵖ (x := x),
    ← norm_unop, sq ‖y‖]
  set c := unop (inner Bᵐᵒᵖ x x)
  have h : ‖φ c y‖ ≤ ‖c‖ * ‖y‖ := ((φ c).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le_of_normedStarGroup φ c)
      (norm_nonneg y))
  calc ‖inner A y (φ c y)‖ ≤ ‖y‖ * ‖φ c y‖ := CStarModule.norm_inner_le F
    _ ≤ ‖y‖ * (‖c‖ * ‖y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖c‖ * (‖y‖ * ‖y‖) := by ring

/-- The elementary tensor `x ⊗ y` depends continuously on `(x, y)`. -/
@[fun_prop]
theorem continuous_tmul : Continuous fun p : E × F ↦ tmul E φ p.1 p.2 :=
  ((TensorProduct.curry (ofTensor E φ)).mkContinuous₂ 1 fun x y ↦ by
    simpa using norm_tmul_le x y).continuous₂

/-- The coefficient action on elementary tensors: `a • (x ⊗ y) = x ⊗ (a • y)`. -/
@[simp] theorem coeff_smul_tmul (a : A) (x : E) (y : F) :
    a • tmul E φ x y = tmul E φ x (a • y) := by
  rw [← ofTensor_tmul, smul_ofTensor, coeffAction_tmul, ofTensor_tmul]

/-- **The balancing identity** `x b ⊗ y = x ⊗ φ b y`. -/
theorem op_smul_tmul (b : B) (x : E) (y : F) :
    tmul E φ (op b • x) y = tmul E φ x (φ b y) := by
  rw [← ofTensor_tmul, ← ofTensor_tmul, ofTensor_eq_ofTensor_iff]
  exact innerForm_smul_tmul_sub_tmul_apply_left φ b x y _

variable (E φ) in
/-- The algebraic tensor product is dense in the interior tensor product. -/
theorem denseRange_ofTensor : DenseRange (ofTensor E φ) := by
  have h : ⇑(ofTensor E φ) = ((↑) : Pre E φ → Completion (Pre E φ)) ∘ Pre.ofTensor :=
    funext ofTensor_apply
  rw [h]
  exact Completion.denseRange_coe.comp (Pre.equivTensor E φ).symm.surjective.denseRange
    (Completion.continuous_coe _)

variable (E φ) in
/-- The span of the elementary tensors is dense in the interior tensor product. -/
theorem topologicalClosure_span_range_tmul :
    (Submodule.span ℂ (Set.range fun p : E × F ↦ tmul E φ p.1 p.2)).topologicalClosure = ⊤ := by
  have hspan : Submodule.span ℂ (Set.range fun p : E × F ↦ tmul E φ p.1 p.2) =
      LinearMap.range (ofTensor E φ) := by
    rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
    congr 1
    ext
    simp
  rw [hspan, ← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
  exact denseRange_ofTensor E φ

/-- Induction principle for closed predicates: a closed property holding on the image of the
algebraic tensor product holds everywhere. -/
@[elab_as_elim]
theorem induction_on {p : InteriorTensorProduct E φ → Prop} (z : InteriorTensorProduct E φ)
    (hp : IsClosed {z | p z}) (h : ∀ t, p (ofTensor E φ t)) : p z :=
  (denseRange_ofTensor E φ).induction_on z hp h

/-- Two continuous (semi)linear maps out of the interior tensor product agree once they agree on
the elementary tensors. -/
@[ext]
theorem ext {R G : Type*} [Semiring R] {σ : ℂ →+* R} [TopologicalSpace G] [AddCommMonoid G]
    [Module R G] [T2Space G] {f g : InteriorTensorProduct E φ →SL[σ] G}
    (h : ∀ x y, f (tmul E φ x y) = g (tmul E φ x y)) : f = g :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_span_range_tmul E φ))
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact h x y)

variable (E φ) in
/-- The continuous linear map `x ↦ x ⊗ y` from `E` to `E ⊗_B F` given by a vector `y : F`. -/
noncomputable def tmulRight (y : F) : E →L[ℂ] InteriorTensorProduct E φ :=
  LinearMap.mkContinuous
    { toFun x := tmul E φ x y
      map_add' x x' := add_tmul x x' y
      map_smul' c x := (smul_tmul' c x y).symm } ‖y‖
    fun x ↦ (norm_tmul_le x y).trans_eq (mul_comm _ _)

@[simp]
theorem tmulRight_apply (x : E) (y : F) : tmulRight E φ y x = tmul E φ x y := (rfl)

/-- Elementary tensors of vectors from two sets with dense spans have dense span. -/
theorem topologicalClosure_span_image2_tmul {s : Set E} {t : Set F}
    (hs : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (ht : (Submodule.span ℂ t).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.image2 (tmul E φ) s t)).topologicalClosure = ⊤ := by
  set M := (Submodule.span ℂ (Set.image2 (tmul E φ) s t)).topologicalClosure
  have hMc : IsClosed (M : Set (InteriorTensorProduct E φ)) :=
    Submodule.isClosed_topologicalClosure _
  have h (x : E) (y : F) : tmul E φ x y ∈ M := by
    have := (TensorProduct.curry (ofTensor E φ)).apply_apply_mem_of_mem_topologicalClosure_span
      (fun x ↦ (continuous_tmul.comp (continuous_const.prodMk continuous_id :
        Continuous fun y : F ↦ (x, y))).congr fun y ↦ by simp)
      (fun y ↦ (tmulRight E φ y).continuous.congr fun x ↦ by simp) hMc
      (fun x hx y hy ↦ by
        simpa only [TensorProduct.curry_apply, ofTensor_tmul] using
          Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_image2_of_mem hx hy)))
      (hs ▸ Submodule.mem_top (x := x)) (ht ▸ Submodule.mem_top (x := y))
    simpa only [TensorProduct.curry_apply, ofTensor_tmul] using this
  rw [eq_top_iff, ← topologicalClosure_span_range_tmul E φ]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (Set.range_subset_iff.2 fun p ↦ h p.1 p.2)) hMc

/-- Two continuous (semi)linear maps out of an iterated interior tensor product `(E ⊗_B M) ⊗_C F`
agree once they agree on the elementary tensors `x ⊗ m ⊗ y`. -/
theorem ext_tmul_tmul {C M R G : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Cᵐᵒᵖ M] [CStarModule Cᵐᵒᵖ M]
    {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ M M} {χ : C →⋆ₙₐ[ℂ] AdjointableMap A F F}
    [Semiring R] {σ : ℂ →+* R} [TopologicalSpace G] [AddCommMonoid G] [Module R G] [T2Space G]
    {f g : InteriorTensorProduct (InteriorTensorProduct E φ) χ →SL[σ] G}
    (h : ∀ x m y, f (tmul _ χ (tmul E φ x m) y) = g (tmul _ χ (tmul E φ x m) y)) : f = g := by
  refine ext fun z y ↦ ?_
  have hz : f.comp (tmulRight _ χ y) = g.comp (tmulRight _ χ y) :=
    ext fun x m ↦ by simpa using h x m y
  simpa using DFunLike.congr_fun hz z

section Lift

variable {R G : Type*} [Semiring R] {σ : ℂ →+* R} [AddCommGroup G] [UniformSpace G]
  [IsUniformAddGroup G] [T0Space G] [CompleteSpace G] [Module R G]
  [UniformContinuousConstSMul R G]

/-- The universal property of the completion: a continuous (semi)linear map out of the algebraic
interior tensor product `Pre E φ`, continuous for the seminorm of
`TauCeti.InteriorTensor.innerForm`, extends uniquely to `E ⊗_B F`. -/
noncomputable def liftCLM (f : Pre E φ →SL[σ] G) : InteriorTensorProduct E φ →SL[σ] G :=
  -- `InteriorTensorProduct E φ` is `Completion (Pre E φ)`, with its instances.
  f.fromCompletion

/-- `TauCeti.InteriorTensorProduct.liftCLM f` extends `f`. -/
@[simp] theorem liftCLM_ofTensor (f : Pre E φ →SL[σ] G) (t : E ⊗[ℂ] F) :
    liftCLM f (ofTensor E φ t) = f (Pre.ofTensor t) := by
  rw [ofTensor_apply]
  exact f.fromCompletion_apply_coe _

/-- `TauCeti.InteriorTensorProduct.liftCLM f` on elementary tensors. -/
@[simp] theorem liftCLM_tmul (f : Pre E φ →SL[σ] G) (x : E) (y : F) :
    liftCLM f (tmul E φ x y) = f (Pre.ofTensor (x ⊗ₜ y)) :=
  liftCLM_ofTensor f _

/-- `TauCeti.InteriorTensorProduct.liftCLM f` is the only continuous extension of `f`. -/
theorem liftCLM_unique (f : Pre E φ →SL[σ] G) (g : InteriorTensorProduct E φ →SL[σ] G)
    (h : ∀ t, g (ofTensor E φ t) = f (Pre.ofTensor t)) : liftCLM f = g :=
  -- `ofTensor E φ t` is the coercion `↑(Pre.ofTensor t)` (`ofTensor_apply`).
  f.fromCompletion_unique g fun t ↦ (h t.toTensor).symm

end Lift

/-- `TauCeti.InteriorTensorProduct.liftCLM` preserves the operator norm. -/
@[simp] theorem norm_liftCLM {𝕜 G : Type*} [NontriviallyNormedField 𝕜] {σ : ℂ →+* 𝕜}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] (f : Pre E φ →SL[σ] G) :
    ‖liftCLM f‖ = ‖f‖ :=
  f.norm_fromCompletion

section Map

variable {B' E' F' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']
  {ψ : B' →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

/-- A continuous linear map of algebraic interior tensor products, extended to the interior
tensor products (`ContinuousLinearMap.completion`). -/
noncomputable def mapCLM (f : Pre E φ →L[ℂ] Pre E' ψ) :
    InteriorTensorProduct E φ →L[ℂ] InteriorTensorProduct E' ψ :=
  -- `InteriorTensorProduct E φ` is `Completion (Pre E φ)`, with its instances.
  f.completion

/-- `TauCeti.InteriorTensorProduct.mapCLM f` extends `f`. -/
@[simp] theorem mapCLM_ofTensor (f : Pre E φ →L[ℂ] Pre E' ψ) (t : E ⊗[ℂ] F) :
    mapCLM f (ofTensor E φ t) = ofTensor E' ψ (f (Pre.ofTensor t)).toTensor := by
  rw [ofTensor_apply, ofTensor_apply]
  exact f.completion_apply_coe _

end Map

section Unitary

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
  [CompleteSpace G]

/-- A `ℂ`-linear map `f` from the algebraic interior tensor product `Pre E φ` to a complete
Hilbert `A`-module `G` that preserves the `A`-valued inner product and has dense range extends to
a module unitary `E ⊗_B F ≅ G`. -/
noncomputable def unitaryOfInner (f : Pre E φ →ₗ[ℂ] G)
    (hf : ∀ t t', inner A (f t) (f t') = inner A t t') (hd : DenseRange f) :
    CStarModuleUnitary A (InteriorTensorProduct E φ) G where
  -- `InteriorTensorProduct E φ` is `Completion (Pre E φ)`, with its instances.
  toLinearIsometryEquiv :=
    IsPosSemidefCStarModuleAlong.equivOfInner (NonUnitalStarAlgHom.id ℂ A) f hf hd
  inner_map_map' := IsPosSemidefCStarModuleAlong.inner_equivOfInner denseRange_id f hf hd

/-- `TauCeti.InteriorTensorProduct.unitaryOfInner f` extends `f`. -/
@[simp] theorem unitaryOfInner_ofTensor (f : Pre E φ →ₗ[ℂ] G)
    (hf : ∀ t t', inner A (f t) (f t') = inner A t t') (hd : DenseRange f) (t : E ⊗[ℂ] F) :
    unitaryOfInner f hf hd (ofTensor E φ t) = f (Pre.ofTensor t) := by
  rw [ofTensor_apply]
  exact IsPosSemidefCStarModuleAlong.equivOfInner_coe _ f hf hd _

/-- `TauCeti.InteriorTensorProduct.unitaryOfInner f` on elementary tensors. -/
@[simp] theorem unitaryOfInner_tmul (f : Pre E φ →ₗ[ℂ] G)
    (hf : ∀ t t', inner A (f t) (f t') = inner A t t') (hd : DenseRange f) (x : E) (y : F) :
    unitaryOfInner f hf hd (tmul E φ x y) = f (Pre.ofTensor (x ⊗ₜ y)) :=
  unitaryOfInner_ofTensor f hf hd _

/-- The inverse of `TauCeti.InteriorTensorProduct.unitaryOfInner f` sends `f t` back to `t`. -/
@[simp] theorem unitaryOfInner_symm_apply (f : Pre E φ →ₗ[ℂ] G)
    (hf : ∀ t t', inner A (f t) (f t') = inner A t t') (hd : DenseRange f) (t : E ⊗[ℂ] F) :
    (unitaryOfInner f hf hd).symm (f (Pre.ofTensor t)) = ofTensor E φ t :=
  (unitaryOfInner f hf hd).symm_apply_eq.2 (unitaryOfInner_ofTensor f hf hd t).symm

/-- The inverse of `TauCeti.InteriorTensorProduct.unitaryOfInner f` on images of elementary
tensors. -/
theorem unitaryOfInner_symm_tmul (f : Pre E φ →ₗ[ℂ] G)
    (hf : ∀ t t', inner A (f t) (f t') = inner A t t') (hd : DenseRange f) (x : E) (y : F) :
    (unitaryOfInner f hf hd).symm (f (Pre.ofTensor (x ⊗ₜ y))) = tmul E φ x y :=
  unitaryOfInner_symm_apply f hf hd _

end Unitary

end InteriorTensorProduct

end TauCeti
