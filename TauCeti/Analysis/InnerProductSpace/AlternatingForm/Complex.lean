/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.AlmostComplexType
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# The Hermitian Gram product of complex-valued forms and its type decomposition

Let `V` be a finite-dimensional real inner product space. The fibres of the bundle of
complex-valued differential `k`-forms are the continuous real alternating maps
`V [⋀^Fin k]→L[ℝ] ℂ`. Complexifying the metric identification `TauCeti.alternatingFormEquiv` of
real forms with `⋀ᵏ V` identifies them with the complexified exterior power `ℂ ⊗[ℝ] ⋀ᵏ V`: the
complexified `k`-vector `z ⊗ x` is sent to the form `v ↦ z ⟪x, v₁ ∧ ⋯ ∧ vₖ⟫`
(`TauCeti.complexAlternatingFormEquiv`). Transporting the Hermitian Gram metric of
`ℂ ⊗[ℝ] ⋀ᵏ V`, the sesquilinear complexification of the inner product of `⋀ᵏ V`, defines the
**Hermitian Gram product** of complex-valued forms (`TauCeti.complexAlternatingFormInner`),
conjugate-linear in the first argument. Writing forms by their real and imaginary parts,

`h(a + i b, c + i d) = ⟨a, c⟩ + ⟨b, d⟩ + i (⟨a, d⟩ - ⟨b, c⟩)`

for the inner product `⟨·, ·⟩` of real forms (`TauCeti.alternatingFormInner`). It is Hermitian
and positive definite.

For a skew-adjoint endomorphism `J` of `V`, for instance an orthogonal complex structure, the
identification exchanges the types: a complexified `k`-vector of type `(q,p)`
(`exteriorPower.typeSubmodule`) is sent to a form of type `(p,q)`
(`ContinuousAlternatingMap.IsOfType`), and conversely
(`TauCeti.isOfType_complexAlternatingFormEquiv_iff`). Indeed the derivation action of `J` on the
form of `x` is the form of `-J • x`, because `J` acts skew-adjointly on `⋀ᵏ V`. Since distinct
types of complexified `k`-vectors are orthogonal
(`exteriorPower.sesqComplexification_eq_zero_of_mem_typeSubmodule`), **forms of distinct types
are orthogonal** for the Hermitian Gram product
(`ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero`). For a complex
structure, `J² = -1`, every form is the sum of its components of each type, so the type
decomposition of `k`-forms is an orthogonal splitting
(`TauCeti.complexAlternatingFormInner_eq_sum_typeProjection`) and the type projections are
orthogonal projections (`TauCeti.complexAlternatingFormInner_typeProjection_left_eq_right`).

These are the pointwise metric facts behind the orthogonal type splitting of complex-valued
differential forms on a Hermitian manifold, through which the formal adjoint of `∂bar` is the
component of the formal adjoint of `d` of the right type.

## Main definitions

* `TauCeti.complexAlternatingFormEquiv`: the complex-linear equivalence
  `ℂ ⊗[ℝ] ⋀ᵏ V ≃ₗ[ℂ] V [⋀^Fin k]→L[ℝ] ℂ`.
* `TauCeti.complexAlternatingFormInner`: the Hermitian Gram product of complex-valued `k`-forms.

## Main results

* `TauCeti.complexAlternatingFormInner_eq`: the Hermitian Gram product through real and imaginary
  parts.
* `TauCeti.complexAlternatingFormInner_conj`, `TauCeti.complexAlternatingFormInner_self`,
  `TauCeti.complexAlternatingFormInner_self_eq_zero`: it is Hermitian and positive definite.
* `TauCeti.isOfType_complexAlternatingFormEquiv_iff`,
  `TauCeti.isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule`: for skew-adjoint `J`,
  the identification sends the complexified `k`-vectors of type `(q,p)` to the forms of type
  `(p,q)`.
* `ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero`: forms of distinct
  types are orthogonal.
* `TauCeti.complexAlternatingFormInner_eq_sum_typeProjection`,
  `TauCeti.complexAlternatingFormInner_typeProjection_left_eq_right`: for an orthogonal complex
  structure the type decomposition is an orthogonal splitting.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 1.2.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5.
-/

public section

noncomputable section

open Complex Module exteriorPower
open scoped TensorProduct RealInnerProductSpace ComplexConjugate ComplexOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

namespace TauCeti

/-! ### Real and imaginary parts of complex-valued alternating maps -/

section ReIm

variable {M ι : Type*} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M]

/-- The real part of a real-valued alternating map, viewed as complex-valued, is itself. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_ofRealCLM (c : M [⋀^ι]→L[ℝ] ℝ) :
    reCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap c) = c := by
  ext v
  simp

/-- The imaginary part of a real-valued alternating map, viewed as complex-valued, is zero. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_ofRealCLM (c : M [⋀^ι]→L[ℝ] ℝ) :
    imCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap c) = 0 := by
  ext v
  simp

/-- A complex-valued alternating map is zero exactly when its real and imaginary parts are. -/
theorem reCLM_imCLM_compContinuousAlternatingMap_eq_zero_iff {α : M [⋀^ι]→L[ℝ] ℂ} :
    reCLM.compContinuousAlternatingMap α = 0 ∧ imCLM.compContinuousAlternatingMap α = 0 ↔
      α = 0 := by
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, fun h ↦ ⟨by ext; simp [h], by ext; simp [h]⟩⟩
  ext v
  apply Complex.ext
  · simpa using congrArg (fun a : M [⋀^ι]→L[ℝ] ℝ ↦ a v) hre
  · simpa using congrArg (fun a : M [⋀^ι]→L[ℝ] ℝ ↦ a v) him

end ReIm

/-! ### Complex-valued forms as complexified `k`-vectors -/

variable (V k) in
/-- The real-linear map sending `x ∈ ⋀ᵏ V` to the complex-valued form `v ↦ ⟪x, v₁ ∧ ⋯ ∧ vₖ⟫`. -/
private def ofRealAlternatingForm : ⋀[ℝ]^k V →ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℂ where
  toFun x := ofRealCLM.compContinuousAlternatingMap (alternatingFormEquiv V k x)
  map_add' x y := by
    ext v
    simp
  map_smul' c x := by
    ext v
    simp

private theorem ofRealAlternatingForm_apply (x : ⋀[ℝ]^k V) (v : Fin k → V) :
    ofRealAlternatingForm V k x v = (⟪x, ιMulti ℝ k v⟫ : ℂ) := by
  simp [ofRealAlternatingForm]

/-- The form of `1 ⊗ a + I ⊗ b` is `α` when `a` and `b` represent the real and imaginary parts of
`α`. -/
private theorem liftBaseChange_ofRealAlternatingForm_re_add_im (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (ofRealAlternatingForm V k).liftBaseChange ℂ
        (1 ⊗ₜ (alternatingFormEquiv V k).symm (reCLM.compContinuousAlternatingMap α) +
          I ⊗ₜ (alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap α)) = α := by
  ext v
  simp [ofRealAlternatingForm_apply, mul_comm I, Complex.re_add_im]

private theorem liftBaseChange_ofRealAlternatingForm_bijective :
    Function.Bijective ((ofRealAlternatingForm V k).liftBaseChange ℂ) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul u
    rw [LinearMap.mem_ker] at hu
    -- Evaluating at `v`, the real and imaginary parts are `⟪a, ∧v⟫` and `⟪b, ∧v⟫`.
    have hv (v : Fin k → V) : (⟪a, ιMulti ℝ k v⟫ : ℂ) + I * ⟪b, ιMulti ℝ k v⟫ = 0 := by
      have := congrArg (fun α : V [⋀^Fin k]→L[ℝ] ℂ ↦ α v) hu
      simpa [ofRealAlternatingForm_apply] using this
    have ha : a = 0 := ext_inner_ιMulti fun v ↦ by simpa using congrArg Complex.re (hv v)
    have hb : b = 0 := ext_inner_ιMulti fun v ↦ by simpa using congrArg Complex.im (hv v)
    simp [ha, hb]
  · exact fun α ↦ ⟨_, liftBaseChange_ofRealAlternatingForm_re_add_im α⟩

variable (V k) in
/-- **Complex-valued forms are complexified `k`-vectors.** The complex-linear equivalence
`ℂ ⊗[ℝ] ⋀ᵏ V ≃ₗ[ℂ] V [⋀^Fin k]→L[ℝ] ℂ` complexifying `TauCeti.alternatingFormEquiv`: it sends
`z ⊗ x` to the form `v ↦ z ⟪x, v₁ ∧ ⋯ ∧ vₖ⟫`. -/
def complexAlternatingFormEquiv : ℂ ⊗[ℝ] ⋀[ℝ]^k V ≃ₗ[ℂ] V [⋀^Fin k]→L[ℝ] ℂ :=
  LinearEquiv.ofBijective _ liftBaseChange_ofRealAlternatingForm_bijective

/-- The form of `z ⊗ x` evaluates on `(v₁, …, vₖ)` as `z ⟪x, v₁ ∧ ⋯ ∧ vₖ⟫`. -/
@[simp]
theorem complexAlternatingFormEquiv_tmul_apply (z : ℂ) (x : ⋀[ℝ]^k V) (v : Fin k → V) :
    complexAlternatingFormEquiv V k (z ⊗ₜ x) v = z * ⟪x, ιMulti ℝ k v⟫ := by
  simp [complexAlternatingFormEquiv, ofRealAlternatingForm_apply]

/-- On real `k`-vectors, the identification is the real one, `TauCeti.alternatingFormEquiv`,
followed by the inclusion of real-valued forms. -/
theorem complexAlternatingFormEquiv_one_tmul (x : ⋀[ℝ]^k V) :
    complexAlternatingFormEquiv V k (1 ⊗ₜ x) =
      ofRealCLM.compContinuousAlternatingMap (alternatingFormEquiv V k x) := by
  ext v
  simp

/-- The complexified `k`-vector representing a complex-valued form `α` is `a + i b`, where `a`
and `b` represent the real and imaginary parts of `α`. -/
theorem complexAlternatingFormEquiv_symm_apply (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormEquiv V k).symm α =
      1 ⊗ₜ (alternatingFormEquiv V k).symm (reCLM.compContinuousAlternatingMap α) +
        I ⊗ₜ (alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap α) := by
  rw [LinearEquiv.symm_apply_eq]
  exact (liftBaseChange_ofRealAlternatingForm_re_add_im α).symm

/-! ### Types under the identification -/

/-- **The derivation action under the identification.** For a skew-adjoint endomorphism `J` of
`V`, the derivation action of `J` on the form of a complexified `k`-vector `x` is the form of
`-J • x`, where `J` acts on `ℂ ⊗[ℝ] ⋀ᵏ V` by the complexified derivation `exteriorPower.lieMap`. -/
theorem alternatingDerivation_complexAlternatingFormEquiv {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    J.alternatingDerivation (complexAlternatingFormEquiv V k x) =
      -complexAlternatingFormEquiv V k ((lieMap k (J : V →ₗ[ℝ] V)).baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | tmul z y =>
    ext v
    -- `⟪y, J • (v₁ ∧ ⋯ ∧ vₖ)⟫ = -⟪J • y, v₁ ∧ ⋯ ∧ vₖ⟫` by skew-adjointness of `J` on `⋀ᵏ V`.
    have h := inner_lieMap_left (A := (J : V →ₗ[ℝ] V)) hJ y (ιMulti ℝ k v)
    rw [lieMap_apply_ιMulti, inner_sum] at h
    simp only [ContinuousLinearMap.alternatingDerivation_apply,
      complexAlternatingFormEquiv_tmul_apply, LinearMap.baseChange_tmul,
      FunLike.coe_neg, Pi.neg_apply, h, ContinuousLinearMap.coe_coe]
    push_cast
    rw [mul_neg, neg_neg, Finset.mul_sum]

/-- **The identification exchanges the types.** For a skew-adjoint endomorphism `J` of `V` and
`p + q = k`, the form of a complexified `k`-vector `x` has type `(p,q)` exactly when `x` has type
`(q,p)`. -/
theorem isOfType_complexAlternatingFormEquiv_iff {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q : ℕ} (hpq : p + q = k) {x : ℂ ⊗[ℝ] ⋀[ℝ]^k V} :
    (complexAlternatingFormEquiv V k x).IsOfType J p q ↔
      x ∈ typeSubmodule k (J : V →ₗ[ℝ] V) q p := by
  rw [ContinuousAlternatingMap.isOfType_iff, mem_typeSubmodule (by omega),
    alternatingDerivation_complexAlternatingFormEquiv hJ, and_iff_right hpq]
  -- The form of `-J • x` is `(p - q) i` times the form of `x` exactly when
  -- `J • x = (q - p) i • x`, by injectivity of the identification.
  rw [neg_eq_iff_eq_neg, ← map_smul, ← map_neg, (complexAlternatingFormEquiv V k).injective.eq_iff,
    ← neg_smul, ← neg_mul, neg_sub]

/-- **The identification exchanges the types**, read from the forms: for a skew-adjoint
endomorphism `J` of `V` and `p + q = k`, a complex-valued `k`-form has type `(p,q)` exactly when
the complexified `k`-vector representing it has type `(q,p)`. -/
theorem isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q : ℕ} (hpq : p + q = k) {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    α.IsOfType J p q ↔
      (complexAlternatingFormEquiv V k).symm α ∈ typeSubmodule k (J : V →ₗ[ℝ] V) q p := by
  rw [← isOfType_complexAlternatingFormEquiv_iff hJ hpq, LinearEquiv.apply_symm_apply]

/-! ### The Hermitian Gram product -/

variable (V k) in
/-- **The Hermitian Gram product of complex-valued `k`-forms**, conjugate-linear in the first
argument: the Hermitian Gram metric of `ℂ ⊗[ℝ] ⋀ᵏ V`, the sesquilinear complexification of the
inner product of `⋀ᵏ V`, transported along `TauCeti.complexAlternatingFormEquiv`. Through real
and imaginary parts it is `h(a + i b, c + i d) = ⟨a, c⟩ + ⟨b, d⟩ + i (⟨a, d⟩ - ⟨b, c⟩)`
(`TauCeti.complexAlternatingFormInner_eq`). -/
def complexAlternatingFormInner :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ⋆[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ℂ :=
  ((LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^k V))).comp
    (complexAlternatingFormEquiv V k).symm.toLinearMap).compl₂
      (complexAlternatingFormEquiv V k).symm.toLinearMap

theorem complexAlternatingFormInner_apply (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α β =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^k V))
        ((complexAlternatingFormEquiv V k).symm α) ((complexAlternatingFormEquiv V k).symm β) :=
  (rfl)

/-- The identification `ℂ ⊗[ℝ] ⋀ᵏ V ≃ₗ[ℂ] V [⋀^Fin k]→L[ℝ] ℂ` is an isometry for the Hermitian
Gram products. -/
@[simp]
theorem complexAlternatingFormInner_complexAlternatingFormEquiv (x y : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    complexAlternatingFormInner V k (complexAlternatingFormEquiv V k x)
        (complexAlternatingFormEquiv V k y) =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^k V)) x y := by
  simp [complexAlternatingFormInner_apply]

/-- **The Hermitian Gram product through real and imaginary parts**:
`h(α, β) = ⟨Re α, Re β⟩ + ⟨Im α, Im β⟩ + i (⟨Re α, Im β⟩ - ⟨Im α, Re β⟩)`. -/
theorem complexAlternatingFormInner_eq (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α β =
      ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap α)
            (reCLM.compContinuousAlternatingMap β) +
          alternatingFormInner V k (imCLM.compContinuousAlternatingMap α)
            (imCLM.compContinuousAlternatingMap β) : ℝ) : ℂ) +
        ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap α)
            (imCLM.compContinuousAlternatingMap β) -
          alternatingFormInner V k (imCLM.compContinuousAlternatingMap α)
            (reCLM.compContinuousAlternatingMap β) : ℝ) : ℂ) * I := by
  rw [complexAlternatingFormInner_apply, complexAlternatingFormEquiv_symm_apply,
    complexAlternatingFormEquiv_symm_apply]
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
    map_one, conj_I, innerₗ_apply_apply, alternatingFormInner_apply]
  push_cast
  linear_combination (-⟪(alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap α),
    (alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap β)⟫ : ℂ) * I_mul_I

/-- On real-valued forms, the Hermitian Gram product is the inner product of forms. -/
@[simp]
theorem complexAlternatingFormInner_ofRealCLM (a b : V [⋀^Fin k]→L[ℝ] ℝ) :
    complexAlternatingFormInner V k (ofRealCLM.compContinuousAlternatingMap a)
        (ofRealCLM.compContinuousAlternatingMap b) =
      alternatingFormInner V k a b := by
  simp [complexAlternatingFormInner_eq]

/-- **The Hermitian Gram product is Hermitian**: `conj h(α, β) = h(β, α)`. -/
theorem complexAlternatingFormInner_conj (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    conj (complexAlternatingFormInner V k α β) = complexAlternatingFormInner V k β α := by
  apply Complex.ext <;>
    simp [complexAlternatingFormInner_eq,
      alternatingFormInner_comm (imCLM.compContinuousAlternatingMap α),
      alternatingFormInner_comm (reCLM.compContinuousAlternatingMap α)]

/-- The Hermitian Gram square of a form is the real number `⟨Re α, Re α⟩ + ⟨Im α, Im α⟩`. -/
theorem complexAlternatingFormInner_self (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α α =
      ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap α)
          (reCLM.compContinuousAlternatingMap α) +
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap α)
          (imCLM.compContinuousAlternatingMap α) : ℝ) : ℂ) := by
  rw [complexAlternatingFormInner_eq,
    alternatingFormInner_comm (imCLM.compContinuousAlternatingMap α)
      (reCLM.compContinuousAlternatingMap α), sub_self, ofReal_zero,
    zero_mul, add_zero]

/-- The Hermitian Gram product is positive semidefinite. -/
theorem complexAlternatingFormInner_self_nonneg (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    0 ≤ complexAlternatingFormInner V k α α := by
  rw [complexAlternatingFormInner_self, zero_le_real]
  exact add_nonneg (alternatingFormInner_self_nonneg _) (alternatingFormInner_self_nonneg _)

/-- **The Hermitian Gram product is positive definite.** -/
@[simp]
theorem complexAlternatingFormInner_self_eq_zero {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    complexAlternatingFormInner V k α α = 0 ↔ α = 0 := by
  rw [complexAlternatingFormInner_self, ofReal_eq_zero,
    add_eq_zero_iff_of_nonneg (alternatingFormInner_self_nonneg _)
      (alternatingFormInner_self_nonneg _),
    alternatingFormInner_self_eq_zero, alternatingFormInner_self_eq_zero,
    reCLM_imCLM_compContinuousAlternatingMap_eq_zero_iff]

end TauCeti

/-! ### Orthogonality of the types -/

open TauCeti

/-- **Forms of distinct types are orthogonal.** For a skew-adjoint endomorphism `J` of `V`, such
as an orthogonal complex structure, complex-valued `k`-forms of distinct types `(p,q) ≠ (r,s)`
are orthogonal for the Hermitian Gram product. -/
theorem ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {α β : V [⋀^Fin k]→L[ℝ] ℂ} {p q r s : ℕ}
    (hα : α.IsOfType J p q) (hβ : β.IsOfType J r s) (hne : (p, q) ≠ (r, s)) :
    complexAlternatingFormInner V k α β = 0 := by
  rw [complexAlternatingFormInner_apply]
  refine sesqComplexification_eq_zero_of_mem_typeSubmodule (J := (J : V →ₗ[ℝ] V)) hJ
    (p := q) (q := p) (r := s) (s := r)
    (fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))) ?_ ?_
  · exact (isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule hJ hα.add_eq).1 hα
  · exact (isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule hJ hβ.add_eq).1 hβ

namespace TauCeti

variable {J : V →L[ℝ] V}

/-- The Hermitian Gram product of the type-`(p,q)` component of `α` with `β` only sees the
type-`(p,q)` component of `β`. -/
private theorem complexAlternatingFormInner_typeProjection_typeProjection
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJJ : ∀ v, J (J v) = -v) {p q : ℕ} (hpq : p + q = k)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k (J.typeProjection p q α) β =
      complexAlternatingFormInner V k (J.typeProjection p q α) (J.typeProjection p q β) := by
  conv_lhs => rw [← J.sum_typeProjection β]
  rw [map_sum]
  refine Finset.sum_eq_single (p, q) (fun rs _ hrs ↦ ?_) (fun h ↦ absurd
    (Finset.mem_antidiagonal.2 hpq) h)
  exact (J.isOfType_typeProjection hJJ hpq α).complexAlternatingFormInner_eq_zero hJ
    (J.isOfType_typeProjection hJJ (Finset.mem_antidiagonal.1 ‹_›) β) (Ne.symm hrs)

/-- **The type decomposition is an orthogonal splitting.** For an orthogonal complex structure
`J`, the Hermitian Gram product of two complex-valued `k`-forms is the sum of the products of their
components of each type. -/
theorem complexAlternatingFormInner_eq_sum_typeProjection (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJJ : ∀ v, J (J v) = -v) (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α β =
      ∑ pq ∈ Finset.antidiagonal k, complexAlternatingFormInner V k
        (J.typeProjection pq.1 pq.2 α) (J.typeProjection pq.1 pq.2 β) := by
  conv_lhs => rw [← J.sum_typeProjection α]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun pq hpq ↦ complexAlternatingFormInner_typeProjection_typeProjection
    hJ hJJ (Finset.mem_antidiagonal.1 hpq) α β

/-- **The type projections are orthogonal projections.** For an orthogonal complex structure `J`,
the projection onto the forms of type `(p,q)` is self-adjoint for the Hermitian Gram product. -/
theorem complexAlternatingFormInner_typeProjection_left_eq_right
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJJ : ∀ v, J (J v) = -v) (p q : ℕ)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k (J.typeProjection p q α) β =
      complexAlternatingFormInner V k α (J.typeProjection p q β) := by
  by_cases hpq : p + q = k
  · rw [complexAlternatingFormInner_typeProjection_typeProjection hJ hJJ hpq,
      ← complexAlternatingFormInner_conj,
      ← complexAlternatingFormInner_typeProjection_typeProjection hJ hJJ hpq β α,
      complexAlternatingFormInner_conj]
  · simp [ContinuousLinearMap.typeProjection_eq_zero hJJ hpq]

end TauCeti
