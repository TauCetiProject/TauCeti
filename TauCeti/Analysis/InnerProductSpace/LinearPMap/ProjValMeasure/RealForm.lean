/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification.Conj
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification.AdjointComp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Antiunitary
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Shift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral

/-!
# The Borel calculus of a self-adjoint operator on a real Hilbert space

Let `A` be a self-adjoint operator on a real Hilbert space `H`. Its complexification `A_ℂ` on the
Hilbert complexification of `H` is self-adjoint and commutes with complex conjugation. For a real
Borel function `f` the operator `f(A_ℂ)` then commutes with conjugation too, so it is the
complexification of a unique operator on `H`, the real spectral restriction `f(A)`. Its domain
consists of the real vectors in the domain of `f(A_ℂ)`, that is, of the `x` for which `f` is square
integrable for the scalar spectral measure of `A_ℂ` at `x`, and `f(A)` is self-adjoint.

For `f t = √(max t 0)` this gives the square root of a nonnegative self-adjoint operator on a real
Hilbert space.

## Main definitions

* `LinearPMap.realSpectralIntegral`: the real spectral restriction `f(A)`.
* `LinearPMap.realSqrtPosPart`: the square root of the positive part of `A`.

## Main results

* `IsSelfAdjoint.complexificationConj_mem_graph_spectralIntegral`: `f(A_ℂ)` commutes with
  conjugation.
* `IsSelfAdjoint.spectralPVM_complexifyL2_diag_complexificationConj`: the scalar spectral measures
  of `A_ℂ` at a vector and at its conjugate agree.
* `LinearPMap.complexifyL2_realSpectralIntegral` and `LinearPMap.eq_realSpectralIntegral_iff`:
  `f(A)` is the only operator on `H` whose complexification is `f(A_ℂ)`.
* `LinearPMap.mem_domain_realSpectralIntegral_iff`: the second-moment domain of `f(A)`.
* `IsSelfAdjoint.isSelfAdjoint_realSpectralIntegral`: `f(A)` is self-adjoint.
* `LinearPMap.realSpectralIntegral_eq_toPMap`: for bounded `f` this is the restriction of the
  bounded calculus of `A_ℂ`, in particular of its spectral projections.
* `IsSelfAdjoint.adjointComp_realSqrtPosPart` and
  `IsSelfAdjoint.realSqrtPosPart_eq_of_adjointComp_eq`: the real square root squares to `A` for
  nonnegative `A`, and is the only nonnegative self-adjoint operator that does.
-/

public section

noncomputable section

open Filter MeasureTheory TauCeti WithLp
open scoped ENNReal InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H →ₗ.[ℝ] H}

/-- The **real spectral restriction** `f(A)` of a self-adjoint operator `A` on a real Hilbert space
`H`, for a real Borel function `f`: the operator on `H` whose graph consists of the pairs `(x, y)`
of real vectors on the graph of the spectral integral `f(A_ℂ)` of the complexification of `A`. -/
def realSpectralIntegral (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : Measurable f) :
    H →ₗ.[ℝ] H :=
  (((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral (fun t ↦ (f t : ℂ))
    (Complex.measurable_ofReal.comp hf)).restrictScalars ℝ).comap
      (complexificationOfRealₗᵢ H).toLinearMap (complexificationOfRealₗᵢ H).toLinearMap

section

variable (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Measurable f)

/-- The graph of the real spectral restriction. -/
theorem mem_graph_realSpectralIntegral_iff {x y : H} :
    (x, y) ∈ (A.realSpectralIntegral hA f hf).graph ↔
      (complexificationOfRealₗᵢ H x, complexificationOfRealₗᵢ H y) ∈
        ((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
          (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf)).graph :=
  mem_graph_comap_restrictScalars_iff (LinearIsometry.injective _)

/-- Conjugation carries the graph of `f(A_ℂ)` to itself, for real `f`. In particular it preserves
the domain of `f(A_ℂ)` and commutes with `f(A_ℂ)` there. -/
theorem _root_.IsSelfAdjoint.complexificationConj_mem_graph_spectralIntegral
    {p : WithLp 2 (Complexification H) × WithLp 2 (Complexification H)}
    (hp : p ∈ ((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
      (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf)).graph) :
    (complexificationConj H p.1, complexificationConj H p.2) ∈
      ((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
        (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf)).graph := by
  have hstar : star (fun t ↦ (f t : ℂ)) = fun t ↦ (f t : ℂ) :=
    funext fun t ↦ Complex.conj_ofReal (f t)
  have h := (hA.complexifyL2_linearPMap.mem_graph_spectralIntegral_iff_of_antiunitary
    (J := complexificationConjₗᵢ H) hA.complexifyL2_linearPMap (fun _ h ↦ by
      simpa only [complexificationConjₗᵢ_apply] using
        A.complexificationConj_mem_graph_complexifyL2 h) (f := fun t ↦ (f t : ℂ))
    (Complex.measurable_ofReal.comp hf)).2 (by simpa only [hstar] using hp)
  simpa only [complexificationConjₗᵢ_apply] using h

/-- The scalar spectral measures of `A_ℂ` at `z` and at its conjugate agree. -/
theorem _root_.IsSelfAdjoint.spectralPVM_complexifyL2_diag_complexificationConj
    (z : WithLp 2 (Complexification H)) :
    (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).diag (complexificationConj H z) =
      (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).diag z := by
  have h := hA.complexifyL2_linearPMap.spectralPVM_eq_antiunitaryConj
    (J := complexificationConjₗᵢ H) hA.complexifyL2_linearPMap (fun _ h ↦ by
      simpa only [complexificationConjₗᵢ_apply] using
        A.complexificationConj_mem_graph_complexifyL2 h)
  simpa using congrArg (fun P ↦ P.diag (complexificationConj H z)) h

/-- **The complexification of `f(A)` is `f(A_ℂ)`**, with equal domains. -/
@[simp]
theorem complexifyL2_realSpectralIntegral :
    (A.realSpectralIntegral hA f hf).complexifyL2 =
      (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
        (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf) :=
  complexifyL2_comap_restrictScalars fun _ ↦
    hA.complexificationConj_mem_graph_spectralIntegral hf

/-- **The real spectral restriction is determined by its complexification**: `f(A)` is the only
operator on `H` whose complexification is `f(A_ℂ)`. -/
theorem eq_realSpectralIntegral_iff {T : H →ₗ.[ℝ] H} :
    T = A.realSpectralIntegral hA f hf ↔
      T.complexifyL2 = (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
        (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf) := by
  rw [← complexifyL2_realSpectralIntegral hA hf, complexifyL2_injective.eq_iff]

/-- `x` lies in the domain of `f(A)` exactly when it lies in that of `f(A_ℂ)`. -/
theorem mem_domain_realSpectralIntegral_iff_mem_domain_spectralIntegral {x : H} :
    x ∈ (A.realSpectralIntegral hA f hf).domain ↔
      complexificationOfRealₗᵢ H x ∈
        ((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
          (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf)).domain := by
  rw [← complexifyL2_realSpectralIntegral hA hf, mem_complexifyL2_domain]
  simp

/-- **The second-moment domain**: `x` lies in the domain of `f(A)` exactly when `f` is square
integrable for the scalar spectral measure of `A_ℂ` at `x`. -/
theorem mem_domain_realSpectralIntegral_iff {x : H} :
    x ∈ (A.realSpectralIntegral hA f hf).domain ↔
      ∫⁻ t, ‖f t‖ₑ ^ 2 ∂(A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).diag
        (complexificationOfRealₗᵢ H x) < ∞ := by
  rw [mem_domain_realSpectralIntegral_iff_mem_domain_spectralIntegral,
    ProjValMeasure.mem_spectralIntegral_domain_iff]
  simp only [← ofReal_norm, Complex.norm_real]

/-- On real vectors `f(A_ℂ)` acts as `f(A)`. -/
theorem complexificationOfRealₗᵢ_realSpectralIntegral_apply
    (x : (A.realSpectralIntegral hA f hf).domain) :
    complexificationOfRealₗᵢ H (A.realSpectralIntegral hA f hf x) =
      (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral (fun t ↦ (f t : ℂ))
        (Complex.measurable_ofReal.comp hf) ⟨complexificationOfRealₗᵢ H x,
          (mem_domain_realSpectralIntegral_iff_mem_domain_spectralIntegral hA hf).1 x.property⟩ :=
  (image_iff _).2 ((mem_graph_realSpectralIntegral_iff hA hf).1 (mem_graph _ x))

/-- **Real spectral restrictions are self-adjoint.** -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_realSpectralIntegral :
    IsSelfAdjoint (A.realSpectralIntegral hA f hf) := by
  rw [← isSelfAdjoint_complexifyL2_iff, complexifyL2_realSpectralIntegral]
  exact ProjValMeasure.isSelfAdjoint_spectralIntegral_ofReal _ hf

/-- The squared norm of `f(A) x` is the second moment of `f` for the scalar spectral measure. -/
theorem norm_sq_realSpectralIntegral_apply (x : (A.realSpectralIntegral hA f hf).domain) :
    ‖A.realSpectralIntegral hA f hf x‖ ^ 2 =
      ∫ t, f t ^ 2 ∂(A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).diag
        (complexificationOfRealₗᵢ H x) := by
  rw [← (complexificationOfRealₗᵢ H).norm_map,
    complexificationOfRealₗᵢ_realSpectralIntegral_apply,
    ProjValMeasure.norm_sq_spectralIntegral_apply]
  simp

/-- `f(A)` is nonnegative when `f` is. -/
theorem inner_realSpectralIntegral_apply_self_nonneg (h0 : ∀ t, 0 ≤ f t)
    (x : (A.realSpectralIntegral hA f hf).domain) :
    0 ≤ ⟪A.realSpectralIntegral hA f hf x, (x : H)⟫_ℝ := by
  have h := ProjValMeasure.re_inner_spectralIntegral_ofReal_nonneg
    (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap) hf ⟨complexificationOfRealₗᵢ H x,
      (mem_domain_realSpectralIntegral_iff_mem_domain_spectralIntegral hA hf).1 x.property⟩
    (.of_forall h0)
  rw [← complexificationOfRealₗᵢ_realSpectralIntegral_apply hA hf x,
    inner_complexificationOfRealₗᵢ, Complex.ofReal_re, real_inner_comm] at h
  exact h

/-- **Compatibility with the bounded calculus.** For a bounded Borel function `g` that agrees with
`f`, the operator `f(A)` is defined everywhere and is the restriction of `g(A_ℂ)` to the real
vectors. For the indicator of a Borel set this is the restriction of a spectral projection. -/
theorem realSpectralIntegral_eq_toPMap (g : BoundedBorelFunction ℝ) (hg : ∀ t, g t = f t) :
    A.realSpectralIntegral hA f hf =
      ((complexificationReCLM H ∘L
        ((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).integral g).restrictScalars ℝ ∘L
          (complexificationOfRealₗᵢ H).toContinuousLinearMap : H →L[ℝ] H) :
            H →ₗ[ℝ] H).toPMap ⊤ := by
  have hfg : (fun t ↦ (f t : ℂ)) = g := funext fun t ↦ (hg t).symm
  have hint : (A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).spectralIntegral
      (fun t ↦ (f t : ℂ)) (Complex.measurable_ofReal.comp hf) =
      (((A.complexifyL2.spectralPVM hA.complexifyL2_linearPMap).integral g :
        WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) :
        WithLp 2 (Complexification H) →ₗ[ℂ] WithLp 2 (Complexification H)).toPMap ⊤ := by
    simp only [hfg]
    exact ProjValMeasure.spectralIntegral_coe_boundedBorelFunction _ g
  refine LinearPMap.ext ?_ fun x hx _ ↦ ?_
  · ext x
    rw [mem_domain_realSpectralIntegral_iff_mem_domain_spectralIntegral, hint]
    simp
  · have h := complexificationOfRealₗᵢ_realSpectralIntegral_apply hA hf ⟨x, hx⟩
    rw [LinearPMap.congr_fun hint _ (by simp)] at h
    rw [← complexificationReCLM_complexificationOfRealₗᵢ
      (A.realSpectralIntegral hA f hf ⟨x, hx⟩), h]
    simp [LinearMap.toPMap_apply]

end

/-- **Recovery**: the real spectral restriction of `A` by the identity is `A`. -/
@[simp]
theorem realSpectralIntegral_id (hA : IsSelfAdjoint A) :
    A.realSpectralIntegral hA (fun t ↦ t) measurable_id = A :=
  ((eq_realSpectralIntegral_iff hA measurable_id).2
    hA.complexifyL2_linearPMap.spectralIntegral_ofReal_spectralPVM.symm).symm

/-! ### The square root of the positive part -/

/-- The square root `√(max t 0)(A)` of the positive part of a self-adjoint operator `A` on a real
Hilbert space, as a real spectral restriction. It is the real counterpart of
`LinearPMap.sqrtPosPart`. -/
def realSqrtPosPart (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℝ] H :=
  A.realSpectralIntegral hA (fun t ↦ √(max t 0)) (by fun_prop)

/-- Unfolding `LinearPMap.realSqrtPosPart`. -/
theorem realSqrtPosPart_def (hA : IsSelfAdjoint A) :
    A.realSqrtPosPart hA = A.realSpectralIntegral hA (fun t ↦ √(max t 0)) (by fun_prop) :=
  (rfl)

/-- **The complexification of the real square root** is the square root of the complexification. -/
@[simp]
theorem complexifyL2_realSqrtPosPart (hA : IsSelfAdjoint A) :
    (A.realSqrtPosPart hA).complexifyL2 =
      A.complexifyL2.sqrtPosPart hA.complexifyL2_linearPMap := by
  rw [realSqrtPosPart_def, complexifyL2_realSpectralIntegral,
    IsSelfAdjoint.sqrtPosPart_eq_spectralIntegral_ofReal]

/-- The real square root of the positive part is self-adjoint. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_realSqrtPosPart (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.realSqrtPosPart hA) :=
  hA.isSelfAdjoint_realSpectralIntegral _

/-- The real square root of the positive part is nonnegative. -/
theorem _root_.IsSelfAdjoint.inner_realSqrtPosPart_apply_self_nonneg (hA : IsSelfAdjoint A)
    (x : (A.realSqrtPosPart hA).domain) : 0 ≤ ⟪A.realSqrtPosPart hA x, (x : H)⟫_ℝ :=
  inner_realSpectralIntegral_apply_self_nonneg hA _ (fun _ ↦ Real.sqrt_nonneg _) x

/-- **The real square root squares to `A`** when `A` is nonnegative, with equal domains. -/
@[simp]
theorem _root_.IsSelfAdjoint.adjointComp_realSqrtPosPart (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ ⟪A x, (x : H)⟫_ℝ) : (A.realSqrtPosPart hA).adjointComp = A := by
  apply complexifyL2_injective
  rw [complexifyL2_adjointComp, complexifyL2_realSqrtPosPart]
  refine hA.complexifyL2_linearPMap.adjointComp_sqrtPosPart fun z ↦ ?_
  rw [re_inner_complexifyL2_self]
  exact add_nonneg (hpos _) (hpos _)

/-- **Uniqueness of the real square root**: a nonnegative self-adjoint operator `B` with `B†B = A`
is the real square root of `A`. -/
theorem _root_.IsSelfAdjoint.realSqrtPosPart_eq_of_adjointComp_eq {B : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hpos : ∀ x : B.domain, 0 ≤ ⟪B x, (x : H)⟫_ℝ)
    (h : B.adjointComp = A) : A.realSqrtPosPart hA = B := by
  apply complexifyL2_injective
  rw [complexifyL2_realSqrtPosPart]
  refine hA.complexifyL2_linearPMap.sqrtPosPart_eq_of_adjointComp_eq hB.complexifyL2_linearPMap
    (fun z ↦ ?_) (by rw [← complexifyL2_adjointComp, h])
  rw [re_inner_complexifyL2_self]
  exact add_nonneg (hpos _) (hpos _)

/-- The square root of the positive part of `A - γ` is the real spectral restriction of `A` by
`t ↦ √(max (t - γ) 0)`. -/
theorem _root_.IsSelfAdjoint.realSqrtPosPart_subScalar (hA : IsSelfAdjoint A) (γ : ℝ) :
    (A.subScalar γ).realSqrtPosPart (hA.subScalar_ofReal γ) =
      A.realSpectralIntegral hA (fun t ↦ √(max (t - γ) 0)) (by fun_prop) := by
  rw [eq_realSpectralIntegral_iff, complexifyL2_realSqrtPosPart,
    IsSelfAdjoint.sqrtPosPart_eq_spectralIntegral_ofReal]
  have h := hA.complexifyL2_linearPMap.spectralIntegral_spectralPVM_subScalar γ
    (f := fun t ↦ (√(max t 0) : ℂ)) (by fun_prop)
  rw [← h, spectralPVM_congr _ (hA.complexifyL2_linearPMap.subScalar_ofReal γ)
    (A.complexifyL2_subScalar γ)]
  rfl

end LinearPMap
