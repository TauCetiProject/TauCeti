/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Fourier.Pairing.SelfDual
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Partial Fourier transforms for a nondegenerate pairing

Let `V₁` and `V₂` be finite-dimensional real vector spaces with bilinear forms `B₁` and `B₂`, and
let `B₁.prod B₂` be the form `((x₁, x₂), (y₁, y₂)) ↦ B₁ x₁ y₁ + B₂ x₂ y₂` on `V₁ × V₂`, for which
the two factors are orthogonal in both orders. Every pairing on a space split as `V₁ ⊕ V₂` with
`B (V₁, V₂) = B (V₂, V₁) = 0` is of this form. With the character `𝐞 = exp (2πi ·)` and the
self-dual measures `B₁.selfDualMeasure`, `B₂.selfDualMeasure`, the partial Fourier transforms are

`B₂.partialFourierSnd f (x, η) = ∫ 𝐞 (-B₂ y η) f (x, y) dy`,
`B₁.partialFourierFst f (ξ, y) = ∫ 𝐞 (-B₁ x ξ) f (x, y) dx`.

The self-dual measure of `B₁.prod B₂` is the product of the self-dual measures
(`LinearMap.BilinForm.selfDualMeasure_prod`), so by Fubini's theorem the Fourier transform for
`B₁.prod B₂` of an integrable `f` is either composite of the two partial transforms, and these
commute. If `B₂` is nondegenerate and `B₂ (τ x) y = B₂ y x`, applying the partial transform in the
second variable twice is `f ↦ f ∘ (1 × (-τ))` by Fourier inversion on the fibres, which is the
identity when `B₂` is alternating. On Schwartz space the partial transforms are continuous linear
maps, and continuous linear automorphisms for nondegenerate forms and complete `F`; preservation
of `𝓢(V₁ × V₂, F)` and continuity are transported from the Euclidean case
`SchwartzMap.partialFourierSnd` along the coordinates of
`LinearMap.BilinForm.exists_fourierIntegral_selfDualMeasure_eq`.

## Main definitions

* `LinearMap.BilinForm.partialFourierSnd`, `LinearMap.BilinForm.partialFourierFst`: the partial
  Fourier transforms of functions on `V₁ × V₂`.
* `LinearMap.BilinForm.schwartzPartialFourierSnd`, `LinearMap.BilinForm.schwartzPartialFourierFst`:
  the partial transforms as continuous linear maps of `𝓢(V₁ × V₂, F)`, and
  `schwartzPartialFourierSndCLE`, `schwartzPartialFourierFstCLE`: the continuous linear
  equivalences for nondegenerate forms and complete `F`, with inverses
  `schwartzPartialFourierSndCLE_symm_apply`, `schwartzPartialFourierFstCLE_symm_apply`.

## Main results

* `LinearMap.BilinForm.fourierIntegral_prod_smul`: the transform for `B₁.prod B₂` and a product
  measure of `(x, y) ↦ f₁ x • f₂ y` is `(ξ, η) ↦ f̂₁ ξ • f̂₂ η`.
* `LinearMap.BilinForm.selfDualMeasure_prod`: the self-dual measure of `B₁.prod B₂` is the product
  of the self-dual measures.
* `LinearMap.BilinForm.partialFourierSnd_prod_smul`, `partialFourierFst_prod_smul`: a partial
  transform sends `f₁ ⊗ f₂` to the tensor product with the transformed factor.
* `LinearMap.BilinForm.fourierIntegral_eq_partialFourierFst_partialFourierSnd`,
  `fourierIntegral_eq_partialFourierSnd_partialFourierFst`,
  `partialFourierFst_partialFourierSnd_comm`: Fubini for integrable functions.
* `LinearMap.BilinForm.partialFourierSnd_partialFourierSnd`: `f ↦ f (x, -τ y)` for the square, for
  nondegenerate `B₂`, with the alternating case `partialFourierSnd_partialFourierSnd_of_isAlt`,
  and the same in the first variable.
* `LinearMap.BilinForm.schwartzPartialFourierSnd_schwartzPartialFourierSnd`,
  `schwartzPartialFourierSnd_bijective`,
  `fourierTransformCLM_prod_eq_schwartzPartialFourierFst_schwartzPartialFourierSnd`,
  `schwartzPartialFourierFst_schwartzPartialFourierSnd_comm` and their analogues in the first
  variable: the Schwartz-space statements.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ENNReal NNReal SchwartzMap
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### The partial transform in the second variable -/

section Snd

variable {X V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The partial Fourier transform in the second variable** for the pairing `B` and its
self-dual measure: `(x, η) ↦ ∫ 𝐞 (-B y η) f (x, y) dy`. -/
def partialFourierSnd (B : BilinForm ℝ V) (f : X × V → F) (p : X × V) : F :=
  VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun y ↦ f (p.1, y)) p.2

/-- The partial transform in the second variable at `(x, η)` is the transform of the fibre
`f (x, ·)` at `η`. -/
theorem partialFourierSnd_apply (B : BilinForm ℝ V) (f : X × V → F) (p : X × V) :
    B.partialFourierSnd f p =
      VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun y ↦ f (p.1, y)) p.2 :=
  (rfl)

/-- The partial transform in the second variable commutes with complex scalars. -/
theorem partialFourierSnd_const_smul (B : BilinForm ℝ V) (c : ℂ) (f : X × V → F) :
    B.partialFourierSnd (c • f) = c • B.partialFourierSnd f := by
  ext p
  simp only [partialFourierSnd_apply, Pi.smul_apply]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ (fun y ↦ f (p.1, y)) c) p.2

/-- The partial transform in the second variable of `(x, y) ↦ f₁ x • f₂ y` is
`(x, η) ↦ f₁ x • f̂₂ η`. -/
theorem partialFourierSnd_prod_smul (B : BilinForm ℝ V) (f₁ : X → ℂ) (f₂ : V → F) (p : X × V) :
    B.partialFourierSnd (fun q ↦ f₁ q.1 • f₂ q.2) p =
      f₁ p.1 • VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f₂ p.2 := by
  rw [partialFourierSnd_apply]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ f₂ (f₁ p.1)) p.2

variable [BorelSpace V]

/-- The partial transform in the second variable is additive at `p = (x, η)` on functions whose
fibres through `x` are integrable. -/
theorem partialFourierSnd_add (B : BilinForm ℝ V) {f g : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.selfDualMeasure)
    (hg : Integrable (fun y ↦ g (p.1, y)) B.selfDualMeasure) :
    B.partialFourierSnd (f + g) p = B.partialFourierSnd f p + B.partialFourierSnd g p := by
  simp only [partialFourierSnd_apply, Pi.add_apply]
  exact congrFun (VectorFourier.fourierIntegral_add (f := fun y ↦ f (p.1, y))
    (g := fun y ↦ g (p.1, y)) continuous_fourierChar B.toContinuousBilinearMap.continuous₂ hf hg)
    p.2

variable [CompleteSpace F]

/-- **Inversion for the partial transform in the second variable**: if `B` is nondegenerate,
`B (τ x) y = B y x`, the fibre `f (x, ·)` through `p = (x, η)` and its transform are integrable
and the fibre is continuous at `-τ η`, then applying the partial transform twice gives
`f (x, -τ η)`. -/
theorem partialFourierSnd_partialFourierSnd {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) {f : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun y ↦ f (p.1, y))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun y ↦ f (p.1, y)) (-τ p.2)) :
    B.partialFourierSnd (B.partialFourierSnd f) p = f (p.1, -τ p.2) := by
  simp only [partialFourierSnd_apply]
  exact fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB hτ hf hf' hc

/-- For a nondegenerate alternating `B`, applying the partial transform in the second variable
twice is the identity at points where the fibre and its transform are integrable and the fibre is
continuous. -/
theorem partialFourierSnd_partialFourierSnd_of_isAlt {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (halt : B.IsAlt) {f : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun y ↦ f (p.1, y))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun y ↦ f (p.1, y)) p.2) :
    B.partialFourierSnd (B.partialFourierSnd f) p = f p := by
  simp only [partialFourierSnd_apply]
  exact fourierIntegral_fourierIntegral_selfDualMeasure_of_isAlt hB halt hf hf' hc

end Snd

/-! ### The partial transform in the first variable -/

section Fst

variable {V Y F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The partial Fourier transform in the first variable** for the pairing `B` and its
self-dual measure: `(ξ, y) ↦ ∫ 𝐞 (-B x ξ) f (x, y) dx`. -/
def partialFourierFst (B : BilinForm ℝ V) (f : V × Y → F) (p : V × Y) : F :=
  VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun x ↦ f (x, p.2)) p.1

/-- The partial transform in the first variable at `(ξ, y)` is the transform of the fibre
`f (·, y)` at `ξ`. -/
theorem partialFourierFst_apply (B : BilinForm ℝ V) (f : V × Y → F) (p : V × Y) :
    B.partialFourierFst f p =
      VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun x ↦ f (x, p.2)) p.1 :=
  (rfl)

/-- The partial transform in the first variable is the partial transform in the second variable
conjugated by `Prod.swap`. -/
theorem partialFourierFst_eq_partialFourierSnd_comp_swap (B : BilinForm ℝ V) (f : V × Y → F) :
    B.partialFourierFst f = B.partialFourierSnd (f ∘ Prod.swap) ∘ Prod.swap :=
  (rfl)

/-- The partial transform in the first variable commutes with complex scalars. -/
theorem partialFourierFst_const_smul (B : BilinForm ℝ V) (c : ℂ) (f : V × Y → F) :
    B.partialFourierFst (c • f) = c • B.partialFourierFst f := by
  ext p
  simp only [partialFourierFst_apply, Pi.smul_apply]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ (fun x ↦ f (x, p.2)) c) p.1

/-- The partial transform in the first variable of `(x, y) ↦ f₁ x • f₂ y` is
`(ξ, y) ↦ f̂₁ ξ • f₂ y`. -/
theorem partialFourierFst_prod_smul [CompleteSpace F] (B : BilinForm ℝ V) (f₁ : V → ℂ)
    (f₂ : Y → F) (p : V × Y) :
    B.partialFourierFst (fun q ↦ f₁ q.1 • f₂ q.2) p =
      VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f₁ p.1 • f₂ p.2 := by
  simp only [partialFourierFst_apply, VectorFourier.fourierIntegral, Circle.smul_def,
    ← smul_assoc, integral_smul_const]

variable [BorelSpace V]

/-- The partial transform in the first variable is additive at `p = (ξ, y)` on functions whose
fibres through `y` are integrable. -/
theorem partialFourierFst_add (B : BilinForm ℝ V) {f g : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.selfDualMeasure)
    (hg : Integrable (fun x ↦ g (x, p.2)) B.selfDualMeasure) :
    B.partialFourierFst (f + g) p = B.partialFourierFst f p + B.partialFourierFst g p := by
  simp only [partialFourierFst_eq_partialFourierSnd_comp_swap, Function.comp_apply, Pi.add_comp]
  exact partialFourierSnd_add B (p := p.swap) (by simpa using hf) (by simpa using hg)

variable [CompleteSpace F]

/-- **Inversion for the partial transform in the first variable**: if `B` is nondegenerate,
`B (τ x) y = B y x`, the fibre `f (·, y)` through `p = (ξ, y)` and its transform are integrable
and the fibre is continuous at `-τ ξ`, then applying the partial transform twice gives
`f (-τ ξ, y)`. -/
theorem partialFourierFst_partialFourierFst {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) {f : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun x ↦ f (x, p.2))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun x ↦ f (x, p.2)) (-τ p.1)) :
    B.partialFourierFst (B.partialFourierFst f) p = f (-τ p.1, p.2) := by
  simp only [partialFourierFst_apply]
  exact fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB hτ hf hf' hc

/-- For a nondegenerate alternating `B`, applying the partial transform in the first variable
twice is the identity at points where the fibre and its transform are integrable and the fibre is
continuous. -/
theorem partialFourierFst_partialFourierFst_of_isAlt {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (halt : B.IsAlt) {f : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun x ↦ f (x, p.2))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun x ↦ f (x, p.2)) p.1) :
    B.partialFourierFst (B.partialFourierFst f) p = f p := by
  simp only [partialFourierFst_apply]
  exact fourierIntegral_fourierIntegral_selfDualMeasure_of_isAlt hB halt hf hf' hc

end Fst

/-! ### The orthogonal sum -/

section Prod

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [MeasurableSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [MeasurableSpace V₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ V₁] [MeasurableSpace V₁] [FiniteDimensional ℝ V₂]
  [MeasurableSpace V₂] in
/-- The integrand of the transform for `B₁.prod B₂` splits as a product of characters. -/
private theorem fourierIntegrand_prod (B₁ : BilinForm ℝ V₁) (B₂ : BilinForm ℝ V₂)
    (f : V₁ × V₂ → F) (ξ : V₁ × V₂) (x : V₁) (y : V₂) :
    (𝐞 (-B₁.prod B₂ (x, y) ξ) : ℂ) • f (x, y) =
      (𝐞 (-B₁ x ξ.1) : ℂ) • (𝐞 (-B₂ y ξ.2) : ℂ) • f (x, y) := by
  rw [prod_apply, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]

omit [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] in
/-- The transform for `B₁.prod B₂` and a product measure of `(x, y) ↦ f₁ x • f₂ y` is
`(ξ, η) ↦ f̂₁ ξ • f̂₂ η`. -/
theorem fourierIntegral_prod_smul (μ₁ : Measure V₁) (μ₂ : Measure V₂) [SFinite μ₁] [SFinite μ₂]
    (B₁ : BilinForm ℝ V₁) (B₂ : BilinForm ℝ V₂) (f₁ : V₁ → ℂ) (f₂ : V₂ → F) (ξ : V₁ × V₂) :
    VectorFourier.fourierIntegral 𝐞 (μ₁.prod μ₂) (B₁.prod B₂) (fun q ↦ f₁ q.1 • f₂ q.2) ξ =
      VectorFourier.fourierIntegral 𝐞 μ₁ B₁ f₁ ξ.1 •
        VectorFourier.fourierIntegral 𝐞 μ₂ B₂ f₂ ξ.2 := by
  simp only [VectorFourier.fourierIntegral, Circle.smul_def]
  rw [← integral_prod_smul]
  congr 1
  ext q
  rw [fourierIntegrand_prod B₁ B₂ (fun q ↦ f₁ q.1 • f₂ q.2) ξ q.1 q.2]
  simp only [smul_eq_mul]
  module

variable [BorelSpace V₁] [BorelSpace V₂]

/-- The self-dual measure of `B₁.prod B₂` is the product of the self-dual measures, for
nondegenerate forms. -/
private theorem selfDualMeasure_prod_of_nondegenerate {B₁ : BilinForm ℝ V₁}
    {B₂ : BilinForm ℝ V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) :
    (B₁.prod B₂).selfDualMeasure = B₁.selfDualMeasure.prod B₂.selfDualMeasure := by
  have := isAddHaarMeasure_selfDualMeasure hB₁
  have := isAddHaarMeasure_selfDualMeasure hB₂
  obtain ⟨g₁, hg₁⟩ := SchwartzMap.exists_apply_zero_ne_zero V₁
  obtain ⟨g₂, hg₂⟩ := SchwartzMap.exists_apply_zero_ne_zero V₂
  have hF : VectorFourier.fourierIntegral 𝐞 (B₁.selfDualMeasure.prod B₂.selfDualMeasure)
      (B₁.prod B₂) (fun q ↦ g₁ q.1 • g₂ q.2) =
      fun q ↦ fourierTransformCLM hB₁ g₁ q.1 • fourierTransformCLM hB₂ g₂ q.2 := by
    ext ξ
    rw [fourierIntegral_prod_smul, coe_fourierTransformCLM, coe_fourierTransformCLM]
  have hflip : (B₁.prod B₂).flip = B₁.flip.prod B₂.flip := by
    simp only [flip_eq_linearMap_flip, flip_prod]
  refine (eq_selfDualMeasure (nondegenerate_prod_iff.2 ⟨hB₁, hB₂⟩) _
    (g₁.integrable.smul_prod g₂.integrable) ?_ (x := 0) (by fun_prop) ?_ ?_).symm
  · rw [hF]
    exact (SchwartzMap.integrable _).smul_prod (SchwartzMap.integrable _)
  · simpa using mul_ne_zero hg₁ hg₂
  · rw [hF, hflip, fourierIntegral_prod_smul, coe_fourierTransformCLM, coe_fourierTransformCLM,
      fourierIntegral_fourierIntegral_selfDualMeasure hB₁ g₁.integrable
        (by rw [← coe_fourierTransformCLM hB₁]; exact SchwartzMap.integrable _)
        g₁.continuous.continuousAt,
      fourierIntegral_fourierIntegral_selfDualMeasure hB₂ g₂.integrable
        (by rw [← coe_fourierTransformCLM hB₂]; exact SchwartzMap.integrable _)
        g₂.continuous.continuousAt]
    simp

/-- **The self-dual measure of an orthogonal sum is the product of the self-dual measures.** -/
theorem selfDualMeasure_prod (B₁ : BilinForm ℝ V₁) (B₂ : BilinForm ℝ V₂) :
    (B₁.prod B₂).selfDualMeasure = B₁.selfDualMeasure.prod B₂.selfDualMeasure := by
  by_cases hB₁ : B₁.Nondegenerate
  · by_cases hB₂ : B₂.Nondegenerate
    · exact selfDualMeasure_prod_of_nondegenerate hB₁ hB₂
    rw [selfDualMeasure_eq_zero_iff.2 hB₂, Measure.prod_zero,
      selfDualMeasure_eq_zero_iff.2 (by simp [hB₂])]
  rw [selfDualMeasure_eq_zero_iff.2 hB₁, Measure.zero_prod,
    selfDualMeasure_eq_zero_iff.2 (by simp [hB₁])]

/-- **Fubini for partial Fourier transforms**: the transform for `B₁.prod B₂` and its self-dual
measure of an integrable function is its partial transform in the second variable followed by
the partial transform in the first. -/
theorem fourierIntegral_eq_partialFourierFst_partialFourierSnd {B₁ : BilinForm ℝ V₁}
    {B₂ : BilinForm ℝ V₂} {f : V₁ × V₂ → F} (hf : Integrable f (B₁.prod B₂).selfDualMeasure) :
    VectorFourier.fourierIntegral 𝐞 (B₁.prod B₂).selfDualMeasure (B₁.prod B₂) f =
      B₁.partialFourierFst (B₂.partialFourierSnd f) := by
  ext ξ
  have hi := (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar
    (B₁.prod B₂).toContinuousBilinearMap.continuous₂ ξ).2 hf
  rw [selfDualMeasure_prod] at hi ⊢
  rw [VectorFourier.fourierIntegral, integral_prod _ hi]
  simp only [Circle.smul_def, fourierIntegrand_prod, partialFourierFst_apply,
    partialFourierSnd_apply, VectorFourier.fourierIntegral, integral_smul]

/-- **Fubini for partial Fourier transforms**: the transform for `B₁.prod B₂` and its self-dual
measure of an integrable function is its partial transform in the first variable followed by the
partial transform in the second. -/
theorem fourierIntegral_eq_partialFourierSnd_partialFourierFst {B₁ : BilinForm ℝ V₁}
    {B₂ : BilinForm ℝ V₂} {f : V₁ × V₂ → F} (hf : Integrable f (B₁.prod B₂).selfDualMeasure) :
    VectorFourier.fourierIntegral 𝐞 (B₁.prod B₂).selfDualMeasure (B₁.prod B₂) f =
      B₂.partialFourierSnd (B₁.partialFourierFst f) := by
  ext ξ
  have hi := (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar
    (B₁.prod B₂).toContinuousBilinearMap.continuous₂ ξ).2 hf
  rw [selfDualMeasure_prod] at hi ⊢
  rw [VectorFourier.fourierIntegral, integral_prod_symm _ hi]
  simp only [Circle.smul_def, fourierIntegrand_prod, smul_comm (𝐞 (-B₁ _ ξ.1) : ℂ),
    partialFourierFst_apply, partialFourierSnd_apply, VectorFourier.fourierIntegral,
    integral_smul]

/-- The partial Fourier transforms in the two variables commute on integrable functions. -/
theorem partialFourierFst_partialFourierSnd_comm {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂}
    {f : V₁ × V₂ → F} (hf : Integrable f (B₁.prod B₂).selfDualMeasure) :
    B₁.partialFourierFst (B₂.partialFourierSnd f) =
      B₂.partialFourierSnd (B₁.partialFourierFst f) := by
  rw [← fourierIntegral_eq_partialFourierFst_partialFourierSnd hf,
    fourierIntegral_eq_partialFourierSnd_partialFourierFst hf]

end Prod

/-! ### Schwartz functions -/

section Schwartz

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [MeasurableSpace V₁]
  [BorelSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ V₁] [MeasurableSpace V₁] [BorelSpace V₁] in
/-- The fibres `y ↦ f (x, y)` of a Schwartz function are integrable for the self-dual measure. -/
private theorem integrable_fibre (B₂ : BilinForm ℝ V₂) (f : 𝓢(V₁ × V₂, F)) (x : V₁) :
    Integrable (fun y ↦ f (x, y)) B₂.selfDualMeasure := by
  simpa only [SchwartzMap.coe_sliceRightCLM] using
    integrable_selfDualMeasure B₂ (SchwartzMap.sliceRightCLM ℂ x f)

omit [FiniteDimensional ℝ V₁] [MeasurableSpace V₁] [BorelSpace V₁] in
/-- The transforms of the fibres of a Schwartz function are integrable for the self-dual
measure. -/
private theorem integrable_fourierIntegral_fibre (B₂ : BilinForm ℝ V₂) (f : 𝓢(V₁ × V₂, F))
    (x : V₁) :
    Integrable (VectorFourier.fourierIntegral 𝐞 B₂.selfDualMeasure B₂ fun y ↦ f (x, y))
      B₂.selfDualMeasure := by
  by_cases hB₂ : B₂.Nondegenerate
  · rw [← SchwartzMap.coe_sliceRightCLM (𝕜 := ℂ), ← coe_fourierTransformCLM hB₂]
    exact integrable_selfDualMeasure B₂ _
  rw [selfDualMeasure_eq_zero_iff.2 hB₂]
  exact integrable_zero_measure

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- The partial transform in the second variable is a continuous linear map of Schwartz space: in
the coordinates of `exists_fourierIntegral_selfDualMeasure_eq` it is the Euclidean partial
transform `SchwartzMap.partialFourierSnd`. -/
private theorem exists_clm_eq_partialFourierSnd (B₂ : BilinForm ℝ V₂) :
    ∃ T : 𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F), ∀ f, ⇑(T f) = B₂.partialFourierSnd ⇑f := by
  obtain ⟨c, L, M, h⟩ := exists_fourierIntegral_selfDualMeasure_eq (E := F) B₂
  let Φ : WithLp 2 (V₁ × EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂))) ≃L[ℝ] V₁ × V₂ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ V₁).prodCongr L.symm)
  let Ψ : (V₁ × V₂) ≃L[ℝ] WithLp 2 (V₁ × EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂))) :=
    ((ContinuousLinearEquiv.refl ℝ V₁).prodCongr M).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
  -- `Φ` is `L⁻¹` on the second coordinate and `Ψ` is `M` there, so the fibre of `f ∘ Φ` through
  -- `x` is `f (x, ·) ∘ L⁻¹`, and the Euclidean partial transform of `f ∘ Φ` at `Ψ (x, η)` is
  -- `𝓕 (f (x, ·) ∘ L⁻¹) (M η)`, the self-dual transform of the fibre up to `c`.
  have hΦ (x : V₁) (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂))) :
      Φ (WithLp.toLp 2 (x, v)) = (x, L.symm v) := by
    simp [Φ]
  have hΨ (q : V₁ × V₂) : Ψ q = WithLp.toLp 2 (q.1, M q.2) := by
    simp [Ψ]
  refine ⟨c • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Ψ ∘L SchwartzMap.partialFourierSnd ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Φ, fun f ↦ ?_⟩
  ext p
  rw [partialFourierSnd_apply, h]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, hΨ, SchwartzMap.coe_partialFourierSnd,
    Real.partialFourierSnd_apply, hΦ, WithLp.toLp_fst, WithLp.toLp_snd, Function.comp_def]

/-- **The partial Fourier transform in the second variable preserves Schwartz space**:
`f ↦ ((x, η) ↦ ∫ 𝐞 (-B₂ y η) f (x, y) dy)` as a continuous linear map of `𝓢(V₁ × V₂, F)`
(`coe_schwartzPartialFourierSnd`). It is zero for degenerate `B₂`, whose self-dual measure is
zero. -/
def schwartzPartialFourierSnd (B₂ : BilinForm ℝ V₂) :
    𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F) where
  toFun f :=
    { toFun := B₂.partialFourierSnd f
      smooth' := by
        obtain ⟨T, hT⟩ := exists_clm_eq_partialFourierSnd (V₁ := V₁) (F := F) B₂
        rw [← hT]
        exact (T f).smooth'
      decay' := by
        obtain ⟨T, hT⟩ := exists_clm_eq_partialFourierSnd (V₁ := V₁) (F := F) B₂
        rw [← hT]
        exact (T f).decay' }
  map_add' f g := by
    ext p
    exact partialFourierSnd_add B₂ (integrable_fibre B₂ f p.1) (integrable_fibre B₂ g p.1)
  map_smul' c f := by
    ext p
    exact congrFun (partialFourierSnd_const_smul B₂ c f) p
  cont := by
    obtain ⟨T, hT⟩ := exists_clm_eq_partialFourierSnd (V₁ := V₁) (F := F) B₂
    convert T.continuous using 1
    ext1 f
    ext p
    exact (congrFun (hT f) p).symm

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- `B₂.schwartzPartialFourierSnd f` is the partial transform of `f` in the second variable. -/
@[simp]
theorem coe_schwartzPartialFourierSnd (B₂ : BilinForm ℝ V₂) (f : 𝓢(V₁ × V₂, F)) :
    ⇑(B₂.schwartzPartialFourierSnd f) = B₂.partialFourierSnd ⇑f :=
  (rfl)

/-- **The partial Fourier transform in the first variable preserves Schwartz space**:
`f ↦ ((ξ, y) ↦ ∫ 𝐞 (-B₁ x ξ) f (x, y) dx)` as a continuous linear map of `𝓢(V₁ × V₂, F)`
(`coe_schwartzPartialFourierFst`). -/
def schwartzPartialFourierFst (B₁ : BilinForm ℝ V₁) :
    𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ V₁ V₂) ∘L
    B₁.schwartzPartialFourierSnd ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ V₂ V₁)

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- `B₁.schwartzPartialFourierFst f` is the partial transform of `f` in the first variable. -/
@[simp]
theorem coe_schwartzPartialFourierFst (B₁ : BilinForm ℝ V₁) (f : 𝓢(V₁ × V₂, F)) :
    ⇑(B₁.schwartzPartialFourierFst f) = B₁.partialFourierFst ⇑f := by
  ext p
  simp [schwartzPartialFourierFst, partialFourierFst_apply, partialFourierSnd_apply]

variable [CompleteSpace F]

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- **Inversion for the partial transform in the second variable on Schwartz space**: if `B₂` is
nondegenerate and `B₂ (τ x) y = B₂ y x`, applying it twice is `f ↦ ((x, y) ↦ f (x, -τ y))`. -/
theorem schwartzPartialFourierSnd_schwartzPartialFourierSnd {B₂ : BilinForm ℝ V₂}
    (hB₂ : B₂.Nondegenerate) {τ : V₂ → V₂} (hτ : ∀ x y, B₂ (τ x) y = B₂ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    B₂.schwartzPartialFourierSnd (B₂.schwartzPartialFourierSnd f) p = f (p.1, -τ p.2) := by
  rw [coe_schwartzPartialFourierSnd, coe_schwartzPartialFourierSnd]
  exact partialFourierSnd_partialFourierSnd hB₂ hτ (integrable_fibre B₂ f p.1)
    (integrable_fourierIntegral_fibre B₂ f p.1)
    (f.continuous.comp (Continuous.prodMk_right p.1)).continuousAt

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- For a nondegenerate alternating `B₂`, applying the partial transform in the second variable
twice is the identity on Schwartz space. -/
theorem schwartzPartialFourierSnd_schwartzPartialFourierSnd_of_isAlt {B₂ : BilinForm ℝ V₂}
    (hB₂ : B₂.Nondegenerate) (halt : B₂.IsAlt) (f : 𝓢(V₁ × V₂, F)) :
    B₂.schwartzPartialFourierSnd (B₂.schwartzPartialFourierSnd f) = f := by
  ext p
  rw [schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ (τ := fun x ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]), neg_neg]

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- For nondegenerate `B₂` and complete `F`, the partial transform in the second variable is a
bijection of Schwartz space. -/
theorem schwartzPartialFourierSnd_bijective {B₂ : BilinForm ℝ V₂} (hB₂ : B₂.Nondegenerate) :
    Function.Bijective (B₂.schwartzPartialFourierSnd (V₁ := V₁) (F := F)) := by
  obtain ⟨τ, hτ⟩ := exists_transpose hB₂
  refine SchwartzMap.bijective_of_apply_apply ((ContinuousLinearEquiv.refl ℝ V₁).prodCongr
    (τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv) fun f ↦ ?_
  ext p
  rw [schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ hτ]
  simp

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- **Inversion for the partial transform in the first variable on Schwartz space**: if `B₁` is
nondegenerate and `B₁ (τ x) y = B₁ y x`, applying it twice is `f ↦ ((x, y) ↦ f (-τ x, y))`. -/
theorem schwartzPartialFourierFst_schwartzPartialFourierFst {B₁ : BilinForm ℝ V₁}
    (hB₁ : B₁.Nondegenerate) {τ : V₁ → V₁} (hτ : ∀ x y, B₁ (τ x) y = B₁ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    B₁.schwartzPartialFourierFst (B₁.schwartzPartialFourierFst f) p = f (-τ p.1, p.2) := by
  set g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ V₂ V₁) f
  have h₁ := integrable_fibre B₁ g p.2
  have h₂ := integrable_fourierIntegral_fibre B₁ g p.2
  simp only [g, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk] at h₁ h₂
  rw [coe_schwartzPartialFourierFst, coe_schwartzPartialFourierFst]
  exact partialFourierFst_partialFourierFst hB₁ hτ h₁ h₂
    (f.continuous.comp (Continuous.prodMk_left p.2)).continuousAt

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- For a nondegenerate alternating `B₁`, applying the partial transform in the first variable
twice is the identity on Schwartz space. -/
theorem schwartzPartialFourierFst_schwartzPartialFourierFst_of_isAlt {B₁ : BilinForm ℝ V₁}
    (hB₁ : B₁.Nondegenerate) (halt : B₁.IsAlt) (f : 𝓢(V₁ × V₂, F)) :
    B₁.schwartzPartialFourierFst (B₁.schwartzPartialFourierFst f) = f := by
  ext p
  rw [schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ (τ := fun x ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]), neg_neg]

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- For nondegenerate `B₁` and complete `F`, the partial transform in the first variable is a
bijection of Schwartz space. -/
theorem schwartzPartialFourierFst_bijective {B₁ : BilinForm ℝ V₁} (hB₁ : B₁.Nondegenerate) :
    Function.Bijective (B₁.schwartzPartialFourierFst (V₂ := V₂) (F := F)) := by
  obtain ⟨τ, hτ⟩ := exists_transpose hB₁
  refine SchwartzMap.bijective_of_apply_apply
    ((τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ V₂)) fun f ↦ ?_
  ext p
  rw [schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ hτ]
  simp

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- **The partial Fourier transform in the second variable as a topological automorphism**: for
nondegenerate `B₂` and complete `F`, `B₂.schwartzPartialFourierSnd` is a continuous linear
equivalence of `𝓢(V₁ × V₂, F)`. -/
noncomputable def schwartzPartialFourierSndCLE {B₂ : BilinForm ℝ V₂} (hB₂ : B₂.Nondegenerate) :
    𝓢(V₁ × V₂, F) ≃L[ℂ] 𝓢(V₁ × V₂, F) :=
  SchwartzMap.continuousLinearEquivOfApplyApply B₂.schwartzPartialFourierSnd <| by
    obtain ⟨τ, hτ⟩ := exists_transpose hB₂
    refine ⟨(ContinuousLinearEquiv.refl ℝ V₁).prodCongr
      (τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv, fun f ↦ ?_⟩
    ext p
    rw [schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ hτ]
    simp

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- `schwartzPartialFourierSndCLE hB` is the partial transform in the second variable. -/
@[simp]
theorem coe_schwartzPartialFourierSndCLE {B₂ : BilinForm ℝ V₂} (hB₂ : B₂.Nondegenerate) :
    ⇑(schwartzPartialFourierSndCLE (V₁ := V₁) (F := F) hB₂) = B₂.schwartzPartialFourierSnd :=
  SchwartzMap.coe_continuousLinearEquivOfApplyApply _ _

omit [MeasurableSpace V₁] [BorelSpace V₁] in
/-- The inverse of `schwartzPartialFourierSndCLE`: if `B₂ (τ x) y = B₂ y x`, then
`(schwartzPartialFourierSndCLE hB₂).symm f` at `(p.1, -τ p.2)` is the partial transform of `f` in
the second variable at `p`. -/
theorem schwartzPartialFourierSndCLE_symm_apply {B₂ : BilinForm ℝ V₂}
    (hB₂ : B₂.Nondegenerate) {τ : V₂ → V₂} (hτ : ∀ x y, B₂ (τ x) y = B₂ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    (schwartzPartialFourierSndCLE hB₂).symm f (p.1, -τ p.2) = B₂.schwartzPartialFourierSnd f p := by
  rw [← schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ hτ,
    ← coe_schwartzPartialFourierSndCLE hB₂, ContinuousLinearEquiv.apply_symm_apply]

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- **The partial Fourier transform in the first variable as a topological automorphism**: for
nondegenerate `B₁` and complete `F`, `B₁.schwartzPartialFourierFst` is a continuous linear
equivalence of `𝓢(V₁ × V₂, F)`. -/
noncomputable def schwartzPartialFourierFstCLE {B₁ : BilinForm ℝ V₁} (hB₁ : B₁.Nondegenerate) :
    𝓢(V₁ × V₂, F) ≃L[ℂ] 𝓢(V₁ × V₂, F) :=
  SchwartzMap.continuousLinearEquivOfApplyApply B₁.schwartzPartialFourierFst <| by
    obtain ⟨τ, hτ⟩ := exists_transpose hB₁
    refine ⟨(τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ V₂), fun f ↦ ?_⟩
    ext p
    rw [schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ hτ]
    simp

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- `schwartzPartialFourierFstCLE hB` is the partial transform in the first variable. -/
@[simp]
theorem coe_schwartzPartialFourierFstCLE {B₁ : BilinForm ℝ V₁} (hB₁ : B₁.Nondegenerate) :
    ⇑(schwartzPartialFourierFstCLE (V₂ := V₂) (F := F) hB₁) = B₁.schwartzPartialFourierFst :=
  SchwartzMap.coe_continuousLinearEquivOfApplyApply _ _

omit [MeasurableSpace V₂] [BorelSpace V₂] in
/-- The inverse of `schwartzPartialFourierFstCLE`: if `B₁ (τ x) y = B₁ y x`, then
`(schwartzPartialFourierFstCLE hB₁).symm f` at `(-τ p.1, p.2)` is the partial transform of `f` in
the first variable at `p`. -/
theorem schwartzPartialFourierFstCLE_symm_apply {B₁ : BilinForm ℝ V₁}
    (hB₁ : B₁.Nondegenerate) {τ : V₁ → V₁} (hτ : ∀ x y, B₁ (τ x) y = B₁ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    (schwartzPartialFourierFstCLE hB₁).symm f (-τ p.1, p.2) = B₁.schwartzPartialFourierFst f p := by
  rw [← schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ hτ,
    ← coe_schwartzPartialFourierFstCLE hB₁, ContinuousLinearEquiv.apply_symm_apply]

omit [CompleteSpace F]

/-- **Fubini on Schwartz space**: the transform for `B₁.prod B₂` and its self-dual measure is the
partial transform in the second variable followed by that in the first. -/
theorem fourierTransformCLM_prod_eq_schwartzPartialFourierFst_schwartzPartialFourierSnd
    {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (f : 𝓢(V₁ × V₂, F)) :
    fourierTransformCLM (nondegenerate_prod_iff.2 ⟨hB₁, hB₂⟩) f =
      B₁.schwartzPartialFourierFst (B₂.schwartzPartialFourierSnd f) := by
  ext p
  rw [coe_fourierTransformCLM, coe_schwartzPartialFourierFst, coe_schwartzPartialFourierSnd,
    fourierIntegral_eq_partialFourierFst_partialFourierSnd (integrable_selfDualMeasure _ f)]

/-- **Fubini on Schwartz space**: the transform for `B₁.prod B₂` and its self-dual measure is the
partial transform in the first variable followed by that in the second. -/
theorem fourierTransformCLM_prod_eq_schwartzPartialFourierSnd_schwartzPartialFourierFst
    {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (f : 𝓢(V₁ × V₂, F)) :
    fourierTransformCLM (nondegenerate_prod_iff.2 ⟨hB₁, hB₂⟩) f =
      B₂.schwartzPartialFourierSnd (B₁.schwartzPartialFourierFst f) := by
  ext p
  rw [coe_fourierTransformCLM, coe_schwartzPartialFourierSnd, coe_schwartzPartialFourierFst,
    fourierIntegral_eq_partialFourierSnd_partialFourierFst (integrable_selfDualMeasure _ f)]

/-- The partial Fourier transforms in the two variables commute on Schwartz space. -/
theorem schwartzPartialFourierFst_schwartzPartialFourierSnd_comm (B₁ : BilinForm ℝ V₁)
    (B₂ : BilinForm ℝ V₂) (f : 𝓢(V₁ × V₂, F)) :
    B₁.schwartzPartialFourierFst (B₂.schwartzPartialFourierSnd f) =
      B₂.schwartzPartialFourierSnd (B₁.schwartzPartialFourierFst f) := by
  ext p
  simp only [coe_schwartzPartialFourierFst, coe_schwartzPartialFourierSnd]
  exact congrFun (partialFourierFst_partialFourierSnd_comm
    (integrable_selfDualMeasure (B₁.prod B₂) f)) p

end Schwartz

end LinearMap.BilinForm
