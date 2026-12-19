/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ComplexContraction.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.DualMetric

/-!
# Gram products of `(1,0)`-covectors

Let `E` be a complex inner product space, regarded as a real inner product space with
`⟪v, w⟫_ℝ = Re ⟪v, w⟫` and the orthogonal complex structure `J v = i v`
(`TauCeti.AlmostComplexStructure.ofComplexModule`). A complex-linear functional `φ` on `E` is a
complex-valued real one-form of type `(1,0)`. Complex-valued forms carry the Hermitian Gram
product `h` of the complexified exterior powers (`TauCeti.complexAlternatingFormInner`), and
complex-linear functionals carry the Hermitian dual metric `h*` of the inner product of `E`
(`InnerProductSpace.dualMetric`). In finite dimension the two differ by a factor two:

`h(φ, ψ) = 2 h*(φ, ψ)`

(`TauCeti.complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap`). Indeed for
`φ = ⟪a, ·⟫` the real and imaginary parts of `φ` are the real covectors `⟪a, ·⟫_ℝ` and
`⟪i a, ·⟫_ℝ`, and each of them contributes `h*(φ, ψ)` once. For `φ = dz = dx + i dy` on `ℂ` this
is `|dz|² = |dx|² + |dy|² = 2`.

In complex coordinates `zⱼ` given by a basis `b` of `E`, with `H` the Gram matrix of `b` (the
matrix `H_kl = h_T(∂/∂z_k, ∂/∂z_l)` of the Hermitian metric), the coordinate covectors
`dzⱼ = b.coord j` have Gram products `h(dzⱼ, dzₖ) = 2 (H⁻¹)ₖⱼ`, in particular
`|dzⱼ|² = 2 (H⁻¹)ⱼⱼ` (`TauCeti.complexAlternatingFormInner_ofSubsingleton_coord`). The
conjugate-linear Gram dual of `dzⱼ`, a complexified tangent vector, is
`dzⱼ♯ = 2 ∑ₖ (H⁻¹)ₖⱼ ∂/∂zₖ`, where `∂/∂zₖ = (bₖ - i J bₖ) / 2` is the `(1,0)`-part of `bₖ`
(`TauCeti.tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord`). Where `H = I`,
for instance for the standard metric of `ℂⁿ`, these read `|dzⱼ|² = 2` and `dzⱼ♯ = 2 ∂/∂zⱼ`.

Consequently a unitary `(1,0)`-coframe `φ`, orthonormal for `h*`, has Gram norms `√2`, and the
forms `φⱼ / √2` are orthonormal for the Gram product
(`TauCeti.complexAlternatingFormInner_inv_sqrt_two_smul_ofSubsingleton_toContinuousLinearMap`).
Read through the metric, the form `⟪a, ·⟫` is the complexified vector `a + i J a = 2 a^(0,1)`
(`TauCeti.baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ`). So exterior
multiplication `e` and contraction `i` by these vectors (`TauCeti.complexWedgeLeft`,
`TauCeti.complexContraction`) satisfy `e_(φ) i_(ψ) + i_(ψ) e_(φ) = 2 h*(ψ, φ)` for
`φ = ⟪a, ·⟫` and `ψ = ⟪c, ·⟫` (`TauCeti.complexWedgeLeft_comp_complexContraction_add_innerₛₗ`),
which is `e_(φⱼ) i_(φₖ) + i_(φₖ) e_(φⱼ) = 2 δⱼₖ` in a unitary coframe
(`TauCeti.complexWedgeLeft_comp_complexContraction_add_innerₛₗ_of_orthonormal`). These fix the
normalizations of `(1,0)`-coframes under which the principal symbol of the Dolbeault Laplacian
is `σ(Δ_∂bar)(ξ) = ½ |ξ|² Id`.

## Main results

* `TauCeti.complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap`:
  `h(φ, ψ) = 2 h*(φ, ψ)` for complex-linear functionals `φ` and `ψ`.
* `TauCeti.complexAlternatingFormInner_ofSubsingleton_coord`: `h(dzⱼ, dzₖ) = 2 (H⁻¹)ₖⱼ`.
* `TauCeti.complexAlternatingFormInner_inv_sqrt_two_smul_ofSubsingleton_toContinuousLinearMap`:
  for a unitary `(1,0)`-coframe `φ`, the forms `φⱼ / √2` are Gram-orthonormal.
* `TauCeti.baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ`: the complexified vector
  of the form `⟪a, ·⟫` is `2 a^(0,1)`.
* `TauCeti.tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord`:
  `dzⱼ♯ = 2 ∑ₖ (H⁻¹)ₖⱼ ∂/∂zₖ`.
* `TauCeti.complexWedgeLeft_comp_complexContraction_add_innerₛₗ`,
  `TauCeti.complexWedgeLeft_comp_complexContraction_add_innerₛₗ_of_orthonormal`: the
  anticommutators `e_(φ) i_(ψ) + i_(ψ) e_(φ) = 2 h*(ψ, φ)`, equal to `2 δⱼₖ` in a unitary
  coframe.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 (the Hermitian
  structure of the exterior algebra of a Hermitian space).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 1.2.
-/

public section

noncomputable section

open Complex InnerProductSpace Matrix Module
open TauCeti.AlmostComplexStructure (ofComplexModule)
open scoped TensorProduct ComplexConjugate

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace TauCeti

section FiniteDimensional

variable [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

/-- The real part of the form `⟪a, ·⟫` is the real covector `⟪a, ·⟫_ℝ`. -/
private theorem reCLM_compContinuousAlternatingMap_innerₛₗ (a : E) :
    reCLM.compContinuousAlternatingMap (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap ((innerₛₗ ℂ a).restrictScalars ℝ))) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (innerSL ℝ a) := by
  ext v
  simp [real_inner_eq_re_inner ℂ]

/-- The imaginary part of the form `⟪a, ·⟫` is the real covector `⟪i a, ·⟫_ℝ`. -/
private theorem imCLM_compContinuousAlternatingMap_innerₛₗ (a : E) :
    imCLM.compContinuousAlternatingMap (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap ((innerₛₗ ℂ a).restrictScalars ℝ))) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (innerSL ℝ (I • a)) := by
  ext v
  simp [real_inner_eq_re_inner ℂ, inner_smul_left]

/-- **The Gram product of `(1,0)`-forms is twice the dual metric**: for complex-linear
functionals `φ` and `ψ` on `E`, regarded as complex-valued real one-forms,
`h(φ, ψ) = 2 h*(φ, ψ)`, where `h` is the Hermitian Gram product of complex-valued forms and `h*`
the Hermitian dual metric of `E`. -/
theorem complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap
    (φ ψ : Module.Dual ℂ E) :
    complexAlternatingFormInner E 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap (φ.restrictScalars ℝ)))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap (ψ.restrictScalars ℝ))) =
      2 * dualMetric ℂ E φ ψ := by
  -- By Riesz duality, `φ = ⟪a, ·⟫` and `ψ = ⟪c, ·⟫`.
  have hRiesz (φ : Module.Dual ℂ E) : ∃ a : E, innerₛₗ ℂ a = φ :=
    ⟨(toDual ℂ E).symm (LinearMap.toContinuousLinearMap φ), by ext v; simp [toDual_symm_apply]⟩
  obtain ⟨a, rfl⟩ := hRiesz φ
  obtain ⟨c, rfl⟩ := hRiesz ψ
  -- The real and imaginary parts of `⟪a, ·⟫` are `⟪a, ·⟫_ℝ` and `⟪i a, ·⟫_ℝ`.
  rw [complexAlternatingFormInner_eq, reCLM_compContinuousAlternatingMap_innerₛₗ,
    imCLM_compContinuousAlternatingMap_innerₛₗ, reCLM_compContinuousAlternatingMap_innerₛₗ,
    imCLM_compContinuousAlternatingMap_innerₛₗ, alternatingFormInner_ofSubsingleton_innerSL,
    alternatingFormInner_ofSubsingleton_innerSL, alternatingFormInner_ofSubsingleton_innerSL,
    alternatingFormInner_ofSubsingleton_innerSL, dualMetric_innerₛₗ]
  apply Complex.ext <;> simp [real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right] <;> ring

/-- **The Gram products of coordinate covectors**: for complex coordinates given by a basis `b`
of `E`, with Gram matrix `H`, the coordinate covectors `dzⱼ = b.coord j` satisfy
`h(dzⱼ, dzₖ) = 2 (H⁻¹)ₖⱼ`; in particular `|dzⱼ|² = 2 (H⁻¹)ⱼⱼ`. -/
theorem complexAlternatingFormInner_ofSubsingleton_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (j k : ι) :
    complexAlternatingFormInner E 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((b.coord j).restrictScalars ℝ)))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((b.coord k).restrictScalars ℝ))) =
      2 * (gram ℂ b)⁻¹ k j := by
  rw [complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap, dualMetric_coord]

/-- **Unitary `(1,0)`-coframes have Gram norm `√2`**: if the complex-linear functionals `φ i` are
orthonormal for the dual metric `h*`, then the forms `φ i / √2` are orthonormal for the Gram
product of complex-valued forms. -/
theorem complexAlternatingFormInner_inv_sqrt_two_smul_ofSubsingleton_toContinuousLinearMap
    {ι : Type*} [DecidableEq ι] {φ : ι → Module.Dual ℂ E}
    (hφ : ∀ i j, dualMetric ℂ E (φ i) (φ j) = if i = j then 1 else 0) (i j : ι) :
    complexAlternatingFormInner E 1
        ((√2)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((φ i).restrictScalars ℝ)))
        ((√2)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((φ j).restrictScalars ℝ))) =
      if i = j then 1 else 0 := by
  have hsmul (x : E [⋀^Fin 1]→L[ℝ] ℂ) : (√2)⁻¹ • x = (((√2)⁻¹ : ℝ) : ℂ) • x := by
    ext v
    simp
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  rw [hsmul, hsmul, LinearMap.map_smulₛₗ₂, LinearMap.map_smul,
    complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap, hφ]
  simp only [smul_eq_mul, conj_ofReal]
  split_ifs
  · rw [ofReal_inv, mul_one, ← mul_assoc, ← mul_inv, ← sq, h2, inv_mul_cancel₀ two_ne_zero]
  · simp

/-- **The vector of a `(1,0)`-covector**: under the identification of complex-valued one-forms
with complexified vectors (`TauCeti.complexAlternatingFormEquiv`, followed by `⋀¹ E ≃ E`), the
form `⟪a, ·⟫` is `a + i J a = 2 a^(0,1)`, twice the `(0,1)`-part of `a`. -/
theorem baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ (a : E) :
    (exteriorPower.oneEquiv ℝ E).toLinearMap.baseChange ℂ
        ((complexAlternatingFormEquiv E 1).symm
          (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
            (LinearMap.toContinuousLinearMap ((innerₛₗ ℂ a).restrictScalars ℝ)))) =
      (2 : ℂ) • (ofComplexModule E).antiholomorphicPart a := by
  rw [complexAlternatingFormEquiv_symm_apply, reCLM_compContinuousAlternatingMap_innerₛₗ,
    imCLM_compContinuousAlternatingMap_innerₛₗ,
    ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti,
    ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    AlmostComplexStructure.antiholomorphicPart_apply]
  simp only [map_add, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
    exteriorPower.oneEquiv_ιMulti, AlmostComplexStructure.ofComplexModule_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_smul]
  norm_num

/-- **The Gram dual of a coordinate covector**: for complex coordinates given by a basis `b` of
`E`, with Gram matrix `H`, the conjugate-linear Gram dual of `dzⱼ = b.coord j`, the conjugate
`TauCeti.tmulConj` of its complexified vector, is `dzⱼ♯ = 2 ∑ₖ (H⁻¹)ₖⱼ ∂/∂zₖ`, where
`∂/∂zₖ = (bₖ - i J bₖ) / 2` is the `(1,0)`-part of `bₖ`. -/
theorem tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (j : ι) :
    tmulConj E ((exteriorPower.oneEquiv ℝ E).toLinearMap.baseChange ℂ
        ((complexAlternatingFormEquiv E 1).symm
          (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
            (LinearMap.toContinuousLinearMap ((b.coord j).restrictScalars ℝ))))) =
      (2 : ℂ) • ∑ k, (gram ℂ b)⁻¹ k j • (ofComplexModule E).holomorphicPart (b k) := by
  -- `dzⱼ = ⟪aⱼ, ·⟫` for `aⱼ = ∑ₖ (H⁻¹)ₖⱼ bₖ`.
  have hcoord : b.coord j = innerₛₗ ℂ (∑ k, (gram ℂ b)⁻¹ k j • b k) := by
    ext v
    rw [← toDual_symm_coord, innerₛₗ_apply_apply, toDual_symm_apply,
      LinearMap.coe_toContinuousLinearMap']
  -- The `(1,0)`-part is complex-linear for the complex structure of `E`: split `c = re + i im`.
  have hsmul (c : ℂ) (v : E) :
      (ofComplexModule E).holomorphicPart (c • v) = c • (ofComplexModule E).holomorphicPart v := by
    have hc : c • v = c.re • v + c.im • ofComplexModule E v := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul,
        AlmostComplexStructure.ofComplexModule_apply]
    rw [hc, map_add, map_smul, map_smul, AlmostComplexStructure.holomorphicPart_apply_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    -- The two sides differ only in the instance path of the real scalar action on `ℂ ⊗[ℝ] E`.
    rfl
  rw [hcoord, baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ, map_smulₛₗ,
    AlmostComplexStructure.tmulConj_antiholomorphicPart, map_sum]
  simp [hsmul, map_ofNat]

end FiniteDimensional

section Anticommutator

/-- **Anticommutators of `(1,0)`-covectors**: exterior multiplication by the vector `2 a^(0,1)`
of the form `φ = ⟪a, ·⟫` and contraction by the vector `2 c^(0,1)` of `ψ = ⟪c, ·⟫`
anticommute to `2 h*(ψ, φ) = 2 ⟪a, c⟫`. -/
theorem complexWedgeLeft_comp_complexContraction_add_innerₛₗ (n : ℕ) (a c : E) :
    complexWedgeLeft n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart a) ∘ₗ
          complexContraction n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart c) +
        complexContraction (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart c) ∘ₗ
          complexWedgeLeft (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart a) =
      (2 * ⟪a, c⟫_ℂ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add, LinearMap.map_smulₛₗ₂, LinearMap.map_smul,
    (ofComplexModule E).sesqComplexification_antiholomorphicPart_antiholomorphicPart
      (g := innerₗ E) (fun v w ↦ by simp [real_inner_eq_re_inner ℂ, inner_smul_left,
        inner_smul_right])]
  congr 1
  apply Complex.ext <;>
    simp [real_inner_eq_re_inner ℂ, inner_smul_right, map_ofNat, inner_im_symm c a,
      inner_re_symm c a]

/-- **The anticommutators in a unitary coframe**: for an orthonormal family `u` of `E`, the dual
unitary `(1,0)`-coframe `φⱼ = ⟪uⱼ, ·⟫` has vectors `θⱼ = 2 uⱼ^(0,1)`, and
`e_(θⱼ) i_(θₖ) + i_(θₖ) e_(θⱼ) = 2 δⱼₖ`. -/
theorem complexWedgeLeft_comp_complexContraction_add_innerₛₗ_of_orthonormal {ι : Type*}
    [DecidableEq ι] {u : ι → E} (hu : Orthonormal ℂ u) (n : ℕ) (j k : ι) :
    complexWedgeLeft n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u j)) ∘ₗ
          complexContraction n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u k)) +
        complexContraction (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u k)) ∘ₗ
          complexWedgeLeft (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u j)) =
      (if j = k then 2 else 0 : ℂ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add_innerₛₗ, orthonormal_iff_ite.1 hu]
  split_ifs <;> simp

end Anticommutator

end TauCeti
