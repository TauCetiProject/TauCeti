/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

/-!
# The conjugate Hodge star of forms with values in a Hermitian vector space

Let `V` be an oriented finite-dimensional real inner product space of dimension `k + l`. This file
studies continuous alternating forms on `V` with values in a coefficient space, the fibrewise
model of differential forms with values in a vector bundle.

* The **Hodge star of `F`-valued forms** (`Orientation.valuedFormHodgeStar`), for any real
  topological vector space `F` of coefficients, acts coefficientwise: `⋆(a x) = (⋆a) x` for a
  real form `a` and `x ∈ F` (`Orientation.valuedFormHodgeStar_smulRight`). It extends the Hodge
  stars `Orientation.formHodgeStar` of real forms and `Orientation.complexFormHodgeStar` of
  complex forms, commutes with continuous linear maps of the coefficients, and squares to
  `(-1) ^ (k l)`.
* Its **wedge characterization**: for a continuous bilinear pairing `μ : F₁ × F₂ → F₃`,
  `F₁`-valued `k`-forms `α` and `F₂`-valued `k`-forms `β`,
  `α ∧_μ ⋆β = (∑ᵢ μ (α cᵢ) (β cᵢ)) vol` for every orthonormal basis `(cᵢ)` of `⋀ᵏ V`
  (`Orientation.pairedWedge_valuedFormHodgeStar_apply`). For real forms and multiplication this is
  `α ∧ ⋆β = ⟨α, β⟩ vol` (`Orientation.wedge_formHodgeStar_apply`).

Now let `W` be a complex inner product space, such as the fibre of a Hermitian vector bundle `E`,
with dual `W* = StrongDual ℂ W`; for the conjugate star `W` is assumed complete, as every
finite-dimensional fibre is.

* `W`-valued `k`-forms carry the **Hermitian product** `h(α, β) = ∑ᵢ ⟪α cᵢ, β cᵢ⟫` for any
  orthonormal basis `(cᵢ)` of `⋀ᵏ V` (`TauCeti.hermitianFormInner`), the tensor product of the
  Gram product of forms with the metric of `W`, conjugate-linear in `α`. It is conjugate
  symmetric and positive definite.
* The **conjugate Hodge star** `barStar_E β = ♭ ∘ ⋆β` of a `W`-valued `k`-form is the `W*`-valued
  `l`-form obtained by applying the conjugate-linear Riesz identification `♭ : W → W*`,
  `♭ w = ⟪w, ·⟫`, to the coefficients of `⋆β` (`Orientation.dualBarHodgeStar`). It is
  conjugate-linear in `β`, and it is invertible: transporting back along `♭` and applying `⋆`
  again gives `(-1) ^ (k l) β`
  (`Orientation.valuedFormHodgeStar_dualBarHodgeStar`).
* The **Hermitian pairing identity**: with the evaluation pairing `(s, φ) ↦ φ s` of `W` and `W*`,
  in this order, `α ∧_ev barStar_E β = h(β, α) vol`
  (`Orientation.pairedWedge_dualBarHodgeStar_apply`). In particular `α ∧_ev barStar_E α` is the
  real nonnegative multiple `|α|² vol` of the volume form
  (`Orientation.pairedWedge_dualBarHodgeStar_self_apply`).

For `W = ℂ` with its standard metric the Hermitian product is the Gram product
`TauCeti.complexAlternatingFormInner` of complex-valued forms
(`TauCeti.hermitianFormInner_eq_complexAlternatingFormInner`). On a Hermitian vector bundle these
are the fibrewise models of the conjugate star `Ω^k(E) → Ω^l(E*)` and of the identity whose
integral relates the wedge pairing of `Ω^k(E)` with `Ω^l(E*)` to the `L²` product, the pairing of
Serre duality.

## Main definitions

* `Orientation.valuedFormHodgeStar`: the Hodge star of forms with values in a real topological
  vector space.
* `TauCeti.hermitianFormInner`: the Hermitian product of forms with values in a complex inner
  product space.
* `Orientation.dualBarHodgeStar`: the conjugate Hodge star `β ↦ ♭ ∘ ⋆β` from `W`-valued forms to
  `W*`-valued forms.

## Main results

* `Orientation.pairedWedge_valuedFormHodgeStar_apply`: `α ∧_μ ⋆β = (∑ᵢ μ (α cᵢ) (β cᵢ)) vol`.
* `Orientation.valuedFormHodgeStar_valuedFormHodgeStar`: `⋆⋆α = (-1) ^ (k l) α`.
* `Orientation.valuedFormHodgeStar_eq_formHodgeStar`,
  `Orientation.valuedFormHodgeStar_eq_complexFormHodgeStar`: on real and on complex forms it is
  the Hodge star of forms and the complex-linear Hodge star.
* `TauCeti.hermitianFormInner_eq_sum`, `TauCeti.conj_hermitianFormInner`,
  `TauCeti.hermitianFormInner_self_eq_zero`: the Hermitian product in an orthonormal basis, its
  conjugate symmetry and its definiteness.
* `TauCeti.hermitianFormInner_eq_complexAlternatingFormInner`: for `W = ℂ` it is the Hermitian Gram
  product of complex-valued forms.
* `Orientation.pairedWedge_dualBarHodgeStar_apply`: `α ∧_ev barStar_E β = h(β, α) vol`.
* `Orientation.valuedFormHodgeStar_dualBarHodgeStar`: `⋆(♭⁻¹ ∘ barStar_E β) = (-1) ^ (k l) β`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3), and
  §7 (the conjugate-linear star `#` and its version for Hermitian vector bundles).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 4.1
  (the conjugate star of a Hermitian holomorphic vector bundle, with values in the forms of
  the dual bundle).
-/

public section

noncomputable section

open Module exteriorPower TauCeti ContinuousAlternatingMap
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Wedges of decomposable vector-valued forms -/

namespace ContinuousAlternatingMap

variable {E F₁ F₂ F₃ : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousSMul ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousSMul ℝ F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousSMul ℝ F₃] {k l : ℕ}

/-- The paired wedge of the decomposable forms `a x` and `b y`, with real forms `a` and `b`, is
`(a ∧ b) μ(x, y)`. -/
theorem pairedWedge_smulRight_smulRight (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (a : E [⋀^Fin k]→L[ℝ] ℝ)
    (b : E [⋀^Fin l]→L[ℝ] ℝ) (x : F₁) (y : F₂) :
    pairedWedge μ hμ (a.smulRight x) (b.smulRight y) =
      (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        b).smulRight (μ x y) := by
  -- Both decomposable forms, and the result, are images of real forms under `t ↦ t • z`.
  have ha : a.smulRight x = ((ContinuousLinearMap.id ℝ ℝ).smulRight x).compContinuousAlternatingMap
      a := by
    ext v
    simp
  have hb : b.smulRight y = ((ContinuousLinearMap.id ℝ ℝ).smulRight y).compContinuousAlternatingMap
      b := by
    ext v
    simp
  have hab : (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      b).smulRight (μ x y) = ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (μ x y)).compContinuousAlternatingMap (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a b) := by
    ext v
    simp
  rw [ha, hb, hab, compContinuousAlternatingMap_pairedWedge _ _ μ hμ]
  intro s t
  simp [smul_smul, mul_comm]

end ContinuousAlternatingMap

/-! ### The Hodge star of vector-valued forms -/

namespace Orientation

variable {n : ℕ} [_i : Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {k l : ℕ}

section Valued

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [ContinuousAdd G] [ContinuousSMul ℝ G]

/-- The **Hodge star of `F`-valued forms**, `k`-forms to `l`-forms for `k + l = finrank ℝ V`: the
Hodge star `Orientation.vectorFormHodgeStar` of the induced linear maps on `⋀ᵏ V`, which
precomposes with the inverse of the Hodge star of `⋀ˡ V`. It acts on the coefficients of a form,
`⋆(a x) = (⋆a) x` (`Orientation.valuedFormHodgeStar_smulRight`). -/
def valuedFormHodgeStar (hkl : k + l = finrank ℝ V) :
    (V [⋀^Fin k]→L[ℝ] F) ≃ₗ[ℝ] V [⋀^Fin l]→L[ℝ] F :=
  ((continuousAlternatingMapLinearEquiv ℝ V k F).trans (o.vectorFormHodgeStar hkl)).trans
    (continuousAlternatingMapLinearEquiv ℝ V l F).symm

/-- The linear map on `⋀ˡ V` induced by `⋆α` is the Hodge star of the one induced by `α`. -/
@[simp]
theorem continuousAlternatingMapLinearEquiv_valuedFormHodgeStar (hkl : k + l = finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] F) :
    continuousAlternatingMapLinearEquiv ℝ V l F (o.valuedFormHodgeStar hkl α) =
      o.vectorFormHodgeStar hkl (continuousAlternatingMapLinearEquiv ℝ V k F α) := by
  simp [valuedFormHodgeStar]

/-- The Hodge star of `α` evaluates on `(v₁, …, vₗ)` as `α` on `⋆⁻¹(v₁ ∧ ⋯ ∧ vₗ)`. -/
theorem valuedFormHodgeStar_apply (hkl : k + l = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] F)
    (v : Fin l → V) :
    o.valuedFormHodgeStar hkl α v =
      continuousAlternatingMapLinearEquiv ℝ V k F α ((o.hodgeStar hkl).symm (ιMulti ℝ l v)) := by
  rw [← continuousAlternatingMapLinearEquiv_apply_ιMulti,
    continuousAlternatingMapLinearEquiv_valuedFormHodgeStar, vectorFormHodgeStar_apply]

/-- The Hodge star of the decomposable form `a x`, with `a` real-valued, is `(⋆a) x`. -/
@[simp]
theorem valuedFormHodgeStar_smulRight (hkl : k + l = finrank ℝ V) (a : V [⋀^Fin k]→L[ℝ] ℝ)
    (x : F) : o.valuedFormHodgeStar hkl (a.smulRight x) = (o.formHodgeStar hkl a).smulRight x := by
  apply (continuousAlternatingMapLinearEquiv ℝ V l F).injective
  rw [continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    continuousAlternatingMapLinearEquiv_smulRight, continuousAlternatingMapLinearEquiv_smulRight,
    vectorFormHodgeStar_smulRight, vectorFormHodgeStar_continuousAlternatingMapLinearEquiv]

/-- The Hodge star of `F`-valued forms commutes with continuous linear maps of the coefficients. -/
theorem compContinuousAlternatingMap_valuedFormHodgeStar (hkl : k + l = finrank ℝ V)
    (T : F →L[ℝ] G) (α : V [⋀^Fin k]→L[ℝ] F) :
    T.compContinuousAlternatingMap (o.valuedFormHodgeStar hkl α) =
      o.valuedFormHodgeStar hkl (T.compContinuousAlternatingMap α) := by
  apply (continuousAlternatingMapLinearEquiv ℝ V l G).injective
  rw [continuousAlternatingMapLinearEquiv_compContinuousAlternatingMap,
    continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    continuousAlternatingMapLinearEquiv_compContinuousAlternatingMap, vectorFormHodgeStar_comp]

/-- The Hodge star of `F`-valued forms commutes with scalars acting on the coefficients, such as
complex scalars on a complex vector space. -/
theorem valuedFormHodgeStar_smul (hkl : k + l = finrank ℝ V) {S : Type*} [Monoid S]
    [DistribMulAction S F] [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (c : S)
    (α : V [⋀^Fin k]→L[ℝ] F) :
    o.valuedFormHodgeStar hkl (c • α) = c • o.valuedFormHodgeStar hkl α := by
  ext v
  simp [valuedFormHodgeStar_apply]

/-- On real-valued forms the Hodge star of vector-valued forms is the Hodge star of forms. -/
@[simp]
theorem valuedFormHodgeStar_eq_formHodgeStar (hkl : k + l = finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) : o.valuedFormHodgeStar hkl α = o.formHodgeStar hkl α := by
  apply (continuousAlternatingMapLinearEquiv ℝ V l ℝ).injective
  rw [continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    vectorFormHodgeStar_continuousAlternatingMapLinearEquiv]

/-- On complex-valued forms the Hodge star of vector-valued forms is the complex-linear Hodge star
of complex-valued forms. -/
@[simp]
theorem valuedFormHodgeStar_eq_complexFormHodgeStar (hkl : k + l = finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) : o.valuedFormHodgeStar hkl α = o.complexFormHodgeStar hkl α := by
  apply (continuousAlternatingMapLinearEquiv ℝ V l ℂ).injective
  rw [continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    vectorFormHodgeStar_continuousAlternatingMapLinearEquiv_complex]

/-- **The square of the Hodge star of vector-valued forms**: `⋆⋆α = (-1) ^ (k l) α` for an
`F`-valued `k`-form `α`. -/
theorem valuedFormHodgeStar_valuedFormHodgeStar (hkl : k + l = finrank ℝ V)
    (hlk : l + k = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] F) :
    o.valuedFormHodgeStar hlk (o.valuedFormHodgeStar hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  -- Expand `α` into decomposable forms, on which the star acts through the real Hodge star.
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  rw [← sum_smulRight_alternatingFormEquiv c α]
  simp only [_root_.map_sum, valuedFormHodgeStar_smulRight, formHodgeStar_formHodgeStar,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext v
  simp [smul_smul]

end Valued

section Wedge

variable {F₁ F₂ F₃ : Type*}
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousAdd F₁] [ContinuousSMul ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousAdd F₂] [ContinuousSMul ℝ F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousSMul ℝ F₃]

/-- **The wedge characterization of the Hodge star of vector-valued forms**: for a continuous
bilinear pairing `μ`, an `F₁`-valued `k`-form `α` and an `F₂`-valued `k`-form `β`,
`α ∧_μ ⋆β = (∑ᵢ μ (α cᵢ) (β cᵢ)) vol` for every orthonormal basis `(cᵢ)` of `⋀ᵏ V`, where `α cᵢ`
is the value of the linear map on `⋀ᵏ V` induced by `α`, and `vol` is the volume form of the
orientation read in degree `k + l = finrank ℝ V`. -/
theorem pairedWedge_valuedFormHodgeStar_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (hkl : k + l = finrank ℝ V)
    {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (α : V [⋀^Fin k]→L[ℝ] F₁)
    (β : V [⋀^Fin k]→L[ℝ] F₂) (v : Fin (k + l) → V) :
    pairedWedge μ hμ α (o.valuedFormHodgeStar hkl β) v =
      o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) •
        ∑ i, μ (continuousAlternatingMapLinearEquiv ℝ V k F₁ α (c i))
          (continuousAlternatingMapLinearEquiv ℝ V k F₂ β (c i)) := by
  classical
  -- Expand both forms in the basis; the pairing of the real forms of `cᵢ` and `cⱼ` is `δᵢⱼ`.
  conv_lhs =>
    rw [← sum_smulRight_alternatingFormEquiv c α, ← sum_smulRight_alternatingFormEquiv c β]
  rw [_root_.map_sum, pairedWedge_sum_left, sum_apply]
  simp_rw [pairedWedge_sum_right, sum_apply, valuedFormHodgeStar_smulRight,
    pairedWedge_smulRight_smulRight, smulRight_apply, ← wedge_def, wedge_formHodgeStar_apply,
    alternatingFormInner_alternatingFormEquiv, c.inner_eq_ite, ite_mul, one_mul, zero_mul,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]

end Wedge

end Orientation

/-! ### The Hermitian product of forms with values in a Hermitian vector space -/

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {k : ℕ}

/-- The real bilinear map `(x, y) ↦ ⟪α x, β y⟫` on `⋀ᵏ V`, whose metric trace is the Hermitian
product of `α` and `β`. -/
private def hermitianBilinMap (α β : V [⋀^Fin k]→L[ℝ] W) :
    LinearMap.BilinMap ℝ (⋀[ℝ]^k V) ℂ :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ ⟪continuousAlternatingMapLinearEquiv ℝ V k W α x,
      continuousAlternatingMapLinearEquiv ℝ V k W β y⟫_ℂ)
    (fun _ _ _ ↦ by simp [inner_add_left])
    (fun r _ _ ↦ by rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left])
    (fun _ _ _ ↦ by simp [inner_add_right])
    (fun r _ _ ↦ by rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right])

/-- The trace of `hermitianBilinMap` in any orthonormal basis is the same. -/
private theorem sum_inner_eq_sum_inner {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (c' : OrthonormalBasis ι' ℝ (⋀[ℝ]^k V))
    (α β : V [⋀^Fin k]→L[ℝ] W) :
    ∑ i, ⟪continuousAlternatingMapLinearEquiv ℝ V k W α (c i),
        continuousAlternatingMapLinearEquiv ℝ V k W β (c i)⟫_ℂ =
      ∑ i, ⟪continuousAlternatingMapLinearEquiv ℝ V k W α (c' i),
        continuousAlternatingMapLinearEquiv ℝ V k W β (c' i)⟫_ℂ := by
  have h := (LinearMap.BilinMap.metricTrace_eq_sum (hermitianBilinMap α β) c).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum (hermitianBilinMap α β) c')
  simpa [hermitianBilinMap] using h

variable (V W k) in
/-- **The Hermitian product of `W`-valued `k`-forms**, conjugate-linear in the first argument:
`h(α, β) = ∑ᵢ ⟪α cᵢ, β cᵢ⟫` for any orthonormal basis `(cᵢ)` of `⋀ᵏ V`
(`TauCeti.hermitianFormInner_eq_sum`), where `α cᵢ` is the value of the linear map on `⋀ᵏ V`
induced by `α`. It is the tensor product of the Gram product of real forms with the Hermitian
metric of `W`. -/
def hermitianFormInner :
    (V [⋀^Fin k]→L[ℝ] W) →ₗ⋆[ℂ] (V [⋀^Fin k]→L[ℝ] W) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun α β ↦ ∑ i, ⟪continuousAlternatingMapLinearEquiv ℝ V k W α
        (stdOrthonormalBasis ℝ (⋀[ℝ]^k V) i),
      continuousAlternatingMapLinearEquiv ℝ V k W β (stdOrthonormalBasis ℝ (⋀[ℝ]^k V) i)⟫_ℂ)
    (fun _ _ _ ↦ by simp [inner_add_left, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [inner_smul_left, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [inner_add_right, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [inner_smul_right, Finset.mul_sum])

/-- **The Hermitian product in an orthonormal basis** `(cᵢ)` of `⋀ᵏ V`:
`h(α, β) = ∑ᵢ ⟪α cᵢ, β cᵢ⟫`. -/
theorem hermitianFormInner_eq_sum {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V))
    (α β : V [⋀^Fin k]→L[ℝ] W) :
    hermitianFormInner V W k α β =
      ∑ i, ⟪continuousAlternatingMapLinearEquiv ℝ V k W α (c i),
        continuousAlternatingMapLinearEquiv ℝ V k W β (c i)⟫_ℂ := by
  rw [hermitianFormInner, LinearMap.mk₂'ₛₗ_apply]
  exact sum_inner_eq_sum_inner _ c α β

/-- The Hermitian product is conjugate symmetric: `conj (h(α, β)) = h(β, α)`. -/
@[simp]
theorem conj_hermitianFormInner (α β : V [⋀^Fin k]→L[ℝ] W) :
    conj (hermitianFormInner V W k α β) = hermitianFormInner V W k β α := by
  simp [hermitianFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k V)), _root_.map_sum]

/-- The Hermitian product of a form with itself is the sum of the squared norms of its values on
an orthonormal basis of `⋀ᵏ V`, a nonnegative real number. -/
theorem hermitianFormInner_self_eq_sum {ι : Type*} [Fintype ι]
    (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (α : V [⋀^Fin k]→L[ℝ] W) :
    hermitianFormInner V W k α α =
      ((∑ i, ‖continuousAlternatingMapLinearEquiv ℝ V k W α (c i)‖ ^ 2 : ℝ) : ℂ) := by
  simp [hermitianFormInner_eq_sum c, inner_self_eq_norm_sq_to_K]

/-- The Hermitian product is definite: `h(α, α) = 0` only for `α = 0`. -/
theorem hermitianFormInner_self_eq_zero {α : V [⋀^Fin k]→L[ℝ] W} :
    hermitianFormInner V W k α α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  rw [hermitianFormInner_self_eq_sum c, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  refine (continuousAlternatingMapLinearEquiv ℝ V k W).injective (c.toBasis.ext fun i ↦ ?_)
  simpa using h i (Finset.mem_univ i)

/-- For complex-valued forms, with the standard metric of `ℂ`, the Hermitian product is the
Hermitian Gram product `TauCeti.complexAlternatingFormInner` of the complexified exterior powers. -/
theorem hermitianFormInner_eq_complexAlternatingFormInner (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V ℂ k α β = complexAlternatingFormInner V k α β := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  -- The linear map on `⋀ᵏ V` induced by the form of `z ⊗ x` is `⟪x, ·⟫ z`.
  have hform (z : ℂ) (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^k V) :
      continuousAlternatingMapLinearEquiv ℝ V k ℂ (complexAlternatingFormEquiv V k (z ⊗ₜ x)) y =
        z * (⟪x, y⟫_ℝ : ℂ) := by
    have h : continuousAlternatingMapLinearEquiv ℝ V k ℂ
        (complexAlternatingFormEquiv V k (z ⊗ₜ x)) = (innerₗ (⋀[ℝ]^k V) x).smulRight z := by
      ext v
      simp [Complex.real_smul, mul_comm]
    simp [h, Complex.real_smul, mul_comm]
  obtain ⟨x, rfl⟩ := (complexAlternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (complexAlternatingFormEquiv V k).surjective β
  rw [complexAlternatingFormInner_complexAlternatingFormEquiv]
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [hx, hx']
  | tmul z x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp [hy, hy']
    | tmul w y =>
      rw [hermitianFormInner_eq_sum c, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply, ← c.sum_inner_mul_inner x y, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hform, hform, real_inner_comm (c i) y]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring

end TauCeti

/-! ### The conjugate Hodge star with values in the dual space -/

namespace Orientation

variable {n : ℕ} [_i : Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {k l : ℕ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The **conjugate Hodge star of `W`-valued forms**, `barStar_E β = ♭ ∘ ⋆β` for
`k + l = finrank ℝ V`: the `W*`-valued `l`-form obtained from the Hodge star of the `W`-valued
`k`-form `β` by the conjugate-linear Riesz identification `♭ w = ⟪w, ·⟫` of the coefficients. It is
conjugate-linear in `β`, and `α ∧_ev barStar_E β = h(β, α) vol`
(`Orientation.pairedWedge_dualBarHodgeStar_apply`). -/
def dualBarHodgeStar (hkl : k + l = finrank ℝ V) :
    (V [⋀^Fin k]→L[ℝ] W) →ₗ⋆[ℂ] V [⋀^Fin l]→L[ℝ] StrongDual ℂ W where
  toFun β := (((InnerProductSpace.toDual ℂ W : W →+ StrongDual ℂ W)).toRealLinearMap
    (InnerProductSpace.toDual ℂ W).continuous).compContinuousAlternatingMap
      (o.valuedFormHodgeStar hkl β)
  map_add' β γ := by
    ext v
    simp
  map_smul' c β := by
    ext v w
    simp [valuedFormHodgeStar_smul, inner_smul_left]

/-- The conjugate Hodge star evaluates as `barStar_E β (v) (w) = ⟪⋆β (v), w⟫`. -/
@[simp]
theorem dualBarHodgeStar_apply_apply (hkl : k + l = finrank ℝ V) (β : V [⋀^Fin k]→L[ℝ] W)
    (v : Fin l → V) (w : W) :
    o.dualBarHodgeStar hkl β v w = ⟪o.valuedFormHodgeStar hkl β v, w⟫_ℂ := by
  simp [dualBarHodgeStar]

/-- **The Hermitian pairing identity**: with the evaluation pairing `(s, φ) ↦ φ s` of `W` and `W*`,
`α ∧_ev barStar_E β = h(β, α) vol` for `W`-valued `k`-forms `α` and `β`, where `h` is the Hermitian
product `TauCeti.hermitianFormInner` and `vol` is the volume form of the orientation read in degree
`k + l = finrank ℝ V`. -/
theorem pairedWedge_dualBarHodgeStar_apply (hkl : k + l = finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] W) (v : Fin (k + l) → V) :
    pairedWedge (ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).flip
        (ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).flip.continuous₂ α
        (o.dualBarHodgeStar hkl β) v =
      hermitianFormInner V W k β α * o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  have h : o.dualBarHodgeStar hkl β = o.valuedFormHodgeStar hkl
      ((((InnerProductSpace.toDual ℂ W : W →+ StrongDual ℂ W)).toRealLinearMap
        (InnerProductSpace.toDual ℂ W).continuous).compContinuousAlternatingMap β) := by
    rw [← compContinuousAlternatingMap_valuedFormHodgeStar]
    ext v w
    simp
  rw [h, pairedWedge_valuedFormHodgeStar_apply o _ _ hkl c, hermitianFormInner_eq_sum c,
    Complex.real_smul, mul_comm]
  simp

/-- **The norm identity**: `α ∧_ev barStar_E α = |α|² vol` for a `W`-valued `k`-form `α`, where
`|α|² = ∑ᵢ ‖α cᵢ‖²` for any orthonormal basis `(cᵢ)` of `⋀ᵏ V`. -/
theorem pairedWedge_dualBarHodgeStar_self_apply (hkl : k + l = finrank ℝ V) {ι : Type*}
    [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (α : V [⋀^Fin k]→L[ℝ] W)
    (v : Fin (k + l) → V) :
    pairedWedge (ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).flip
        (ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).flip.continuous₂ α
        (o.dualBarHodgeStar hkl α) v =
      (((∑ i, ‖continuousAlternatingMapLinearEquiv ℝ V k W α (c i)‖ ^ 2) *
        o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) : ℝ) : ℂ) := by
  rw [pairedWedge_dualBarHodgeStar_apply, hermitianFormInner_self_eq_sum c, Complex.ofReal_mul]

/-- **The conjugate Hodge star is invertible**: transporting `barStar_E β` back along the Riesz
identification `♭⁻¹ : W* → W` and applying the Hodge star gives `(-1) ^ (k l) β`. -/
theorem valuedFormHodgeStar_dualBarHodgeStar (hkl : k + l = finrank ℝ V)
    (hlk : l + k = finrank ℝ V) (β : V [⋀^Fin k]→L[ℝ] W) :
    o.valuedFormHodgeStar hlk
        ((((InnerProductSpace.toDual ℂ W).symm : StrongDual ℂ W →+ W).toRealLinearMap
          (InnerProductSpace.toDual ℂ W).symm.continuous).compContinuousAlternatingMap
            (o.dualBarHodgeStar hkl β)) =
      (-1 : ℝ) ^ (k * l) • β := by
  have h : (((InnerProductSpace.toDual ℂ W).symm : StrongDual ℂ W →+ W).toRealLinearMap
      (InnerProductSpace.toDual ℂ W).symm.continuous).compContinuousAlternatingMap
        (o.dualBarHodgeStar hkl β) = o.valuedFormHodgeStar hkl β := by
    ext v
    simp [dualBarHodgeStar]
  rw [h, valuedFormHodgeStar_valuedFormHodgeStar]

/-- The conjugate Hodge star is injective. -/
theorem dualBarHodgeStar_injective (hkl : k + l = finrank ℝ V) :
    Function.Injective (o.dualBarHodgeStar (W := W) hkl) := by
  intro β γ h
  have hlk : l + k = finrank ℝ V := by omega
  have h' := o.valuedFormHodgeStar_dualBarHodgeStar hkl hlk β
  rw [h, o.valuedFormHodgeStar_dualBarHodgeStar hkl hlk γ] at h'
  have h'' := congrArg ((-1 : ℝ) ^ (k * l) • ·) h'
  simpa [smul_smul, ← mul_pow] using h''.symm

end Orientation
