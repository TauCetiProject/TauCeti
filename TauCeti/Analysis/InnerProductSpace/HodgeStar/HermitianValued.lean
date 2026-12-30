/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# The conjugate Hodge star of forms with values in a Hermitian vector space

Let `V` be an oriented finite-dimensional real inner product space of dimension `k + l`, and let
`W` be a complex inner product space, such as the fibre of a Hermitian vector bundle `E`, with dual
`W* = StrongDual ℂ W`. This file studies continuous alternating forms on `V` with values in `W`
and `W*`, the fibrewise model of differential forms with values in `E` and in `E*`. It builds on
the Hodge star `Orientation.valuedFormHodgeStar` of forms with values in a real topological vector
space and on its wedge characterization `Orientation.pairedWedge_valuedFormHodgeStar_apply`.

* `W`-valued `k`-forms carry the **Hermitian product** `h(α, β) = ∑ᵢ ⟪α cᵢ, β cᵢ⟫` for any
  orthonormal basis `(cᵢ)` of `⋀ᵏ V` (`TauCeti.hermitianValuedFormInner`), the tensor product of
  the Gram product of forms with the metric of `W`, conjugate-linear in `α`. It is conjugate
  symmetric and positive definite.
* The coefficients are moved between `W` and `W*` by the conjugate-linear Riesz map
  `♭ w = ⟪w, ·⟫`, read as a continuous real-linear map (`TauCeti.toDualRealL`), with inverse
  `TauCeti.toDualSymmRealL` when `W` is complete, and they are paired by the evaluation pairing
  `(s, φ) ↦ φ s` of `W` and `W*`, in this order (`TauCeti.dualEvalL`). The Riesz maps are defined
  in `TauCeti.Analysis.InnerProductSpace.Dual`, the evaluation pairing in
  `TauCeti.Analysis.Normed.Module.Dual.Basic`.
* The **conjugate Hodge star** `barStar_E β = ♭ ∘ ⋆β = ⋆(♭ ∘ β)` of a `W`-valued `k`-form is the
  `W*`-valued `l`-form obtained by applying `♭` to the coefficients of `⋆β`
  (`Orientation.dualBarHodgeStar`, `Orientation.dualBarHodgeStar_eq_valuedFormHodgeStar`). It is
  conjugate-linear and injective in `β`. When `W` is complete, `β` is recovered from
  `barStar_E β` up to sign: transporting back along `♭` and applying `⋆` again gives
  `(-1) ^ (k l) β`
  (`Orientation.valuedFormHodgeStar_toDualSymmRealL_compContinuousAlternatingMap_dualBarHodgeStar`).
* The **Hermitian pairing identity**: with the evaluation pairing,
  `α ∧_ev barStar_E β = h(β, α) vol` (`Orientation.pairedWedge_dualBarHodgeStar_apply`). In
  particular `α ∧_ev barStar_E α` is the real nonnegative multiple `|α|² vol` of the volume form
  (`Orientation.pairedWedge_dualBarHodgeStar_self_apply`).

For `W = ℂ` with its standard metric the Hermitian product is the Gram product
`TauCeti.complexAlternatingFormInner` of complex-valued forms
(`TauCeti.hermitianValuedFormInner_eq_complexAlternatingFormInner`). Keeping the coefficients of
the conjugate star in `ℂ` instead of its dual, the pairing identity reads
`α ∧ ⋆(conj β) = h(β, α) vol` for the multiplication of `ℂ`
(`Orientation.pairedWedge_complexFormHodgeStar_conj_apply`). On a Hermitian vector bundle
these are the fibrewise models of the conjugate star `Ω^k(E) → Ω^l(E*)` and of the identity whose
integral relates the wedge pairing of `Ω^k(E)` with `Ω^l(E*)` to the `L²` product, the pairing of
Serre duality.

## Main definitions

* `TauCeti.hermitianValuedFormInner`: the Hermitian product of forms with values in a complex
  inner product space.
* `Orientation.dualBarHodgeStar`: the conjugate Hodge star `β ↦ ♭ ∘ ⋆β` from `W`-valued forms to
  `W*`-valued forms.

## Main results

* `TauCeti.hermitianValuedFormInner_eq_sum`, `TauCeti.conj_hermitianValuedFormInner`,
  `TauCeti.hermitianValuedFormInner_self_eq_zero`: the Hermitian product in an orthonormal basis,
  its conjugate symmetry and its definiteness.
* `TauCeti.hermitianValuedFormInner_eq_complexAlternatingFormInner`: for `W = ℂ` it is the
  Hermitian Gram product of complex-valued forms.
* `Orientation.pairedWedge_dualBarHodgeStar_apply`: `α ∧_ev barStar_E β = h(β, α) vol`.
* `Orientation.pairedWedge_complexFormHodgeStar_conj_apply`: for complex-valued forms,
  `α ∧ ⋆(conj β) = h(β, α) vol`.
* `Orientation.dualBarHodgeStar_apply`,
  `Orientation.toDualSymmRealL_compContinuousAlternatingMap_dualBarHodgeStar`:
  `barStar_E β (v) = ♭ (⋆β (v))`, so `♭⁻¹ ∘ barStar_E β = ⋆β` for complete `W`.
* `Orientation.valuedFormHodgeStar_toDualSymmRealL_compContinuousAlternatingMap_dualBarHodgeStar`:
  `⋆(♭⁻¹ ∘ barStar_E β) = (-1) ^ (k l) β`.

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
(`TauCeti.hermitianValuedFormInner_eq_sum`), where `α cᵢ` is the value of the linear map on `⋀ᵏ V`
induced by `α`. It is the tensor product of the Gram product of real forms with the Hermitian
metric of `W`. -/
def hermitianValuedFormInner :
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
theorem hermitianValuedFormInner_eq_sum {ι : Type*} [Fintype ι]
    (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (α β : V [⋀^Fin k]→L[ℝ] W) :
    hermitianValuedFormInner V W k α β =
      ∑ i, ⟪continuousAlternatingMapLinearEquiv ℝ V k W α (c i),
        continuousAlternatingMapLinearEquiv ℝ V k W β (c i)⟫_ℂ := by
  rw [hermitianValuedFormInner, LinearMap.mk₂'ₛₗ_apply]
  exact sum_inner_eq_sum_inner _ c α β

/-- The Hermitian product is conjugate symmetric: `conj (h(α, β)) = h(β, α)`. -/
@[simp]
theorem conj_hermitianValuedFormInner (α β : V [⋀^Fin k]→L[ℝ] W) :
    conj (hermitianValuedFormInner V W k α β) = hermitianValuedFormInner V W k β α := by
  simp [hermitianValuedFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k V)), _root_.map_sum]

/-- The Hermitian product of a form with itself is the sum of the squared norms of its values on
an orthonormal basis of `⋀ᵏ V`, a nonnegative real number. -/
theorem hermitianValuedFormInner_self_eq_sum {ι : Type*} [Fintype ι]
    (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (α : V [⋀^Fin k]→L[ℝ] W) :
    hermitianValuedFormInner V W k α α =
      ((∑ i, ‖continuousAlternatingMapLinearEquiv ℝ V k W α (c i)‖ ^ 2 : ℝ) : ℂ) := by
  simp [hermitianValuedFormInner_eq_sum c, inner_self_eq_norm_sq_to_K]

/-- The Hermitian product is definite: `h(α, α) = 0` only for `α = 0`. -/
@[simp]
theorem hermitianValuedFormInner_self_eq_zero {α : V [⋀^Fin k]→L[ℝ] W} :
    hermitianValuedFormInner V W k α α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  rw [hermitianValuedFormInner_self_eq_sum c, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  refine (continuousAlternatingMapLinearEquiv ℝ V k W).injective (c.toBasis.ext fun i ↦ ?_)
  simpa using h i (Finset.mem_univ i)

/-- For complex-valued forms, with the standard metric of `ℂ`, the Hermitian product is the
Hermitian Gram product `TauCeti.complexAlternatingFormInner` of the complexified exterior powers. -/
theorem hermitianValuedFormInner_eq_complexAlternatingFormInner (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianValuedFormInner V ℂ k α β = complexAlternatingFormInner V k α β := by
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
      rw [hermitianValuedFormInner_eq_sum c, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply, ← c.sum_inner_mul_inner x y, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hform, hform, real_inner_comm (c i) y]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring

end TauCeti

/-! ### The conjugate Hodge star with values in the dual space -/

namespace Orientation

variable {n : ℕ} [_i : Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {k l : ℕ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The **conjugate Hodge star of `W`-valued forms**, `barStar_E β = ♭ ∘ ⋆β` for
`k + l = finrank ℝ V`: the `W*`-valued `l`-form obtained from the Hodge star of the `W`-valued
`k`-form `β` by the conjugate-linear Riesz identification `♭ w = ⟪w, ·⟫` (`TauCeti.toDualRealL`) of
the coefficients. It is conjugate-linear in `β`, and `α ∧_ev barStar_E β = h(β, α) vol`
(`Orientation.pairedWedge_dualBarHodgeStar_apply`). -/
def dualBarHodgeStar (hkl : k + l = finrank ℝ V) :
    (V [⋀^Fin k]→L[ℝ] W) →ₗ⋆[ℂ] V [⋀^Fin l]→L[ℝ] StrongDual ℂ W where
  toFun β := (toDualRealL W).compContinuousAlternatingMap (o.valuedFormHodgeStar hkl β)
  map_add' β γ := by
    ext v
    simp
  map_smul' c β := by
    ext v w
    simp [inner_smul_left]

/-- The conjugate Hodge star takes the values `barStar_E β (v) = ♭ (⋆β (v))`. -/
@[simp]
theorem dualBarHodgeStar_apply (hkl : k + l = finrank ℝ V) (β : V [⋀^Fin k]→L[ℝ] W)
    (v : Fin l → V) :
    o.dualBarHodgeStar hkl β v = toDualRealL W (o.valuedFormHodgeStar hkl β v) := by
  simp [dualBarHodgeStar]

/-- The conjugate Hodge star evaluates as `barStar_E β (v) (w) = ⟪⋆β (v), w⟫`. -/
theorem dualBarHodgeStar_apply_apply (hkl : k + l = finrank ℝ V) (β : V [⋀^Fin k]→L[ℝ] W)
    (v : Fin l → V) (w : W) :
    o.dualBarHodgeStar hkl β v w = ⟪o.valuedFormHodgeStar hkl β v, w⟫_ℂ := by
  rw [dualBarHodgeStar_apply, toDualRealL_apply_apply]

/-- For complete `W`, transporting the conjugate Hodge star back along the inverse `♭⁻¹` of the
Riesz identification (`TauCeti.toDualSymmRealL`) gives the Hodge star: `♭⁻¹ ∘ barStar_E β = ⋆β`. -/
@[simp]
theorem toDualSymmRealL_compContinuousAlternatingMap_dualBarHodgeStar [CompleteSpace W]
    (hkl : k + l = finrank ℝ V) (β : V [⋀^Fin k]→L[ℝ] W) :
    (toDualSymmRealL W).compContinuousAlternatingMap (o.dualBarHodgeStar hkl β) =
      o.valuedFormHodgeStar hkl β := by
  ext v
  simp

/-- The conjugate Hodge star is the Hodge star of the `W*`-valued form `♭ ∘ β`:
`barStar_E β = ⋆(♭ ∘ β)`. -/
theorem dualBarHodgeStar_eq_valuedFormHodgeStar (hkl : k + l = finrank ℝ V)
    (β : V [⋀^Fin k]→L[ℝ] W) :
    o.dualBarHodgeStar hkl β =
      o.valuedFormHodgeStar hkl ((toDualRealL W).compContinuousAlternatingMap β) := by
  rw [valuedFormHodgeStar_compContinuousAlternatingMap]
  ext v w
  simp

/-- **The Hermitian pairing identity**: with the evaluation pairing `(s, φ) ↦ φ s` of `W` and `W*`
(`TauCeti.dualEvalL`), `α ∧_ev barStar_E β = h(β, α) vol` for `W`-valued `k`-forms `α` and `β`,
where `h` is the Hermitian product `TauCeti.hermitianValuedFormInner` and `vol` is the volume form
of the orientation read in degree `k + l = finrank ℝ V`. -/
theorem pairedWedge_dualBarHodgeStar_apply (hkl : k + l = finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] W) (v : Fin (k + l) → V) :
    pairedWedge (dualEvalL W) (dualEvalL W).continuous₂ α (o.dualBarHodgeStar hkl β) v =
      hermitianValuedFormInner V W k β α *
        o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  rw [dualBarHodgeStar_eq_valuedFormHodgeStar, pairedWedge_valuedFormHodgeStar_apply o _ _ hkl c,
    hermitianValuedFormInner_eq_sum c, Complex.real_smul, mul_comm]
  simp

/-- **The norm identity**: `α ∧_ev barStar_E α = |α|² vol` for a `W`-valued `k`-form `α`, where
`|α|² = ∑ᵢ ‖α cᵢ‖²` for any orthonormal basis `(cᵢ)` of `⋀ᵏ V`. -/
theorem pairedWedge_dualBarHodgeStar_self_apply (hkl : k + l = finrank ℝ V) {ι : Type*}
    [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k V)) (α : V [⋀^Fin k]→L[ℝ] W)
    (v : Fin (k + l) → V) :
    pairedWedge (dualEvalL W) (dualEvalL W).continuous₂ α (o.dualBarHodgeStar hkl α) v =
      (((∑ i, ‖continuousAlternatingMapLinearEquiv ℝ V k W α (c i)‖ ^ 2) *
        o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) : ℝ) : ℂ) := by
  rw [pairedWedge_dualBarHodgeStar_apply, hermitianValuedFormInner_self_eq_sum c,
    Complex.ofReal_mul]

/-- **The Hermitian pairing identity for complex-valued forms**: for complex-valued `k`-forms `α`
and `β`, the wedge `α ∧ ⋆(conj β)` for the multiplication of `ℂ` is `h(β, α) vol`, where `h` is
the Hermitian Gram product `TauCeti.complexAlternatingFormInner` and `vol` is the volume form of
the orientation, read in degree `k + l = finrank ℝ V`. This is the case `W = ℂ` of
`Orientation.pairedWedge_dualBarHodgeStar_apply`, with the coefficients of the conjugate star
kept in `ℂ` rather than moved to its dual. -/
theorem pairedWedge_complexFormHodgeStar_conj_apply (hkl : k + l = finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + l) → V) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂ α
        (o.complexFormHodgeStar hkl
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap β)) v =
      complexAlternatingFormInner V k β α *
        o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k V)
  rw [← valuedFormHodgeStar_eq_complexFormHodgeStar,
    pairedWedge_valuedFormHodgeStar_apply o _ _ hkl c,
    ← hermitianValuedFormInner_eq_complexAlternatingFormInner, hermitianValuedFormInner_eq_sum c,
    Complex.real_smul, mul_comm]
  simp_rw [Finset.sum_mul]
  -- Termwise, `α cᵢ * conj (β cᵢ) = ⟪β cᵢ, α cᵢ⟫`.
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [continuousAlternatingMapLinearEquiv_compContinuousAlternatingMap, LinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', RCLike.inner_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, Complex.conjCLE_apply]

/-- **`β` is recovered from its conjugate Hodge star up to sign**: for complete `W`, transporting
`barStar_E β` back along the inverse `♭⁻¹ : W* → W` of the Riesz identification
(`TauCeti.toDualSymmRealL`) and applying the Hodge star gives `(-1) ^ (k l) β`. -/
theorem valuedFormHodgeStar_toDualSymmRealL_compContinuousAlternatingMap_dualBarHodgeStar
    [CompleteSpace W] (hkl : k + l = finrank ℝ V) (hlk : l + k = finrank ℝ V)
    (β : V [⋀^Fin k]→L[ℝ] W) :
    o.valuedFormHodgeStar hlk
        ((toDualSymmRealL W).compContinuousAlternatingMap (o.dualBarHodgeStar hkl β)) =
      (-1 : ℝ) ^ (k * l) • β := by
  rw [toDualSymmRealL_compContinuousAlternatingMap_dualBarHodgeStar,
    valuedFormHodgeStar_valuedFormHodgeStar]

/-- The conjugate Hodge star is injective. -/
theorem dualBarHodgeStar_injective (hkl : k + l = finrank ℝ V) :
    Function.Injective (o.dualBarHodgeStar (W := W) hkl) := by
  intro β γ h
  refine (o.valuedFormHodgeStar hkl).injective (ext fun v ↦ toDualRealL_injective ?_)
  ext w
  exact congr($h v w)

end Orientation
