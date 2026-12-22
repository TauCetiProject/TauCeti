/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic

/-!
# Polarized period maps give signed frames

Let `D` be PEL data of rank `n` for a CM field `E` with CM type `Φ`, base embedding `φ₀` and
element `ξ`, so that `φ(ξ) = i t_φ` with `t_φ > 0` for every `φ ∈ Φ`. Let `x = (β, Q, B)` be a
polarized period map for `(g, ℓ)` (`TauCeti.PolarizedPeriodMap`), with stored matrix `β`, so that
the Riemann form `E` of `B` is `E (Q y, Q z) = Tr_{E/ℚ} (ξ zᴴ β y)` on `Eⁿ`.

As `Eⁿ` spans `(E ⊗ ℝ)ⁿ`, in the coordinates `Φ → n → ℂ` the Riemann form is the real bilinear
extension `E (Q w, Q w') = Σ_{φ ∈ Φ} 2 Re (φ(ξ) w'_φᴴ φ(β) w_φ)` of the trace form. The period map
carries the period structure (`i ℓ` in the coordinate `φ₀`, `i` in the others) to multiplication
by `i`. So for the vectors `w`, `w'` with values `v`, `v'` in one coordinate `φ` and `0` elsewhere,
`E (i Q w, Q w') = 2 t_φ Re (v'ᴴ φ(-β) ℓ_φ v)`, where `ℓ_φ = ℓ` for `φ = φ₀` and `ℓ_φ = 1`
otherwise. As the real part of `B` is symmetric, `(u, u') ↦ E (i u, u')` is symmetric
(`ContinuousLinearMap.riemannForm_I_smul_comm`); at `v` and `i v` this makes `vᴴ φ(-β) ℓ_φ v`
real, and the positivity of the Riemann form makes it positive for `v ≠ 0`, so `φ(-β) ℓ_φ` is
positive definite (`Matrix.posDef_iff_dotProduct_mulVec_of_complex`). Hence `(g, ℓ)` is a signed
frame (`TauCeti.IsSignedFrame`), and `-β` is a matrix for it: `-β` is the matrix `β_Y` of the
Riemann form `E_B = -E`, as `ContinuousLinearMap.riemannForm` is the negative of `E_B`. No
condition on `ℓ` is needed beyond the existence of the period map.

## Main results

* `TauCeti.PolarizedPeriodMap.riemannForm_periodMap_eq_finsum`: the Riemann form of `B` in the
  coordinates of `Φ`, `E (Q w, Q w') = Σ_{φ ∈ Φ} 2 Re (φ(ξ) w'_φᴴ φ(β) w_φ)`.
* `TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix_mul_of_periodStructure`: if the period
  structure acts on the coordinate `φ` as `v ↦ i K v`, then `φ(-β) K` is positive definite.
* `TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix_mul`: `φ₀(-β) ℓ` is positive definite.
* `TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix`: `φ(-β)` is positive definite for
  `φ ≠ φ₀`.
* `TauCeti.PolarizedPeriodMap.isSignedFrame`: `(g, ℓ)` is a signed frame.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  §2.1 (hermitian forms `H` and the alternating forms `E = Im H` with `E (i u, i v) = E (u, v)`,
  related by `H (u, v) = E (i u, v) + i E (u, v)`).
-/

public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- **The Riemann form in the coordinates of `Φ`**: through the period map, the Riemann form of
`B` is `E (Q w, Q w') = Σ_{φ ∈ Φ} 2 Re (φ(ξ) w'_φᴴ φ(β) w_φ)`, the real bilinear extension of the
trace form `Tr_{E/ℚ} (ξ zᴴ β y)` on `Eⁿ`. -/
theorem riemannForm_periodMap_eq_finsum (w w' : Φ → n → ℂ) :
    x.form.riemannForm (x.periodMap w) (x.periodMap w') =
      ∑ᶠ φ : Φ, 2 * ((φ : E →+* ℂ) D.xi * (star (w' φ) ⬝ᵥ x.formMatrix.map φ *ᵥ w φ)).re := by
  have := Fintype.ofFinite Φ
  simp only [finsum_eq_sum_of_fintype]
  let F : LinearMap.BilinForm ℝ (Φ → n → ℂ) := LinearMap.mk₂ ℝ
    (fun w w' ↦ ∑ φ : Φ, 2 * ((φ : E →+* ℂ) D.xi * (star (w' φ) ⬝ᵥ x.formMatrix.map φ *ᵥ w φ)).re)
    (fun _ _ _ ↦ by simp [Matrix.mulVec_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Matrix.mulVec_smul, Finset.mul_sum, mul_left_comm])
    (fun _ _ _ ↦ by simp [add_dotProduct, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])
  have h : x.form.riemannForm.compl₁₂ x.periodMap.toLinearMap x.periodMap.toLinearMap = F := by
    refine LinearMap.ext_on (CMType.span_range_vecEmbedding Φ) ?_
    rintro _ ⟨y, rfl⟩
    refine LinearMap.ext_on (CMType.span_range_vecEmbedding Φ) ?_
    rintro _ ⟨z, rfl⟩
    simp only [F, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearMap.mk₂_apply,
      x.riemannForm_periodMap_vecEmbedding, ← eq_ratCast (algebraMap ℚ ℝ),
      CMType.algebraMap_trace_eq_two_mul_re_typeTrace Φ, CMType.typeTrace_apply]
    rw [← finsum_set_coe_eq_finsum_mem]
    simp only [← SetLike.coe_sort_coe]
    rw [finsum_eq_sum_of_fintype, re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hy : Φ.vecEmbedding y φ = (φ : E →+* ℂ) ∘ y := funext (CMType.vecEmbedding_apply y φ)
    have hz : star (Φ.vecEmbedding z φ) = (φ : E →+* ℂ) ∘ star z := funext fun i ↦ by simp
    rw [hy, hz, map_mul, RingHom.map_dotProduct, show (φ : E →+* ℂ) ∘ (x.formMatrix *ᵥ y) =
      x.formMatrix.map φ *ᵥ (φ : E →+* ℂ) ∘ y from funext (RingHom.map_mulVec _ _ _)]
  exact LinearMap.congr_fun₂ h w w'

/-- On the vectors with values `v`, `v'` in one coordinate `φ` and `0` elsewhere, the Riemann form
of `B` is `E (Q w, Q w') = 2 Re (φ(ξ) v'ᴴ φ(β) v)`. -/
theorem riemannForm_periodMap_single [DecidableEq Φ] (φ : Φ) (v v' : n → ℂ) :
    x.form.riemannForm (x.periodMap (Pi.single φ v)) (x.periodMap (Pi.single φ v')) =
      2 * ((φ : E →+* ℂ) D.xi * (star v' ⬝ᵥ x.formMatrix.map φ *ᵥ v)).re := by
  rw [riemannForm_periodMap_eq_finsum, finsum_eq_single _ φ fun ψ hψ ↦ by simp [hψ]]
  simp

/-- **Positivity in one coordinate**: if the period structure acts on the vectors supported in the
coordinate `φ` as `v ↦ i K v`, then `φ(-β) K` is positive definite. This is the case `K = ℓ` at
`φ = φ₀` and `K = 1` at `φ ≠ φ₀`. -/
theorem posDef_map_neg_formMatrix_mul_of_periodStructure [DecidableEq Φ] (φ : Φ)
    {K : Matrix n n ℂ}
    (hK : ∀ v, Φ.periodStructure φ₀ ℓ (Pi.single φ v) = Pi.single φ (I • K *ᵥ v)) :
    ((-x.formMatrix).map (φ : E →+* ℂ) * K).PosDef := by
  set A := (-x.formMatrix).map (φ : E →+* ℂ) * K with hAdef
  set t := ((φ : E →+* ℂ) D.xi).im
  have ht : 0 < t := D.im_xi_pos φ
  have hξ : (φ : E →+* ℂ) D.xi = t * I := Complex.ext (by simp [D.re_xi φ]) (by simp [t])
  have hA' : A = -(x.formMatrix.map (φ : E →+* ℂ) * K) := by
    rw [hAdef, Matrix.map_neg _ (map_neg _), Matrix.neg_mul]
  -- `E (i Q w, Q w') = 2 t Re (v'ᴴ A v)` for `w`, `w'` with values `v`, `v'` in the coordinate `φ`
  have key (v v' : n → ℂ) : x.form.riemannForm (I • x.periodMap (Pi.single φ v))
      (x.periodMap (Pi.single φ v')) = 2 * t * (star v' ⬝ᵥ A *ᵥ v).re := by
    rw [← x.isPeriodMap.map_periodStructure, hK, riemannForm_periodMap_single, hξ, hA']
    simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, mul_re, mul_im, neg_re, ofReal_re, ofReal_im, I_re, I_im]
    ring
  -- `E (i u, u') = E (i u', u)` makes `Re (v'ᴴ A v)` symmetric in `v` and `v'`
  have hsymm (v v' : n → ℂ) : (star v' ⬝ᵥ A *ᵥ v).re = (star v ⬝ᵥ A *ᵥ v').re := by
    have h := x.form.riemannForm_I_smul_comm x.re_form_comm (x.periodMap (Pi.single φ v))
      (x.periodMap (Pi.single φ v'))
    rw [key, key] at h
    exact mul_left_cancel₀ (by positivity) h
  refine posDef_iff_dotProduct_mulVec_of_complex.2 fun v hv ↦ Complex.pos_iff.2 ⟨?_, ?_⟩
  · have h := ContinuousLinearMap.hasPositiveRiemannForm_iff.1 x.hasPositiveRiemannForm
      (x.periodMap (Pi.single φ v)) (x.periodMap.map_ne_zero_iff.2 (by simpa using hv))
    rw [key] at h
    exact pos_of_mul_pos_right h (by positivity)
  · -- `Re ((i v)ᴴ A v) = Re (vᴴ A (i v))` says `Im (vᴴ A v) = -Im (vᴴ A v)`
    have h := hsymm v (I • v)
    simp [Matrix.mulVec_smul, star_smul] at h
    linarith

/-- At the base embedding, `φ₀(-β) ℓ` is positive definite. -/
theorem posDef_map_neg_formMatrix_mul : ((-x.formMatrix).map (φ₀ : E →+* ℂ) * ℓ).PosDef := by
  classical
  refine x.posDef_map_neg_formMatrix_mul_of_periodStructure φ₀ fun v ↦ ?_
  ext ψ i
  by_cases hψ : ψ = φ₀
  · subst hψ
    simp
  · simp [hψ, CMType.periodStructure_apply_of_ne _ _ hψ]

/-- Away from the base embedding, `φ(-β)` is positive definite. -/
theorem posDef_map_neg_formMatrix {φ : Φ} (hφ : φ ≠ φ₀) :
    ((-x.formMatrix).map (φ : E →+* ℂ)).PosDef := by
  classical
  refine Matrix.mul_one ((-x.formMatrix).map (φ : E →+* ℂ)) ▸
    x.posDef_map_neg_formMatrix_mul_of_periodStructure φ fun v ↦ ?_
  ext ψ i
  by_cases hψ : ψ = φ₀
  · subst hψ
    simp [hφ.symm]
  · by_cases h : ψ = φ
    · subst h
      simp [CMType.periodStructure_apply_of_ne _ _ hψ]
    · simp [h, CMType.periodStructure_apply_of_ne _ _ hψ]

include x in
/-- **A polarized period map gives a signed frame**: `(g, ℓ)` is a signed frame, and the negative
`-β` of the stored matrix, which is `β_Y` in the sign convention `E_B = -E`, is a matrix for it
(`TauCeti.IsFrameFor.neg`, `TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix_mul` and
`TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix`). -/
theorem isSignedFrame : IsSignedFrame Φ φ₀ g ℓ :=
  isSignedFrame_iff.2 ⟨-x.formMatrix, x.isFrameFor.neg, x.posDef_map_neg_formMatrix_mul,
    fun _ hφ ↦ x.posDef_map_neg_formMatrix hφ⟩

end TauCeti.PolarizedPeriodMap
