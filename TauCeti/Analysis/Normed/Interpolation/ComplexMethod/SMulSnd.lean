/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Rescaling the endpoint norms of a complex interpolation couple

The complex method is an exact interpolation functor of exponent `θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_map_le`). Consequently, if isomorphisms `e₀`,
`e₁` of the endpoints multiply norms by constants `a, b`, the induced isomorphism of the
complex interpolation spaces multiplies norms by exactly `a ^ (1 - θ) * b ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_mapEquiv_eq_mul`): exactness gives the upper
bound for the isomorphism and, applied to its inverse, the lower bound. The case `a = b = 1` is
`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_mapEquiv`.

Applied to the identity of `X₀` and to multiplication by a unit `c` on `X₁`, this compares a couple
`C` with the couple `C.smulSnd c`, whose second endpoint norm is multiplied by `‖c‖`
(`TauCeti.CompatibleCouple.smulSnd`). The isomorphism
`TauCeti.CompatibleCouple.ComplexMethodSpace.smulSndEquiv` of their complex interpolation spaces
fixes every element of the common ambient space
(`TauCeti.CompatibleCouple.ComplexMethodSpace.sumSpaceEmbed_toSum_smulSndEquiv`), and multiplies
the interpolation norm by `‖c‖ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_smulSndEquiv`).

For the couple `(X, X)`, whose interpolation norm is the norm of `X`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl`), rescaling the second endpoint norm by
`‖c‖` therefore gives the interpolation norm `‖c‖ ^ θ ‖z‖`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl_smulSnd`). Doubling the second endpoint
norm of `(ℂ, ℂ)` gives `2 ^ θ |z|`, not `2 ^ (1 - θ) |z|`: the weight of the second endpoint
is `θ`.

## Main results

* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_mapEquiv_eq_mul`: endpoint isomorphisms
  multiplying norms by `a` and `b` induce an isomorphism multiplying norms by `a ^ (1 - θ) * b ^ θ`.
* `TauCeti.CompatibleCouple.ComplexMethodSpace.smulSndEquiv`: the isomorphism
  `[X₀, X₁]_θ ≃ [X₀, c X₁]_θ`, with `norm_smulSndEquiv` and
  `sumSpaceEmbed_toSum_smulSndEquiv`.
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl_smulSnd`: the interpolation norm of the
  couple `(X, X)` with second endpoint norm multiplied by `‖c‖` is `‖c‖ ^ θ` times the norm of
  `X`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 (Theorem 4.1.2: the complex method is exact of exponent `θ`).
-/

public noncomputable section

open Set

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]

namespace ComplexMethodSpace

section Equiv

variable {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [T1Space W] {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W} {θ : ℝ}
  {e₀ : X₀ ≃L[ℂ] Y₀} {e₁ : X₁ ≃L[ℂ] Y₁}
  {h : ∀ x : C.inter, D.fstToSum (e₀ (C.interFst x)) = D.sndToSum (e₁ (C.interSnd x))}
  {hsymm : ∀ y : D.inter,
    C.fstToSum (e₀.symm (D.interFst y)) = C.sndToSum (e₁.symm (D.interSnd y))}

/-- **Endpoint isomorphisms that rescale norms.** If the endpoint isomorphisms satisfy
`‖e₀ x‖ = a ‖x‖` and `‖e₁ x‖ = b ‖x‖`, the induced isomorphism of complex
interpolation spaces satisfies `‖e u‖_θ = a ^ (1 - θ) * b ^ θ * ‖u‖_θ`. -/
theorem norm_mapEquiv_eq_mul {a b : ℝ} (h₀ : ∀ x, ‖e₀ x‖ = a * ‖x‖)
    (h₁ : ∀ x, ‖e₁ x‖ = b * ‖x‖) (u : C.ComplexMethodSpace θ) :
    ‖mapEquiv θ e₀ e₁ h hsymm u‖ = a ^ (1 - θ) * b ^ θ * ‖u‖ := by
  obtain rfl | hu := eq_or_ne u 0
  · simp
  -- as `u ≠ 0`, both endpoint spaces are nonzero, so the norm identities force `a, b > 0`
  obtain ⟨_, _⟩ := nontrivial_of_ne_zero hu
  have ha : 0 < a := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X₀)
    refine pos_of_mul_pos_left ?_ (norm_nonneg x)
    rw [← h₀]
    exact norm_pos_iff.2 ((map_ne_zero_iff e₀ e₀.injective).2 hx)
  have hb : 0 < b := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X₁)
    refine pos_of_mul_pos_left ?_ (norm_nonneg x)
    rw [← h₁]
    exact norm_pos_iff.2 ((map_ne_zero_iff e₁ e₁.injective).2 hx)
  have hsymm₀ (y : Y₀) : ‖e₀.symm y‖ = a⁻¹ * ‖y‖ := by
    rw [eq_inv_mul_iff_mul_eq₀ ha.ne', ← h₀, ContinuousLinearEquiv.apply_symm_apply]
  have hsymm₁ (y : Y₁) : ‖e₁.symm y‖ = b⁻¹ * ‖y‖ := by
    rw [eq_inv_mul_iff_mul_eq₀ hb.ne', ← h₁, ContinuousLinearEquiv.apply_symm_apply]
  have hup := norm_map_le (e₀ : X₀ →L[ℂ] Y₀) (e₁ : X₁ →L[ℂ] Y₁) h
    (fun x => (h₀ x).le) (fun x => (h₁ x).le) u
  rw [← mapEquiv_apply (hsymm := hsymm)] at hup
  refine le_antisymm hup ?_
  -- Exactness for the inverse isomorphism bounds `‖u‖_θ` by the norm of its image.
  have hle := norm_map_le (e₀.symm : Y₀ →L[ℂ] X₀) (e₁.symm : Y₁ →L[ℂ] X₁) hsymm
    (fun y => (hsymm₀ y).le)
    (fun y => (hsymm₁ y).le) (mapEquiv θ e₀ e₁ h hsymm u)
  rw [← mapEquiv_symm_apply (h := h), ContinuousLinearEquiv.symm_apply_apply,
    Real.inv_rpow ha.le, Real.inv_rpow hb.le] at hle
  have hpos : 0 < a ^ (1 - θ) * b ^ θ := by positivity
  rw [← le_div_iff₀' hpos]
  convert hle using 1
  field_simp

end Equiv

section SMulSnd

variable (C : CompatibleCouple ℂ X₀ X₁ V) (c : ℂˣ)

omit [T1Space V] in
private theorem smulSnd_compat (x : C.inter) :
    (C.smulSnd c).fstToSum (ContinuousLinearEquiv.refl ℂ X₀ (C.interFst x)) =
      (C.smulSnd c).sndToSum ((ContinuousLinearEquiv.smulLeft c : X₁ ≃L[ℂ] X₁) (C.interSnd x)) :=
  (C.smulSnd c).sumSpace_ext (by simpa using C.embed₀_interFst x)

omit [T1Space V] in
private theorem smulSnd_compat_symm (y : (C.smulSnd c).inter) :
    C.fstToSum ((ContinuousLinearEquiv.refl ℂ X₀).symm ((C.smulSnd c).interFst y)) =
      C.sndToSum
        ((ContinuousLinearEquiv.smulLeft c : X₁ ≃L[ℂ] X₁).symm ((C.smulSnd c).interSnd y)) :=
  C.sumSpace_ext (by simpa using (C.smulSnd c).embed₀_interFst y)

variable (θ : ℝ)

/-- The isomorphism `[X₀, X₁]_θ ≃L[ℂ] [X₀, c X₁]_θ` of the complex interpolation spaces of a
couple `C` and of the couple `C.smulSnd c`, whose second endpoint norm is multiplied by `‖c‖`. It
is induced by the identity of `X₀` and multiplication by `c` on `X₁`, so it fixes the element of
the ambient space (`sumSpaceEmbed_toSum_smulSndEquiv`), and it multiplies the interpolation norm by
`‖c‖ ^ θ` (`norm_smulSndEquiv`). -/
def smulSndEquiv : C.ComplexMethodSpace θ ≃L[ℂ] (C.smulSnd c).ComplexMethodSpace θ :=
  mapEquiv θ (.refl ℂ X₀) (.smulLeft c) (smulSnd_compat C c) (smulSnd_compat_symm C c)

variable {θ}

/-- The isomorphism `smulSndEquiv` fixes the element of the common ambient space. -/
@[simp]
theorem sumSpaceEmbed_toSum_smulSndEquiv (u : C.ComplexMethodSpace θ) :
    (C.smulSnd c).sumSpaceEmbed (toSum (smulSndEquiv C c θ u)) = C.sumSpaceEmbed (toSum u) := by
  rw [smulSndEquiv, toSum_mapEquiv]
  obtain ⟨x₀, x₁, hx⟩ := C.exists_fstToSum_add_sndToSum_eq (toSum u)
  rw [← hx]
  simp

/-- The inverse of `smulSndEquiv` fixes the element of the common ambient space. -/
@[simp]
theorem sumSpaceEmbed_toSum_smulSndEquiv_symm (v : (C.smulSnd c).ComplexMethodSpace θ) :
    C.sumSpaceEmbed (toSum ((smulSndEquiv C c θ).symm v)) =
      (C.smulSnd c).sumSpaceEmbed (toSum v) := by
  conv_rhs => rw [← (smulSndEquiv C c θ).apply_symm_apply v]
  rw [sumSpaceEmbed_toSum_smulSndEquiv]

/-- **Rescaling the second endpoint norm.** Multiplying the norm of the second endpoint by `‖c‖`
multiplies the interpolation norm of exponent `θ` by `‖c‖ ^ θ`. -/
theorem norm_smulSndEquiv (u : C.ComplexMethodSpace θ) :
    ‖smulSndEquiv C c θ u‖ = ‖(c : ℂ)‖ ^ θ * ‖u‖ := by
  rw [smulSndEquiv]
  simpa using norm_mapEquiv_eq_mul (h := smulSnd_compat C c) (hsymm := smulSnd_compat_symm C c)
    (a := 1) (b := ‖(c : ℂ)‖) (fun x => by simp)
    (fun x => by simp [Units.smul_def, norm_smul]) u

/-- **The diagonal couple with a rescaled second endpoint.** For the couple `(X, X)` with the norm
of the second endpoint multiplied by `‖c‖`, the interpolation norm of exponent `θ` of an element
`z` of `X` is `‖c‖ ^ θ * ‖z‖`. For instance, doubling the second endpoint norm of `(ℂ, ℂ)` gives
`2 ^ θ |z|`. -/
theorem norm_refl_smulSnd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ((refl ℂ X).smulSnd c).ComplexMethodSpace θ) :
    ‖u‖ = ‖(c : ℂ)‖ ^ θ * ‖((refl ℂ X).smulSnd c).sumSpaceEmbed (toSum u)‖ := by
  obtain ⟨v, rfl⟩ := (smulSndEquiv (refl ℂ X) c θ).surjective u
  rw [norm_smulSndEquiv, sumSpaceEmbed_toSum_smulSndEquiv, norm_refl_sumSpaceEmbed, norm_refl]

end SMulSnd

end ComplexMethodSpace

end TauCeti.CompatibleCouple
