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

Multiplying the norm of the second endpoint of a couple `C` by `‖c‖`, for a unit `c`, gives the
couple `C.smulSnd c` (`TauCeti.CompatibleCouple.smulSnd`). The isomorphism
`TauCeti.CompatibleCouple.ComplexMethodSpace.smulSndEquiv` of the complex interpolation spaces of
the two couples is induced by the identity of `X₀` and by multiplication by `c` on `X₁`. It
fixes every element of the common ambient space
(`TauCeti.CompatibleCouple.ComplexMethodSpace.sumSpaceEmbed_toSum_smulSndEquiv`), and multiplies
the interpolation norm by `‖c‖ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_smulSndEquiv`), by the formula for endpoint
isomorphisms that rescale norms
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_mapEquiv_eq_mul`).

For the couple `(X, X)`, whose interpolation norm is the norm of `X`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl`), rescaling the second endpoint norm by
`‖c‖` therefore gives the interpolation norm `‖c‖ ^ θ ‖z‖`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl_smulSnd`). Doubling the second endpoint
norm of `(ℂ, ℂ)` gives `2 ^ θ |z|`, not `2 ^ (1 - θ) |z|`: the weight of the second endpoint
is `θ`.

## Main results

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
