/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.RationalSection
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic

/-!
# Top forms with anticanonical pole divisor

On an integral scheme smooth of relative dimension `n` over an affine base, an effective
anticanonical divisor `D` gives a nonzero rational top form with divisor `-D`. The top form
is a generic germ of the sheaf of top differentials. If `a` is a local equation of `D`,
the form is a regular frame divided by `a`, including when the divisor has multiplicities.

This specializes the Cartier-denominator construction in
[QPainleve, Modules/Differentials/Divisor.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Divisor.lean)
(Apache-2.0).
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass differentialForms
  isInvertible_differentialForms)
open TauCeti.AlgebraicGeometry.Scheme (genericPoint_mem)

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

universe u

variable {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData}

/-- An effective anticanonical divisor on a smooth integral scheme determines a nonzero
rational top form with precisely that pole divisor. On an affine open where the divisor has
equation `a`, multiplying the form by `a` yields a regular frame of the top differential
sheaf. The existence statement leaves the normalization of the form free. -/
theorem exists_rationalTopForm (hI : I.IsEffectiveCartier) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
    (hK : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk (⟨differentialForms R (X ↘ Spec (.of R)) n,
        isInvertible_differentialForms R X n⟩ : InvertibleSheaf X)) :
    let K := differentialForms R (X ↘ Spec (.of R)) n
    ∃ ω : K.presheaf.stalk (genericPoint X), ω ≠ 0 ∧
      ∀ (U : X.affineOpens) [Nonempty U.val] {a : Γ(X, U)}, a ≠ 0 →
        I.ideal U = Ideal.span {a} →
        ∃ s : Γ(K, U), (Function.Bijective fun r : Γ(X, U) ↦ r • s) ∧
          ω = (X.germToFunctionField U.val a)⁻¹ •
            K.presheaf.germ U.val (genericPoint X) (genericPoint_mem U.val) s := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hK
  rw [hI.toInvertibleSheaf_obj] at e
  exact ⟨hI.rationalSection e, hI.rationalSection_ne_zero e,
    fun U _ _ ha hIa ↦ hI.exists_generator_rationalSection_eq_inv_smul_germ e U ha hIa⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
