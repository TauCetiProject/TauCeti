/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange

/-!
# Exponential gauge transformations for the special linear Lie algebra

Let `R` be a commutative `ℚ`-algebra and let `(B, δ)` be a commutative differential `R`-algebra. The
extension of scalars `B ⊗ sl n R` is the Lie algebra of trace-zero matrices over `B`
(`LieAlgebra.SpecialLinear.baseChangeEquiv`). This file shows that, for an element `x` with a
nilpotent matrix, the gauge transformation `LieDerivation.expGauge` by the exponential of `x` is the
gauge action `Derivation.matrixGauge` of the exponential of that matrix.

## Main results

* `Derivation.coe_baseChangeEquiv_expGauge`: the exponential gauge transformations of
  `B ⊗ sl n R` in terms of matrices.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix TauCeti
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Derivation

variable {R B n : Type*} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra R B]
  (δ : Derivation R B B) [Fintype n] [DecidableEq n]

/-- **Gauge transformations in matrices.** If the matrix of `x ∈ B ⊗ sl n R` is nilpotent, the
matrix of the gauge transform of `δ + a` by the exponential of `x` is the gauge transform of the
matrix of `a` by the exponential of the matrix of `x`. -/
theorem coe_baseChangeEquiv_expGauge [Algebra ℚ B] {x : B ⊗[R] sl n R}
    (hx : IsNilpotent (baseChangeEquiv R B n x).val) (a : B ⊗[R] sl n R) :
    (baseChangeEquiv R B n ((Lie.Derivation.ofDerivation _ δ).expGauge x a)).val =
      δ.matrixGauge (nilpotentExpUnit hx) (baseChangeEquiv R B n a).val := by
  let g : B ⊗[R] sl n R →ₗ⁅R⁆ Matrix n n B :=
    (sl n B).incl.restrictScalars R |>.comp
      ((baseChangeEquiv R B n).toLieHom.restrictScalars R)
  have hg (y : B ⊗[R] sl n R) : g y = (baseChangeEquiv R B n y).val := by simp [g]
  have hinj : Function.Injective g := fun y z h ↦
    (baseChangeEquiv R B n).injective (Subtype.ext (by rwa [hg, hg] at h))
  have hgx : IsNilpotent (ad R (Matrix n n B) (g x)) :=
    ad_nilpotent_of_nilpotent ((hg x).symm ▸ hx)
  have hD : δ.matrixLieDerivation n (g x) = g (Lie.Derivation.ofDerivation _ δ x) := by
    rw [hg, hg, Lie.Derivation.ofDerivation_apply, coe_baseChangeEquiv_rTensor,
      matrixLieDerivation_apply, coeFn_coe]
  rw [δ.matrixGauge_nilpotentExpUnit hx, ← hg, ← hg, ← hg]
  exact g.map_expGauge hD (g.isNilpotent_ad_of_injective hinj hgx) hgx a

end Derivation
