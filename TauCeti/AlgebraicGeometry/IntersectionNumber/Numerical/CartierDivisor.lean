/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-!
# Numerical intersection numbers and effective Cartier divisors

Let `D = V(I)` be an effective Cartier divisor on a proper scheme `X` over a field, so that
`𝒪_X(D)` is the inverse of the class of `I`. Restricting to `D` computes intersection numbers with
`𝒪_X(D)`: if `D` has dimension at most `|ι|`, then
`(𝒪_X(D) · ∏_{i ∈ ι} aᵢ)_X = (∏_{i ∈ ι} aᵢ|_D)_D`.

## Main declarations

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData`:

* `IsEffectiveCartier.eulerIntersectionNumber_option_eq_pullback`: the restriction
  formula for the intersection number with `𝒪_X(D)`.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU).
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] {I : X.IdealSheafData}

/-- **The restriction formula for an effective Cartier divisor.** Let `D = V(I)` be an effective
Cartier divisor of dimension at most `|ι|` on a proper scheme over a field. The numerical
intersection number of `𝒪_X(D)`, the inverse of the class of `I`, with a family `a` indexed by `ι`
is the numerical intersection number of the restrictions of `a` to `D`. -/
@[stacks 0BEU]
theorem eulerIntersectionNumber_option_eq_pullback {ι : Type*} [Fintype ι]
    (hI : I.IsEffectiveCartier)
    (hD : topologicalKrullDim I.subscheme ≤ Fintype.card ι) (a : ι → LineBundleClass X) :
    LineBundleClass.eulerIntersectionNumber k
        (fun o : Option ι ↦ o.elim (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a) =
      LineBundleClass.eulerIntersectionNumber k
        fun i ↦ LineBundleClass.pullback I.subschemeι (a i) := by
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [over_eq_subschemeι_comp]; infer_instance
  let d := LineBundleClass.pullback I.subschemeι (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  let χD := twistedEulerChar k (InvertibleSheaf.trivial I.subscheme).obj
  have hχ (g : LineBundleClass X) :
      twistedEulerChar k (InvertibleSheaf.trivial X).obj
          ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ * g) -
        twistedEulerChar k (InvertibleSheaf.trivial X).obj g =
      χD (d * LineBundleClass.pullback I.subschemeι g) := by
    simp only [χD, d]
    rw [← LineBundleClass.pullback_mul, ← hI.twistedEulerChar_sub_twistedEulerChar_mk_mul k,
      mul_inv_cancel_left]
  -- One more variable `𝒪_X(D)` in the mixed difference vanishes on `D`.
  have hzero := LineBundleClass.eulerIntersectionNumber_eq_zero_of_lt k (ι := Option ι)
    (hD.trans_lt (by rw [Fintype.card_option]; exact_mod_cast Nat.lt_succ_self _))
    fun o ↦ o.elim d fun i ↦ LineBundleClass.pullback I.subschemeι (a i)
  simp only [LineBundleClass.eulerIntersectionNumber_def,
    eulerIntersectionNumber_def, mixedDifference_option,
    mixedDifference_sub] at hzero ⊢
  have hmap := mixedDifference_map (LineBundleClass.pullbackHom I.subschemeι)
    (fun h ↦ χD (d * h)) a
  simp only [LineBundleClass.pullbackHom_apply] at hmap
  rw [← mixedDifference_sub, funext hχ, ← hmap]
  exact sub_eq_zero.mp hzero

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
