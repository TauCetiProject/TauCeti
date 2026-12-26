/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Milnor.ReducedPower
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Basic
import TauCeti.Algebra.SteenrodAlgebra.Admissible.Span
import Mathlib.Algebra.Field.ZMod

/-!
# The admissible basis and the Milnor dual of the mod 2 Steenrod algebra

Let `A` be the mod 2 Steenrod algebra, defined by generators `Sq^i` and the Adem relations. This
file proves the theorems of Serre–Cartan and Milnor on its structure:

* the products `Sq^i₁ ⋯ Sq^iₖ` over the admissible sequences, those with `iⱼ ≥ 2 iⱼ₊₁` and
  `iₖ > 0`, form a basis of `A`;
* sending `Sq^i` to the functional dual to `ξ₁ ^ i` identifies `A` with the graded dual of the
  Milnor Hopf algebra `𝔽₂[ξ₁, ξ₂, …]`.

The graded dual is the union of finite subalgebras, the duals of finite quotient Hopf algebras of
`𝔽₂[ξ₁, ξ₂, …]` (`TauCeti.MilnorHopfAlgebra.chainHopfIdeal`), so the second statement also exhibits
`A` as the union of an increasing sequence of finite subalgebras.

## The proof

The Adem relations rewrite every product of squares as a sum of admissible ones
(`TauCeti.IsAdemFamily.span_prod_eq_toSubmodule_adjoin`). The squares of the dual satisfy the Adem
relations (`TauCeti.MilnorHopfAlgebra.isAdemFamily_reducedPower_mul_reducedPower`) because
`(Sq^k Sq^l)(x)` is the coefficient of `X ^ k Y ^ l` in the image of `x` under the homomorphism
`ξ₁ ↦ X + Y`, `ξ₂ ↦ X ^ 2 Y`, `ξₙ ↦ 0` for `n > 2`, and the coefficients of a polynomial in `X + Y`
and `X ^ 2 Y` form an Adem family by the theorem of Bullett and Macdonald
(`TauCeti.isAdemFamily_coeff_coeff_of_mem_adjoin`). Hence there is a homomorphism from `A` to the
dual. It takes the admissible products to a basis of the graded dual by
`TauCeti.MilnorHopfAlgebra.linearIndependent_prod_reducedPower` and
`TauCeti.MilnorHopfAlgebra.span_prod_reducedPower`.

## Main definitions

* `TauCeti.ModTwoSteenrodAlgebra.admissibleBasis`: the Serre–Cartan basis.
* `TauCeti.ModTwoSteenrodAlgebra.toMilnorDual`: the homomorphism to the dual of the Milnor Hopf
  algebra.
* `TauCeti.ModTwoSteenrodAlgebra.equivMilnorGradedDual`: Milnor's isomorphism with the graded dual.

## Main results

* `TauCeti.ModTwoSteenrodAlgebra.span_prod_steenrodSq`: admissible products span.
* `TauCeti.ModTwoSteenrodAlgebra.linearIndependent_prod_steenrodSq`: they are linearly independent.
* `TauCeti.ModTwoSteenrodAlgebra.toMilnorDual_injective`,
  `TauCeti.ModTwoSteenrodAlgebra.range_toMilnorDual`: Milnor's theorem.

## References

* J.-P. Serre, *Cohomologie modulo 2 des complexes d'Eilenberg–MacLane*, Comment. Math. Helv. 27
  (1953), 198–232.
* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171.
* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology 21 (1982), 329–332.
-/

public section

namespace TauCeti

namespace ModTwoSteenrodAlgebra

/-! ### Admissible products span -/

/-- **The admissible products span the mod 2 Steenrod algebra.** -/
theorem span_prod_steenrodSq :
    Submodule.span (ZMod 2) (Set.range fun l : {l // IsAdmissibleSequence 2 l} ↦
      ((l : List ℕ).map steenrodSq).prod) = ⊤ := by
  rw [isAdemFamily_steenrodSq_mul_steenrodSq.span_prod_eq_toSubmodule_adjoin steenrodSq_zero,
    adjoin_range_steenrodSq, Algebra.top_toSubmodule]

/-! ### The homomorphism to the dual of the Milnor Hopf algebra -/

/-- The homomorphism from the mod 2 Steenrod algebra to the convolution dual of the Milnor Hopf
algebra `𝔽₂[ξ₁, ξ₂, …]` which sends `Sq^i` to the functional dual to `ξ₁ ^ i`. -/
noncomputable def toMilnorDual :
    ModTwoSteenrodAlgebra →ₐ[ZMod 2] ConvolutionDual (ZMod 2) (MilnorHopfAlgebra (ZMod 2) 2) :=
  lift (MilnorHopfAlgebra.reducedPower (ZMod 2) 2) MilnorHopfAlgebra.reducedPower_zero
    (MilnorHopfAlgebra.isAdemFamily_reducedPower_mul_reducedPower 2)

@[simp]
theorem toMilnorDual_steenrodSq (i : ℕ) :
    toMilnorDual (steenrodSq i) = MilnorHopfAlgebra.reducedPower (ZMod 2) 2 i :=
  lift_steenrodSq _ _ _ i

private theorem toMilnorDual_prod (l : List ℕ) :
    toMilnorDual (l.map steenrodSq).prod =
      (l.map (MilnorHopfAlgebra.reducedPower (ZMod 2) 2)).prod := by
  simp [map_list_prod, Function.comp_def]

/-- **The admissible products are linearly independent.** -/
theorem linearIndependent_prod_steenrodSq :
    LinearIndependent (ZMod 2) fun l : {l // IsAdmissibleSequence 2 l} ↦
      ((l : List ℕ).map steenrodSq).prod := by
  refine .of_comp toMilnorDual.toLinearMap ?_
  simpa [Function.comp_def, toMilnorDual_prod] using
    MilnorHopfAlgebra.linearIndependent_prod_reducedPower (ZMod 2) 2

/-- **The Serre–Cartan basis** of the mod 2 Steenrod algebra: the products `Sq^i₁ ⋯ Sq^iₖ` with
`iⱼ ≥ 2 iⱼ₊₁` and `iₖ > 0`. -/
noncomputable def admissibleBasis :
    Module.Basis {l // IsAdmissibleSequence 2 l} (ZMod 2) ModTwoSteenrodAlgebra :=
  .mk linearIndependent_prod_steenrodSq span_prod_steenrodSq.ge

@[simp]
theorem admissibleBasis_apply (l : {l // IsAdmissibleSequence 2 l}) :
    admissibleBasis l = ((l : List ℕ).map steenrodSq).prod := by
  simp [admissibleBasis]

/-- **Milnor's theorem**, injectivity: an element of the mod 2 Steenrod algebra is determined by its
functional on the Milnor Hopf algebra. -/
theorem toMilnorDual_injective : Function.Injective toMilnorDual := by
  refine LinearMap.injective_of_linearIndependent (f := toMilnorDual.toLinearMap)
    span_prod_steenrodSq ?_
  simpa [Function.comp_def, toMilnorDual_prod] using
    MilnorHopfAlgebra.linearIndependent_prod_reducedPower (ZMod 2) 2

/-- **Milnor's theorem**, image: the functionals given by elements of the mod 2 Steenrod algebra are
those in the graded dual of the Milnor Hopf algebra, which is the union of the duals of its finite
quotients `𝔽₂[ξ₁, ξ₂, …] ⧸ (ξₛ ^ 2 ^ r | r + s ≥ N)`. -/
theorem range_toMilnorDual :
    toMilnorDual.range =
      ⨆ N, ((MilnorHopfAlgebra.chainHopfIdeal (ZMod 2) 2 N).toIdeal.restrictScalars
        (ZMod 2)).dualAnnihilatorSubalgebra := by
  have h : Subalgebra.toSubmodule toMilnorDual.range =
      Submodule.map toMilnorDual.toLinearMap ⊤ := by
    ext
    simp
  rw [← Subalgebra.toSubmodule_inj, ← MilnorHopfAlgebra.span_prod_reducedPower _ _ (by simp), h,
    ← span_prod_steenrodSq, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, AlgHom.toLinearMap_apply, toMilnorDual_prod]

/-- **Milnor's isomorphism** from the mod 2 Steenrod algebra to the graded dual of the Milnor Hopf
algebra `𝔽₂[ξ₁, ξ₂, …]`, sending `Sq^i` to the functional dual to `ξ₁ ^ i`. -/
noncomputable def equivMilnorGradedDual :
    ModTwoSteenrodAlgebra ≃ₐ[ZMod 2]
      ↥(⨆ N, ((MilnorHopfAlgebra.chainHopfIdeal (ZMod 2) 2 N).toIdeal.restrictScalars
        (ZMod 2)).dualAnnihilatorSubalgebra) :=
  (AlgEquiv.ofInjective toMilnorDual toMilnorDual_injective).trans
    (Subalgebra.equivOfEq _ _ range_toMilnorDual)

@[simp]
theorem coe_equivMilnorGradedDual (x : ModTwoSteenrodAlgebra) :
    (equivMilnorGradedDual x : ConvolutionDual (ZMod 2) (MilnorHopfAlgebra (ZMod 2) 2)) =
      toMilnorDual x := (rfl)

end ModTwoSteenrodAlgebra

end TauCeti
