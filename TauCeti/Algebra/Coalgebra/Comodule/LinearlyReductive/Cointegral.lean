/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Integral

/-!
# Linear reductivity and normalized cointegrals

Let `H` be a Hopf algebra over a field `k`, for example the coordinate ring of an affine group `G`.
This file proves that `H` is linearly reductive exactly when there is a linear form `φ` on `H` which
is a left cointegral and satisfies `φ 1 = 1`. For a group `G`, such a form averages the functions on
`G`. The average of a linear projection onto a subcomodule is a projection that respects the
coaction, so every subcomodule has a complement. `H` need not be commutative.

## Main results

* `TauCeti.Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one`: the
  criterion by normalized left cointegrals.
* `TauCeti.Coalgebra.isLinearlyReductive_of_injective_trivial`: a commutative Hopf algebra
  over a field is linearly reductive if the trivial comodule is injective.

## References

* [J. S. Milne, *Algebraic Groups*, §12.l](https://www.jmilne.org/math/CourseNotes/iAG200.pdf)
* M. E. Sweedler, *Integrals for Hopf algebras*, Ann. of Math. 89 (1969), 323-335.
-/

public section

namespace TauCeti.Coalgebra

universe u v

variable {k : Type u} [Field k] {H : Type v} [Semiring H] [HopfAlgebra k H]

/-- **Linear reductivity by averaging.** A Hopf algebra over a field is linearly reductive
exactly when it has a left cointegral with value `1` at the unit. -/
theorem isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one :
    IsLinearlyReductive.{u, v, u} k H ↔
      ∃ φ : Module.Dual k H, IsLeftCointegral φ ∧ φ 1 = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, h1⟩ ↦ ?_⟩
  · let : Ring H := Algebra.semiringToRing k
    exact ⟨sweedlerIntegral h.sSup_simpleCoefficientSubmodules_eq_top,
      isLeftCointegral_sweedlerIntegral _, sweedlerIntegral_one _⟩
  · apply IsLinearlyReductive.of_forall_isCompletelyReducible
    intro V _ _ _ _
    let : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
    let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
    refine Comodule.isCompletelyReducible_iff_forall_exists_hom.mpr fun W ↦ ?_
    obtain ⟨p, hp⟩ := W.subtype.toLinearMap.exists_leftInverse_of_injective <|
      LinearMap.ker_eq_bot.mpr W.subtype_injective
    -- The average of the linear projection `p` onto `W`.
    let t : Comodule.Hom k H V W :=
      { toLinearMap := Comodule.integralRetraction W φ ∘ₗ p.rTensor H ∘ₗ Comodule.coact
        map_coact := LinearMap.ext fun v ↦ (Comodule.coact_integralRetraction_rTensor_coact
          (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mpr hφ) p v).symm }
    have ht (w : W) : t (W.subtype w) = w := by
      rw [← Comodule.Hom.coe_toLinearMap t, LinearMap.comp_apply, LinearMap.comp_apply,
        ← W.subtype.map_coact_apply, ← LinearMap.rTensor_def, ← LinearMap.rTensor_comp_apply, hp,
        LinearMap.rTensor_id_apply, Comodule.integralRetraction_coact, h1, one_smul]
    refine ⟨W.subtype.comp t, fun v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [Comodule.Hom.coe_toLinearMap, Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
      exact (t v).property
    · have h := congrArg W.subtype (ht ⟨v, hv⟩)
      rwa [← Comodule.Hom.comp_apply, Subcomodule.subtype_apply] at h

open scoped TensorProduct
open TauCeti.Comodule

attribute [local instance] Comodule.cofree

/-- A commutative Hopf algebra over a field is linearly reductive if its trivial
one-dimensional comodule is injective. -/
theorem isLinearlyReductive_of_injective_trivial {Q : Type u} [CommRing Q] [HopfAlgebra k Q]
    [Comodule k Q k] (hV : CategoryTheory.Injective (ComoduleCat.of k Q k))
    (htriv : ∀ x : k, coact (R := k) (C := Q) x = x ⊗ₜ[k] (1 : Q)) :
    IsLinearlyReductive.{u, u, u} k Q := by
  obtain ⟨p, hp⟩ := ComoduleCat.exists_retraction_of_injective (ComoduleCat.of k Q k)
  let r : Comodule.Hom k Q Q k := p.comp
    (Comodule.Hom.cofreeLift (C := Q) (Coalgebra.counit (R := k) (A := Q)))
  have hr1 : r 1 = 1 := by
    simp only [r, Comodule.Hom.coe_comp, Function.comp_apply]
    rw [Comodule.Hom.cofreeLift_apply, instSelf_coact, Coalgebra.rTensor_counit_comul,
      ← htriv, hp]
  have hright : r.toLinearMap.IsRightInvariantIntegral := by
    apply LinearMap.isRightInvariantIntegral_iff.mpr
    intro x
    have eq := r.map_coact_apply x
    rw [instSelf_coact, htriv] at eq
    simpa [LinearMap.rTensor] using congrArg (TensorProduct.lid k Q) eq
  exact isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mpr
    ⟨r.toLinearMap, LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
      (hright.isLeftInvariantIntegral hr1), hr1⟩

end TauCeti.Coalgebra
