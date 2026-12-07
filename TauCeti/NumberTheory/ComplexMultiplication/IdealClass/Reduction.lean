/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.RingClassFieldInclusion
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Reduction

/-!
# Reduction of Picard invariants in the ring class field

Under each embedding of the ring class field into `ℂ` over the quadratic base field, the
Picard invariants have integral lifts. At all but finitely many rational primes, their
reductions distinguish the whole Picard group at every prime of the ring class field above them.

This is the separation step of Cox, (11.31), following Xiangmiao Yin's
[proof](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L208-L261).
-/

public section

open NumberField Filter
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.IdealClassMonoid

namespace TauCeti.ClassFieldTheory

/-- The Picard invariants lift to integers of the ring class field. Outside a finite set of
rational primes, reduction at every prime above a given prime distinguishes all Picard classes. -/
theorem exists_injective_reduction_ringClassField {K : IntermediateField ℚ ℂ}
    [NumberField K] [IsTotallyComplex K] (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 2)
    (e : ringClassField O →ₐ[K] ℂ) :
    ∃ j : Pic O → 𝓞 (ringClassField O),
      (∀ c, e (j c) = picJInvariant hK
        (IsTotallyComplex.complexEmbedding_not_isReal K.val.toRingHom) c) ∧
      ∀ᶠ p : ℕ in cofinite, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (ringClassField O)),
        Function.Injective (Ideal.Quotient.mk P ∘ j) := by
  let hσ := IsTotallyComplex.complexEmbedding_not_isReal K.val.toRingHom
  have hmem (c : Pic O) : picJInvariant hK hσ c ∈ e.fieldRange :=
    adjoin_picJInvariant_le_ringClassField_fieldRange O hK c e
      (IntermediateField.mem_adjoin_simple_self _ _)
  choose x hx using fun c ↦ e.mem_fieldRange.mp (hmem c)
  have hint (c : Pic O) : IsIntegral ℤ (x c) := by
    apply (isIntegral_algHom_iff (e.restrictScalars ℤ) e.injective).mp
    simpa only [AlgHom.restrictScalars_apply, hx] using isIntegral_picJInvariant hK hσ c
  let j (c : Pic O) : 𝓞 (ringClassField O) := ⟨x c, hint c⟩
  refine ⟨j, hx, ?_⟩
  have hj : Function.Injective j := by
    apply Function.Injective.of_comp (f := fun z : 𝓞 (ringClassField O) ↦ e z)
    change Function.Injective (fun c ↦ e (x c))
    simpa only [hx] using picJInvariant_injective (O := O) hK hσ
  have hbad := eventually_cofinite.mp
    (Ring.HasFiniteQuotients.eventually_injective_quotient_mk_comp hj)
  filter_upwards [(hbad.image fun I ↦ (I.under ℤ).absNorm).eventually_cofinite_notMem]
    with p hp P hP
  by_contra h
  exact hp ⟨P, h, by simp [← hP.2.over]⟩

end TauCeti.ClassFieldTheory
