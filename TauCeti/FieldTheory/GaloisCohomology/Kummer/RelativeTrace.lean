/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.RelativeTrace
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RingTheory.Norm.Units

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Trace.Vanishing

/-!
# The relative trace on the first cohomology of roots of unity

Let `F` be a field with separable closure `Fˢ` and absolute Galois group `Γ`, let `E ⊆ L` be
finite extensions of `F` inside `Fˢ`, and let `n` be invertible in `F`. By Shapiro's lemma and the
Kummer isomorphism, `H¹(Γ, Coind_{Γ_L}^Γ μ_n)` is `Lˣ ⧸ (Lˣ)ⁿ`, and the relative trace to
`H¹(Γ, Coind_{Γ_E}^Γ μ_n)` is induced by the norm of `L / E`. So it is zero if every norm from `L`
to `E` is an `n`-th power, which is proved here.

## Main results

* `TauCeti.explicitCoeff1_relativeTrace_kummerCoeff_eq_zero`: the relative trace on
  `H¹(Γ, Coind μ_n)` is zero if all norms are `n`-th powers.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VI §2, for
  Kummer theory through Hilbert 90.
-/

public section

namespace TauCeti

open ContCohomology IntermediateField

variable {F : Type*} [Field F]

/-- **The relative trace on `H¹(Γ, Coind μ_n)` is zero along an extension whose norms are `n`-th
powers**: for finite extensions `E ⊆ L` of `F` inside `Fˢ` with `N_{L/E}(Lˣ) ⊆ (Eˣ)ⁿ`, the trace
`H¹(Γ, Coind_{Γ_L}^Γ μ_n) → H¹(Γ, Coind_{Γ_E}^Γ μ_n)` vanishes. Under Shapiro's lemma this is the
corestriction `H¹(Γ_L, μ_n) → H¹(Γ_E, μ_n)`. -/
theorem explicitCoeff1_relativeTrace_kummerCoeff_eq_zero {n : ℕ} (hn : IsUnit (n : F))
    {E L : IntermediateField F (SeparableClosure F)} [FiniteDimensional F L] (h : E ≤ L)
    (hnorm : normGroup E (extendScalars h) ≤ powerSubgroup Eˣ n)
    (x : H1 (AbsoluteGaloisGroup F)
      (DiscreteCoind (AbsoluteGaloisGroup F) L.fixingSubgroup (KummerCoeff F n))) :
    explicitCoeff1 _ _ (DiscreteCoind.relativeTrace E.fixingSubgroup L.fixingSubgroup
      (KummerCoeff F n) (Subgroup.subgroupOf_smul_eq _ _ _)) continuous_of_discreteTopology x =
      0 := by
  have : FiniteDimensional F E := .of_injective (inclusion h).toLinearMap (inclusion h).injective
  have hL : IsClosed (L.fixingSubgroup : Set (AbsoluteGaloisGroup F)) :=
    L.fixingSubgroup_isClosed
  have := subsingleton_H1_unitsCoeff_of_isClosed F L.fixingSubgroup hL
  have := (explicitShapiro1 (AbsoluteGaloisGroup F) L.fixingSubgroup (UnitsCoeff F)
    hL).toEquiv.subsingleton
  refine (kummerShortExact F n hn).explicitCoeff1_relativeTrace_eq_zero
    E.fixingSubgroup_isClosed hL (fun c hc => ?_) x
  rw [← L.fieldRange_val, mem_H0_fixingSubgroup_unitsCoeff_iff] at hc
  obtain ⟨b, hb⟩ := hc
  -- `L` and `extendScalars h` are the same subfield of `Fˢ`, over `F` and over `E`
  let _ : Algebra E L := (extendScalars h).algebra'
  have : IsScalarTower E L (SeparableClosure F) := .of_algebraMap_eq fun _ => rfl
  have hb' : Algebra.normUnits E b ∈ normGroup E (extendScalars h) :=
    normUnits_mem_normGroup E L b
  obtain ⟨a, ha⟩ := (mem_powerSubgroup_iff _).1 (hnorm hb')
  refine ⟨.ofMul (Units.map E.val.toRingHom.toMonoidHom a), ?_, ?_⟩
  · have ha' := (mem_H0_fixingSubgroup_unitsCoeff_iff (σ := E.val)
      (u := .ofMul (Units.map E.val.toRingHom.toMonoidHom a))).2 ⟨a, rfl⟩
    rwa [E.fieldRange_val] at ha'
  · have key := coe_norm_eq_prod_quotient_out (E := E) (E' := L)
      (W := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩)
      (W' := ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen⟩)
      (InfiniteGalois.fixedField_fixingSubgroup E) (InfiniteGalois.fixedField_fixingSubgroup L) b
    rw [kummerShortExact_proj]
    refine Additive.toMul.injective (Units.ext ?_)
    rw [toMul_unitsCoeffPow, toMul_ofMul, ← map_pow, ha, toMul_sum, Units.coe_prod]
    refine (congrArg E.val (Algebra.coe_normUnits E b)).trans <|
      key.trans (Finset.prod_congr rfl fun q _ => ?_)
    rw [Subgroup.smul_def, Additive.toMul_smul, ← hb]
    -- both sides are `q.out` applied to the element `b` of `L`
    rfl

end TauCeti
