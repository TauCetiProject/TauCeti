/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Realization of split Hecke operator compositions

Left-composing a realized Hecke operator `T` on the `L`-fixed vectors of a representation `ρ` of
`G_f = finiteAdelicUnitaryGroup E (Fin n)` with a split-place Hecke operator `T_{w, m}` yields a
realized Hecke operator whose realizing function is obtained by applying `T_{w, m}` in the
`funLeft` representation (a double-coset sum of left translates), commuting past any factor
left-invariant under elements supported on `{w, w.conjPlace}`.

## Main results

* `Representation.IsHeckeOperatorOf.splitHeckeOperator_mul`: left-composing a realized Hecke
  operator of `ψ * φ` on `W^L` with a `W^L`-preserving split-place Hecke operator `T_{w, m}`
  realizes `ψ` times the double-coset sum of left translates `T_{w, m} φ` in the `funLeft`
  representation.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace Representation

open TauCeti TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- Left-composing a realized Hecke operator of `ψ * φ` on `W^L` with a split-place Hecke operator
`T_{w, m}` that preserves `W^L` realizes `ψ` times the double-coset sum of left translates
`T_{w, m} φ` in the `funLeft` representation, provided `ψ` is left-invariant under every element
of `G_f` supported on `{w, w.conjPlace}`. -/
theorem IsHeckeOperatorOf.splitHeckeOperator_mul
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    {T : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
    {ψ φ : finiteAdelicUnitaryGroup E (Fin n) → A}
    (hT : IsHeckeOperatorOf ρ L T (ψ * φ))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (m : ℕ)
    (hψ : ∀ g ∈ supportedOn E (Fin n) {w, w.conjPlace},
      ∀ x : finiteAdelicUnitaryGroup E (Fin n), ψ (g⁻¹ * x) = ψ x)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      ρ.splitHeckeOperator w hw m v ∈ weightSpace (ρ.comp L.subtype) 1) :
    IsHeckeOperatorOf ρ L ((ρ.splitHeckeOperator w hw m).restrict h_mem * T)
      (ψ * (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator w hw m φ) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
      (w.adicCompletionIntegers E) (w.adicCompletion E)
  have hstep := hT.heckeOperator_mul_of_leftInvariant (a := ofSplitPlace E (Fin n) w hw)
    (QuotientGroup.finite_support_indicator_doubleCoset
      (K := HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
      (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
      (HeckeRing.GLn.minusculeDiag π n m))
    (fun h _ x ↦ hψ _ (ofSplitPlace_mem_supportedOn hw h) x) (fun v hv ↦ by
      have hm := h_mem v hv
      rwa [splitHeckeOperator_eq hw ρ hϖ hπ m, doubleCosetOperator_def] at hm)
  simpa only [splitHeckeOperator_eq hw ρ hϖ hπ m,
    splitHeckeOperator_eq hw
      (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))) hϖ hπ m,
    doubleCosetOperator_def] using hstep

end Representation
