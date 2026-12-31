/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Units.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Algebra
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.DiscreteDecomposition
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.Cocompact
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The spectrum of a division algebra with a fixed central character

Let `D` be a finite-dimensional division algebra over a number field `K`, with adelic points
`D(𝔸)`, and let `ω` be a unitary character of the idele group `𝔸ˣ` that is trivial on `Kˣ`. Then
`d z ↦ ω z` is a well-defined character of the group `Dˣ 𝔸ˣ`
(`IsBaseChange.unitsMulScalarsCharacter`). This file constructs the Hilbert space
`L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω)` of measurable functions `f` on `D(𝔸)ˣ` with `f (d z g) = ω z * f g` and
`|f|²` integrable over `Dˣ 𝔸ˣ \ D(𝔸)ˣ`, and proves that it is a Hilbert direct sum of closed
irreducible subrepresentations of `D(𝔸)ˣ`, each isomorphism class occurring with finite
multiplicity. These constituents are the automorphic representations of `Dˣ` with central character
`ω`. For `D = Mₙ(K)` the corresponding space is `TauCeti.CentralCharacterL2`, which has a continuous
part as well if `n ≥ 2`.

The group `Dˣ 𝔸ˣ` is closed in `D(𝔸)ˣ`, because `K` is closed in `𝔸`, and `Dˣ 𝔸ˣ \ D(𝔸)ˣ` is
compact. So the discrete decomposition is an instance of
`TauCeti.EquivariantL2.isDiscretelyDecomposable_rightTranslation`. A nonzero finite right invariant
measure on `Dˣ 𝔸ˣ \ D(𝔸)ˣ` is obtained as the image of one on `Dˣ \ D(𝔸)¹`, for `D(𝔸)¹` the group of
units of norm one: as `D(𝔸)ˣ = 𝔸ˣ D(𝔸)¹`, and `𝔸ˣ` acts trivially on `Dˣ 𝔸ˣ \ D(𝔸)ˣ`, the image is
invariant under all of `D(𝔸)ˣ`. By `Subgroup.exists_eq_smul_of_smulInvariantMeasure` it is unique up
to a constant.

As in `TauCeti.GlobalNumberFields.normOneUnits`, the adelic points are any algebra `A` over the
adeles with a homomorphism `f : D → A` that makes `A` the base change of `D`, and the hypothesis on
`D` is that it is a domain.

## Main definitions

* `TauCeti.GlobalNumberFields.UnitsCentralCharacterL2 hf hω ρ`: the Hilbert space.

## Main results

* `TauCeti.GlobalNumberFields.isEquivariantL2_unitsMulScalarsCharacter_iff`: the functions that
  represent its elements.
* `TauCeti.GlobalNumberFields.exists_smulInvariantMeasure_unitsMulIdeles`: the invariant measure.
* `TauCeti.GlobalNumberFields.rightTranslation_unitsMap_algebraMap`: `𝔸ˣ` acts through `ω`.
* `TauCeti.GlobalNumberFields.isDiscretelyDecomposable_unitsCentralCharacterL2`,
  `TauCeti.GlobalNumberFields.finiteDimensional_contIntertwiningMap_unitsCentralCharacterL2`: the
  spectrum is discrete, with finite multiplicities.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §§10 and 14.
-/

public section

open MeasureTheory Measure Module MulAction MulOpposite NumberField
open scoped ContRepresentation NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

variable {D A : Type*} [Ring D] [Algebra K D] [Ring A] [Algebra 𝔸[K] A] [Algebra K A]
  [IsScalarTower K 𝔸[K] A] {f : D →ₐ[K] A}

variable (f) in
/-- The subgroup `Dˣ 𝔸ˣ` of the units of the base change `A` of a `K`-algebra `D` to the adeles, of
the products of a unit of `D` and an idele. -/
noncomputable abbrev unitsMulIdeles : Subgroup Aˣ :=
  (Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range

section Topology

variable [FiniteDimensional K D] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A]
  (hf : IsBaseChange 𝔸[K] f.toLinearMap)

include hf

/-- `Dˣ 𝔸ˣ` is closed in `D(𝔸)ˣ`. -/
theorem isClosed_unitsMulIdeles : IsClosed (unitsMulIdeles f : Set Aˣ) :=
  IsModuleTopology.isClosed_range_unitsMap_sup_range_algebraMap hf (isClosed_principalSubgroup K)

/-- The units of the adelic points of a finite-dimensional algebra form a second countable locally
compact Hausdorff group. -/
private theorem unitsTopology :
    IsTopologicalRing A ∧ T2Space A ∧ LocallyCompactSpace A ∧ SecondCountableTopology A := by
  let b := hf.basis (finBasis K D)
  have : Module.Finite 𝔸[K] A := .of_basis b
  exact ⟨IsModuleTopology.isTopologicalRing 𝔸[K] A, ModuleTopology.t2Space b,
    ModuleTopology.locallyCompactSpace b, ModuleTopology.secondCountableTopology b⟩

end Topology

/-! ### The invariant measure -/

section Measure

variable [IsDomain D] [FiniteDimensional K D] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- **The invariant measure on `Dˣ 𝔸ˣ \ D(𝔸)ˣ`.** For a division algebra `D` there is a nonzero
finite measure on `Dˣ 𝔸ˣ \ D(𝔸)ˣ` that is invariant under right translation by `D(𝔸)ˣ`. -/
theorem exists_smulInvariantMeasure_unitsMulIdeles
    (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    ∃ ρ : Measure (orbitRel.Quotient (unitsMulIdeles f) Aˣ),
      SMulInvariantMeasure Aˣᵐᵒᵖ (orbitRel.Quotient (unitsMulIdeles f) Aˣ) ρ ∧
        IsFiniteMeasure ρ ∧ ρ ≠ 0 := by
  obtain ⟨_, _, _, _⟩ := unitsTopology hf
  let N := normOneUnits K A
  let Γ : Subgroup N := (Units.map (f : D →* A)).range.subgroupOf N
  have : LocallyCompactSpace N :=
    (isClosed_normOneUnits K A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : DiscreteTopology (Units.map (f : D →* A)).range := discreteTopology_range_unitsMap hf
  have : CompactSpace (orbitRel.Quotient Γ N) := compactSpace_orbitRelQuotient_normOneUnits hf
  obtain ⟨ν, _, _, hν⟩ := Γ.exists_smulInvariantMeasure_isFiniteMeasure_ne_zero
  -- The inclusion of `D(𝔸)¹` induces a map `p` from `Dˣ \ D(𝔸)¹` to `Dˣ 𝔸ˣ \ D(𝔸)ˣ`.
  let p : orbitRel.Quotient Γ N → orbitRel.Quotient (unitsMulIdeles f) Aˣ :=
    Quotient.map (fun x : N ↦ (x : Aˣ)) <| by
      rintro _ x ⟨γ, rfl⟩
      exact ⟨⟨γ, Subgroup.mem_sup_left γ.property⟩, rfl⟩
  have hp : Measurable p :=
    measurable_from_quotient.2 (measurable_quotient_mk''.comp measurable_subtypeVal)
  refine ⟨ν.map p, ⟨fun g s hs ↦ ?_⟩, isFiniteMeasure_map ν p,
    fun h ↦ hν ((map_eq_zero_iff hp.aemeasurable).1 h)⟩
  -- Write `g = z n` with `z` a scalar and `n` of norm one. Then `p` intertwines `n` and `g`.
  obtain ⟨z, hz, n, hn, hzn⟩ := Subgroup.mem_sup_of_normal_right.1
    ((range_unitsMap_algebraMap_sup_normOneUnits_eq_top K A).ge (Subgroup.mem_top g.unop))
  have hpn (q) : g • p q = p (op (⟨n, hn⟩ : N) • q) := by
    induction q using Quotient.inductionOn with | _ x
    refine Quotient.sound ⟨⟨z, Subgroup.mem_sup_right hz⟩, ?_⟩
    have hzx := Subgroup.mem_center_iff.1 (Subgroup.range_unitsMap_algebraMap_le_center _ _ hz) x
    -- Unfold the actions of `z` and of `op n` on `x`: they are multiplications.
    change z * (x * n) = x * g.unop
    rw [← hzn, ← mul_assoc, ← mul_assoc, hzx]
  rw [map_apply hp (hs.preimage (measurable_const_smul g)), map_apply hp hs,
    ← measure_preimage_smul ν (op (⟨n, hn⟩ : N)) (p ⁻¹' s)]
  simp only [Set.preimage_preimage, hpn]

end Measure

/-! ### The Hilbert space -/

section Space

variable [Nontrivial D] [MeasurableSpace Aˣ] (hf : IsBaseChange 𝔸[K] f.toLinearMap)
  {ω : 𝔸[K]ˣ →* unitary ℂ}
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K 𝔸[K] : K →* 𝔸[K]) x) = 1)

/-- **The `L²` space of a division algebra with central character `ω`.** Let `A` be the base change
of `D` to the adeles of `K`, let `ω` be a unitary character of the idele group of `K` that is
trivial on `Kˣ`, and let `ρ` be a measure on `Dˣ 𝔸ˣ \ Aˣ`. This is the Hilbert space of measurable
functions `φ` on `Aˣ` with `φ (d z g) = ω z * φ g`, for `d` in `Dˣ` and `z` in `𝔸ˣ`, such that
`∫ |φ|² dρ` is finite, modulo functions that vanish on almost every orbit. -/
abbrev UnitsCentralCharacterL2 (ρ : Measure (orbitRel.Quotient (unitsMulIdeles f) Aˣ)) : Type _ :=
  EquivariantL2 (hf.unitsMulScalarsCharacter ω hω) ρ ℂ

variable {ρ : Measure (orbitRel.Quotient (unitsMulIdeles f) Aˣ)}

/-- The functions that represent the elements of the `L²` space with central character `ω`: they
transform under ideles by `ω`, are left invariant under `Dˣ`, and are square integrable. -/
theorem isEquivariantL2_unitsMulScalarsCharacter_iff {φ : Aˣ → ℂ} :
    IsEquivariantL2 (hf.unitsMulScalarsCharacter ω hω) ρ φ ↔
      StronglyMeasurable φ ∧
        (∀ (z : 𝔸[K]ˣ) (x : Aˣ),
          φ (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z * x) = ω z * φ x) ∧
        (∀ (d : Dˣ) (x : Aˣ), φ (Units.map (f : D →* A) d * x) = φ x) ∧
        MemLp (fun q : orbitRel.Quotient (unitsMulIdeles f) Aˣ ↦ ‖φ q.out‖) 2 ρ := by
  refine ⟨fun h ↦ ⟨h.stronglyMeasurable, fun z x ↦ ?_, fun d x ↦ ?_, h.memLp_norm⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, ?_, h₄⟩⟩
  · simpa [Subgroup.smul_def] using
      h.map_smul ⟨_, Subgroup.mem_sup_right ⟨z, rfl⟩⟩ x
  · simpa [Subgroup.smul_def] using
      h.map_smul ⟨_, Subgroup.mem_sup_left ⟨d, rfl⟩⟩ x
  · rintro ⟨g, hg⟩ x
    have : (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range.Normal :=
      Subgroup.normal_of_le_center (Subgroup.range_unitsMap_algebraMap_le_center _ A)
    obtain ⟨_, ⟨d, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
    simp [Subgroup.smul_def, mul_assoc, h₂, h₃]

variable [TopologicalSpace A] [ContinuousMul A] [BorelSpace Aˣ]
  [SMulInvariantMeasure Aˣᵐᵒᵖ (orbitRel.Quotient (unitsMulIdeles f) Aˣ) ρ]

/-- **The central character**: ideles act on the `L²` space with central character `ω` through
`ω`. -/
theorem rightTranslation_unitsMap_algebraMap (z : 𝔸[K]ˣ) (u : UnitsCentralCharacterL2 hf hω ρ) :
    EquivariantL2.rightTranslation Aˣ ℂ (hf.unitsMulScalarsCharacter ω hω) ρ
      (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z) u = (ω z : ℂ) • u := by
  have hz : Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) z ∈
    (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range := ⟨z, rfl⟩
  simpa using EquivariantL2.rightTranslation_apply_of_mem_center (ω := hf.unitsMulScalarsCharacter
    ω hω) ⟨_, Subgroup.mem_sup_right hz⟩ (Subgroup.range_unitsMap_algebraMap_le_center _ A hz) u

variable [FiniteDimensional K D] [IsModuleTopology 𝔸[K] A] [IsFiniteMeasureOnCompacts ρ]

/-- **Right translation by `D(𝔸)ˣ` on the `L²` space with central character `ω` is strongly
continuous.** By `TauCeti.EquivariantL2.isUnitary_rightTranslation` it is unitary. -/
theorem continuous_rightTranslation_apply_unitsCentralCharacterL2
    (u : UnitsCentralCharacterL2 hf hω ρ) : Continuous fun g ↦
      EquivariantL2.rightTranslation Aˣ ℂ (hf.unitsMulScalarsCharacter ω hω) ρ g u := by
  obtain ⟨_, _, _, _⟩ := unitsTopology hf
  have := isClosed_unitsMulIdeles hf
  exact EquivariantL2.continuous_rightTranslation_apply_of_isClosed u

end Space

/-! ### The spectrum -/

section Spectrum

variable [IsDomain D] [FiniteDimensional K D] [TopologicalSpace A] [ContinuousMul A]
  [IsModuleTopology 𝔸[K] A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (hf : IsBaseChange 𝔸[K] f.toLinearMap) {ω : 𝔸[K]ˣ →* unitary ℂ}
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K 𝔸[K] : K →* 𝔸[K]) x) = 1)
  (ρ : Measure (orbitRel.Quotient (unitsMulIdeles f) Aˣ)) [IsFiniteMeasure ρ]
  [SMulInvariantMeasure Aˣᵐᵒᵖ (orbitRel.Quotient (unitsMulIdeles f) Aˣ) ρ]

/-- **The spectrum of a division algebra with fixed central character is discrete.** Let `D` be a
finite-dimensional division algebra over a number field, `ω` a unitary character of the idele class
group, and `ρ` a finite right invariant measure on `Dˣ 𝔸ˣ \ D(𝔸)ˣ`. Then `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`
is a Hilbert direct sum of closed irreducible subrepresentations of `D(𝔸)ˣ`. -/
theorem isDiscretelyDecomposable_unitsCentralCharacterL2 :
    (EquivariantL2.rightTranslation Aˣ ℂ
      (hf.unitsMulScalarsCharacter ω hω) ρ).IsDiscretelyDecomposable := by
  obtain ⟨_, _, _, _⟩ := unitsTopology hf
  have := isClosed_unitsMulIdeles hf
  have := compactSpace_orbitRelQuotient_range_unitsMap_sup_range_algebraMap hf
  exact EquivariantL2.isDiscretelyDecomposable_rightTranslation _ _

/-- **The spectrum of a division algebra with fixed central character has finite multiplicities.**
Under the hypotheses of
`TauCeti.GlobalNumberFields.isDiscretelyDecomposable_unitsCentralCharacterL2`, every irreducible
unitary representation of `D(𝔸)ˣ` has finite multiplicity in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. -/
theorem finiteDimensional_contIntertwiningMap_unitsCentralCharacterL2 {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ Aˣ W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL
      EquivariantL2.rightTranslation Aˣ ℂ (hf.unitsMulScalarsCharacter ω hω) ρ) := by
  obtain ⟨_, _, _, _⟩ := unitsTopology hf
  have := isClosed_unitsMulIdeles hf
  have := compactSpace_orbitRelQuotient_range_unitsMap_sup_range_algebraMap hf
  exact EquivariantL2.finiteDimensional_contIntertwiningMap_rightTranslation _ _ hσ hirr

end Spectrum

end TauCeti.GlobalNumberFields
