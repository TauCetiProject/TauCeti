/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Units.Hom
public import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.CentralCharacterL2
public import TauCeti.RepresentationTheory.Automorphic.TraceFormula.CentralCharacter
import TauCeti.Algebra.Algebra.Units.Centralizer
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.Cocompact
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Module.BaseChange

/-!
# The geometric side of the trace formula of a division algebra with a central character

Let `D` be a finite-dimensional division algebra over a number field `K`, with adelic points `D(𝔸)`,
let `ω` be a unitary character of `𝔸ˣ / Kˣ`, and let `F` be a continuous function on `D(𝔸)ˣ` of
compact support modulo `𝔸ˣ` with `F (z x) = ω(z)⁻¹ F x`. The operator by which `F` acts on
`L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω)` has a kernel, whose value at `(x, x)` is the sum of `F (x⁻¹ δ x)` over
`δ ∈ Dˣ / Kˣ`. For an invariant measure on the compact space `Dˣ 𝔸ˣ \ D(𝔸)ˣ`, this file proves

`∫ ∑_δ F (x⁻¹ δ x) dx = ∑_[γ] c_γ⁻¹ vol (D_γˣ 𝔸ˣ \ D_γ(𝔸)ˣ) ∫_{D_γ(𝔸)ˣ \ D(𝔸)ˣ} F (x⁻¹ γ x) dx`,

where `γ` runs over representatives of the conjugacy classes of `Dˣ / Kˣ`, `D_γ` is the centralizer
of `γ` in `D`, and `c_γ` is the index of `D_γˣ / Kˣ` in the centralizer of the class of `γ` in
`Dˣ / Kˣ`. The index is finite, because `δ γ δ⁻¹ = c γ` for a scalar `c` implies `c ^ [D : K] = 1`.
For a quaternion algebra it is `1` or `2`, and it is `2` if `γ` is not a scalar and has trace zero.

This is an instance of `MonoidHom.hasSum_orbitalIntegral_integral_out`. As in
`TauCeti.GlobalNumberFields.normOneUnits`, the adelic points are any algebra `A` over the adeles
with a homomorphism `f : D → A` that makes `A` the base change of `D`. The group `Dˣ / Kˣ` is
written as the quotient of `Dˣ` by the preimage of `𝔸ˣ`, which is `Kˣ`
(`TauCeti.GlobalNumberFields.comap_unitsMap_ideleScalars`).

## Main definitions

* `TauCeti.GlobalNumberFields.ideleScalars K A`: the subgroup `𝔸ˣ` of `Aˣ`.

## Main results

* `TauCeti.GlobalNumberFields.exists_isHaarMeasure_measurePreserving_unitsMulIdeles`: an invariant
  measure on `Dˣ 𝔸ˣ \ D(𝔸)ˣ` comes from a Haar measure on `D(𝔸)ˣ / 𝔸ˣ`.
* `TauCeti.GlobalNumberFields.hasSum_orbitalIntegral_unitsMulIdeles`: the displayed formula.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* S. Gelbart and H. Jacquet, *Forms of GL(2) from the analytic point of view*, in: Automorphic
  forms, representations and L-functions, Proc. Sympos. Pure Math. 33 (1979), Part 1.
-/

public section

open MeasureTheory Measure Module MulAction NumberField Subgroup
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {D A : Type*} [Ring D] [Algebra K D] [Ring A] [Algebra 𝔸[K] A] [Algebra K A]
  [IsScalarTower K 𝔸[K] A] {f : D →ₐ[K] A}

variable (K A) in
/-- The scalar units `𝔸ˣ` of an algebra `A` over the adeles of `K`, as a subgroup of `Aˣ`. -/
noncomputable abbrev ideleScalars : Subgroup Aˣ :=
  (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range

/-- The units of `D` whose image in `D(𝔸)` is an idele are the units of `K`. -/
theorem comap_unitsMap_ideleScalars (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    (ideleScalars K A).comap (Units.map (f : D →* A)) =
      (Units.map (algebraMap K D : K →* D)).range := by
  cases subsingleton_or_nontrivial D
  · exact Subsingleton.elim _ _
  have hinj : Function.Injective f := hf.injective_of_flat
  have h (x : Kˣ) : Units.map (f : D →* A) (Units.map (algebraMap K D : K →* D) x) =
      Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A) (Units.map (algebraMap K 𝔸[K] : K →* 𝔸[K]) x) :=
    Units.ext <| by simp [← IsScalarTower.algebraMap_apply]
  ext d
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨_, hx ▸ (h x).symm⟩⟩
  obtain ⟨x, rfl⟩ := hf.exists_unitsMap_algebraMap_eq ⟨d, hz.symm⟩
  exact ⟨x, Units.map_injective (f := (f : D →* A)) hinj ((h x).trans hz)⟩

/-- The image of the centralizer of `g ∈ Dˣ` has finite index in the centralizer of the class of `g`
in `Dˣ / Kˣ`. -/
theorem isFiniteRelIndex_map_centralizer_comap_ideleScalars [FiniteDimensional K D]
    (hf : IsBaseChange 𝔸[K] f.toLinearMap) (g : Dˣ) :
    ((centralizer {g}).map (QuotientGroup.mk'
      ((ideleScalars K A).comap (Units.map (f : D →* A))))).IsFiniteRelIndex
      (centralizer {(g : Dˣ ⧸ (ideleScalars K A).comap (Units.map (f : D →* A)))}) := by
  have h (N : Subgroup Dˣ) [N.Normal] (hN : N = (Units.map (algebraMap K D : K →* D)).range) :
      ((centralizer {g}).map (QuotientGroup.mk' N)).IsFiniteRelIndex
        (centralizer {(g : Dˣ ⧸ N)}) := by
    subst hN
    infer_instance
  exact h _ (comap_unitsMap_ideleScalars hf)

/-- `𝔸ˣ` is closed in `D(𝔸)ˣ`. -/
theorem isClosed_ideleScalars [TopologicalSpace A] [IsModuleTopology 𝔸[K] A] [T2Space A]
    (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    IsClosed (ideleScalars K A : Set Aˣ) :=
  have : Module.Free 𝔸[K] A := .of_basis (hf.basis (Basis.ofVectorSpace K D))
  IsModuleTopology.isClosed_range_unitsMap_algebraMap _ _

variable [IsDomain D] [FiniteDimensional K D] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] (hf : IsBaseChange 𝔸[K] f.toLinearMap)
  (ρ : Measure (orbitRel.Quotient (unitsMulIdeles f) Aˣ))

include hf

omit [IsDomain D] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
/-- The image of `Dˣ` in `D(𝔸)ˣ / 𝔸ˣ` is discrete. -/
theorem discreteTopology_range_mapQuotientComap_unitsMap :
    DiscreteTopology ((Units.map (f : D →* A)).mapQuotientComap (ideleScalars K A)).range := by
  have := hf.isTopologicalRing
  have := hf.t2Space
  have := hf.locallyCompactSpace
  have : Countable D := Countable.of_moduleFinite (R := K)
  have : Countable Dˣ := Units.val_injective.countable
  have : IsClosed (ideleScalars K A : Set Aˣ) := isClosed_ideleScalars hf
  exact MonoidHom.discreteTopology_range_mapQuotientComap _ _ (isClosed_unitsMulIdeles hf)

/-- Every nonzero finite right invariant measure on `Dˣ 𝔸ˣ \ D(𝔸)ˣ` corresponds to the quotient
measure of a Haar measure on `D(𝔸)ˣ / 𝔸ˣ` by the counting measure on the image of `Dˣ`. Such
measures exist by `TauCeti.GlobalNumberFields.exists_smulInvariantMeasure_unitsMulIdeles`. -/
theorem exists_isHaarMeasure_measurePreserving_unitsMulIdeles
    [SMulInvariantMeasure Aˣᵐᵒᵖ (orbitRel.Quotient (unitsMulIdeles f) Aˣ) ρ]
    [IsFiniteMeasure ρ] [NeZero ρ] :
    ∃ μ : Measure (Aˣ ⧸ ideleScalars K A), μ.IsHaarMeasure ∧
      MeasurePreserving ((Units.map (f : D →* A)).orbitRelQuotientMk _) ρ
        ((count : Measure ((Units.map (f : D →* A)).mapQuotientComap _).range).quotientMeasure
          μ) := by
  have := hf.isTopologicalRing
  have := hf.t2Space
  have := hf.locallyCompactSpace
  have := hf.secondCountableTopology
  have : IsClosed (ideleScalars K A : Set Aˣ) := isClosed_ideleScalars hf
  have := discreteTopology_range_mapQuotientComap_unitsMap hf
  exact MonoidHom.exists_isHaarMeasure_measurePreserving_orbitRelQuotientMk _ ρ

variable {ρ} {μ : Measure (Aˣ ⧸ ideleScalars K A)} [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

/-- **The geometric side of the trace formula of a division algebra with a central character.** Let
`F` be a continuous function on `D(𝔸)ˣ` of compact support modulo `𝔸ˣ` that is invariant under `Kˣ`,
for instance one that transforms under `𝔸ˣ` by a character that is trivial on `Kˣ`. Let the measure
`ρ` on `Dˣ 𝔸ˣ \ D(𝔸)ˣ` correspond to the Haar measure `μ` on `D(𝔸)ˣ / 𝔸ˣ`. Choose a representative
`γ c ∈ Dˣ` of each conjugacy class `c` of `Dˣ / Kˣ`, and a Haar measure on the quotient by `𝔸ˣ` of
its centralizer in `D(𝔸)ˣ`. The integral with respect to `ρ` of the sum of `F (x⁻¹ δ x)` over
`δ ∈ Dˣ / Kˣ` is the unconditionally convergent sum over `c` of the inverse of the index of the
image of the centralizer of `γ c` in the centralizer of its class, times the volume of the
centralizer, times the integral of `F (x⁻¹ (γ c) x)`. -/
theorem hasSum_orbitalIntegral_unitsMulIdeles
    (hρ : MeasurePreserving ((Units.map (f : D →* A)).orbitRelQuotientMk (ideleScalars K A)) ρ
      ((count : Measure
        ((Units.map (f : D →* A)).mapQuotientComap (ideleScalars K A)).range).quotientMeasure μ))
    {F : Aˣ → E} (hFc : Continuous F)
    (hF : ∀ δ, Units.map (f : D →* A) δ ∈ ideleScalars K A →
      ∀ x, F (Units.map (f : D →* A) δ * x) = F x)
    (hFK : ∃ C, IsCompact C ∧ Function.support F ⊆ C * (ideleScalars K A : Set Aˣ))
    {γ : ConjClasses (Dˣ ⧸ (ideleScalars K A).comap (Units.map (f : D →* A))) → Dˣ}
    (hγ : ∀ c, ConjClasses.mk ↑(γ c) = c)
    (η : ∀ c, Measure ((centralizer {Units.map (f : D →* A) (γ c)}).map
      (QuotientGroup.mk' (ideleScalars K A)))) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦
        (((centralizer {γ c}).map (QuotientGroup.mk'
            ((ideleScalars K A).comap (Units.map (f : D →* A))))).relIndex
          (centralizer {(γ c : Dˣ ⧸ (ideleScalars K A).comap (Units.map (f : D →* A)))}) : ℝ)⁻¹ •
        (covolume (((Units.map (f : D →* A)).mapQuotientComap (ideleScalars K A)).range.subgroupOf
            ((centralizer {Units.map (f : D →* A) (γ c)}).map
              (QuotientGroup.mk' (ideleScalars K A))))
          ((centralizer {Units.map (f : D →* A) (γ c)}).map
            (QuotientGroup.mk' (ideleScalars K A))) (η c)).toReal •
          ∫ x, (Units.map (f : D →* A)).orbitalIntegrand
            (range_unitsMap_algebraMap_le_center 𝔸[K] A) F hF (γ c) x ∂(η c).cutoffMeasure μ)
      (∫ q, ∑' δ, (Units.map (f : D →* A)).orbitalIntegrand
        (range_unitsMap_algebraMap_le_center 𝔸[K] A) F hF δ (q.out : Aˣ) ∂ρ) := by
  have := hf.isTopologicalRing
  have := hf.t2Space
  have := hf.locallyCompactSpace
  have := hf.secondCountableTopology
  have : IsClosed (ideleScalars K A : Set Aˣ) := isClosed_ideleScalars hf
  have := discreteTopology_range_mapQuotientComap_unitsMap hf
  have := compactSpace_orbitRelQuotient_range_unitsMap_sup_range_algebraMap hf
  have hinj : Function.Injective (Units.map (f : D →* A)) :=
    Units.map_injective (f := (f : D →* A)) hf.injective_of_flat
  have h_comap (d : Dˣ) : (centralizer {Units.map (f : D →* A) d}).comap (Units.map (f : D →* A)) =
      centralizer {d} := by
    rw [← Set.image_singleton, comap_centralizer_image_of_injective hinj]
  have (c : ConjClasses (Dˣ ⧸ (ideleScalars K A).comap (Units.map (f : D →* A)))) :
      (((centralizer {Units.map (f : D →* A) (γ c)}).comap (Units.map (f : D →* A))).map
      (QuotientGroup.mk' ((ideleScalars K A).comap (Units.map (f : D →* A))))).IsFiniteRelIndex
      (centralizer {(γ c : Dˣ ⧸ (ideleScalars K A).comap (Units.map (f : D →* A)))}) := by
    rw [h_comap]
    exact isFiniteRelIndex_map_centralizer_comap_ideleScalars hf (γ c)
  have h := (Units.map (f : D →* A)).hasSum_orbitalIntegral_integral_out hρ
    (range_unitsMap_algebraMap_le_center 𝔸[K] A) hF hFc hFK hγ
    (T := fun c ↦ centralizer {Units.map (f : D →* A) (γ c)})
    (fun c ↦ Set.isClosed_centralizer _) (fun c ↦
      (range_unitsMap_algebraMap_le_center 𝔸[K] A).trans (center_le_centralizer _))
    (fun _ ↦ le_rfl) η
  simpa only [h_comap] using h

end TauCeti.GlobalNumberFields
