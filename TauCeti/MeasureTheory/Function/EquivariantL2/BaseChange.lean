/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Units.BaseChange
public import TauCeti.MeasureTheory.Function.EquivariantL2.Basic
import TauCeti.Algebra.Algebra.Units.Hom

/-!
# Square integrable functions on the units of a base change with a central character

Let `D` be a nonzero algebra over a commutative ring `K`, free as a module, let `R` be a commutative
`K`-algebra with `K → R` injective, and let `A` be the base change of `D` to `R`. A unitary
character `ω` of `Rˣ` that is trivial on `Kˣ` extends to the unitary character `d z ↦ ω z` of the
group `Dˣ Rˣ` of products of a unit of `D` and a scalar unit over `R`. This file describes the
functions on `Aˣ` that represent the elements of the space `TauCeti.EquivariantL2` for this
character: they transform under `ω` for scalars, are invariant under `Dˣ`, and are square integrable
on `Dˣ Rˣ \ Aˣ`. For matrix algebras this is
`TauCeti.isEquivariantL2_centerMulRangeCharacter_iff`.

The main case is that of a division algebra `D` over a number field `K`, with adele ring `R`.

## Main results

* `TauCeti.isEquivariantL2_unitsMulScalarsCharacter_iff`: the description of these functions.
-/

public section

open MeasureTheory MulAction

namespace TauCeti

variable {𝕜 K R D A E : Type*} [RCLike 𝕜] [CommRing K] [CommRing R] [Algebra K R]
  [FaithfulSMul K R] [Ring D] [Algebra K D] [Module.Free K D] [Nontrivial D] [Ring A]
  [Algebra R A] [Algebra K A] [IsScalarTower K R A]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [MeasurableSpace Aˣ] {f : D →ₐ[K] A}
  (hf : IsBaseChange R f.toLinearMap) {ω : Rˣ →* unitary 𝕜}
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K R : K →* R) x) = 1)
  {ρ : Measure (orbitRel.Quotient
    ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) Aˣ)}

/-- A function on `Aˣ` is square integrable modulo `Dˣ Rˣ` with character `d z ↦ ω z` exactly when
it is strongly measurable, transforms under `ω` for scalars, is invariant under `Dˣ`, and has square
integrable norm on the orbit space. -/
theorem isEquivariantL2_unitsMulScalarsCharacter_iff {φ : Aˣ → E} :
    IsEquivariantL2 (hf.unitsMulScalarsCharacter ω hω) ρ φ ↔
      StronglyMeasurable φ ∧
        (∀ (z : Rˣ) x, φ (Units.map (algebraMap R A : R →* A) z * x) = (ω z : 𝕜) • φ x) ∧
        (∀ (d : Dˣ) x, φ (Units.map (f : D →* A) d * x) = φ x) ∧
        MemLp (fun q ↦ ‖φ q.out‖) 2 ρ := by
  refine ⟨fun h ↦ ⟨h.stronglyMeasurable, fun z x ↦ ?_, fun d x ↦ ?_, h.memLp_norm⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, ?_, h₄⟩⟩
  · simpa [Subgroup.smul_def] using h.map_smul ⟨_, Subgroup.mem_sup_right ⟨z, rfl⟩⟩ x
  · simpa [Subgroup.smul_def] using h.map_smul ⟨_, Subgroup.mem_sup_left ⟨d, rfl⟩⟩ x
  · rintro ⟨g, hg⟩ x
    obtain ⟨_, ⟨d, rfl⟩, z, rfl⟩ := Subgroup.mem_sup_range_unitsMap_algebraMap_iff.1 hg
    simp [Subgroup.smul_def, mul_assoc, h₂, h₃]

end TauCeti
