/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.NumberTheory.NumberField.CMField.SplitIdele

/-!
# Period of scalar translations at row congruence levels

A row congruence requires a scalar to be `1` in the residue field, even though it
only prescribes one row of the residue matrix. A norm-one idele supported at a split
pair therefore has its full residue period at a level that tests one place of the pair.
This period sets the length of the cyclic norm on forms of that level.

The scalar period is the one in `New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff`,
`grh/src/New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]

/-- If the residue orders of an integral idele at the other tested places divide its residue
order at `w`, the scalar of `z ^ k` fixes the marked row at every tested place exactly when `k`
is divisible by the residue order at `w`. -/
theorem scalar_pow_mem_row_level_iff_orderOf_dvd (w : HeightOneSpectrum (𝓞 E))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hw : w ∈ S) (i : ι) {z : integralUnits (𝓞 E) E}
    (hz : ∀ v ∈ S, v ≠ w → orderOf (v.integralUnitsReduction z) ∣
      orderOf (w.integralUnitsReduction z)) (k : ℕ) :
    (∀ v ∈ S, GeneralLinearGroup.scalar ι (v.integralUnitsReduction (z ^ k)) ∈
      TauCeti.columnRowFixingSubgroup _ ∅ {i}) ↔ orderOf (w.integralUnitsReduction z) ∣ k := by
  have hrow : ((∅ : Set ι) ∪ {i}).Nonempty := ⟨i, by simp⟩
  simp only [TauCeti.scalar_mem_columnRowFixingSubgroup_iff hrow]
  simp only [map_pow, ← orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun h ↦ h w hw, fun h v hv ↦ ?_⟩
  by_cases hvw : v = w
  · subst v
    exact h
  exact (hz v hv hvw).trans h

/-- There is an integral norm-one idele, trivial away from `w` and its conjugate, for which the
row congruences at all places in `S` detect exactly the multiples of `Nm(w) - 1`. Here `S`
contains `w` but not its conjugate. -/
theorem exists_unitary_integral_idele_row_period [IsCMField E] (w : HeightOneSpectrum (𝓞 E))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hw : w ∈ S) (hc : w.conjPlace ∉ S) (i : ι) :
    ∃ z : integralUnits (𝓞 E) E, (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → unitsProj E v z = 1) ∧
      ∀ k : ℕ, (∀ v ∈ S, GeneralLinearGroup.scalar ι (v.integralUnitsReduction (z ^ k)) ∈
        TauCeti.columnRowFixingSubgroup _ ∅ {i}) ↔ (Ideal.absNorm w.asIdeal - 1) ∣ k := by
  obtain ⟨z, hunit, hs, horder⟩ :=
    w.exists_unitary_integral_idele_residue_generator (fun e ↦ hc (e.symm ▸ hw))
  refine ⟨z, hunit, hs, fun k ↦ ?_⟩
  rw [← horder]
  refine w.scalar_pow_mem_row_level_iff_orderOf_dvd hw i (fun v hv hvw ↦ ?_) k
  have hvc : v ≠ w.conjPlace := fun e ↦ hc (e ▸ hv)
  have hred : v.integralUnitsReduction z = 1 := by
    simpa using v.integralUnitsReduction_eq_of_unitsProj_eq z 1 (by simpa using hs v hvw hvc)
  simp [hred]

end IsDedekindDomain.HeightOneSpectrum
