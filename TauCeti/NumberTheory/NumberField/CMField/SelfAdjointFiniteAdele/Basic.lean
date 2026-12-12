/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
public import TauCeti.Topology.Algebra.Star.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator

/-!
# The self-adjoint finite adeles of a CM field and their dual lattice

Let `E` be a CM field with finite adeles `𝔸_f`, integral finite adeles `Ô`, complex conjugation
`z ↦ star z` (the star structure `NumberField.IsCMField.instStarRingFiniteAdeleRing`) and standard
finite character `ψ_f` (`TauCeti.GlobalNumberFields.finiteAdeleAddChar`). The *self-adjoint finite
adeles* `𝔸_f⁺ = {z ∈ 𝔸_f : star z = z}` are Mathlib's `selfAdjoint 𝔸ᶠ[E]`; they play the part of the
finite adeles of the maximal totally real subfield `E⁺`. They form a closed subgroup of `𝔸_f`
(Mathlib's `isClosed_setOfPred_isSelfAdjoint`), hence a locally compact, second countable abelian
group.

The *dual lattice* `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}` (`TauCeti.selfAdjointFiniteAdeleDual`) is the
trace on `𝔸_f⁺` of the annihilator of `Ô` under `ψ_f`, which is the finite adelic ideal `𝔇⁻¹Ô` of
the inverse different (`TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff`). So
`𝔡` is a compact open subgroup of `𝔸_f⁺`, and it normalises a Haar measure on `𝔸_f⁺`: the measure
`TauCeti.selfAdjointFiniteAdeleHaar` with `vol(𝔡) = 1`. It is regular, so, as `𝔸_f⁺` is abelian,
Mathlib's `MeasureTheory.Measure.IsAddHaarMeasure.isNegInvariant_of_regular` makes it invariant
under negation.

This is the measure of the variable `z` of the Fourier integrals over `𝔸_f⁺` that define the
density of a function at a norm of the standard hermitian form (`TauCeti.normDensity`).

## Main declarations

* `TauCeti.selfAdjointFiniteAdeleDual`: the dual lattice `𝔡`, with
  `TauCeti.mem_selfAdjointFiniteAdeleDual_iff_mem_finiteAdelicIdeal`,
  `TauCeti.isOpen_selfAdjointFiniteAdeleDual` and `TauCeti.isCompact_selfAdjointFiniteAdeleDual`.
* `TauCeti.finiteAdeleAddChar_inv_two_smul_mul_eq_one`: if `Ô` has an element of trace one,
  `ψ_f(b s / 2) = 1` for `b ∈ 𝔡` and every self-adjoint `s ∈ Ô`.
* `TauCeti.selfAdjointFiniteAdeleHaar`: the Haar measure of `𝔸_f⁺` with `vol(𝔡) = 1`
  (`TauCeti.selfAdjointFiniteAdeleHaar_selfAdjointFiniteAdeleDual`), characterised among the
  Haar measures by this normalisation
  (`Measure.eq_selfAdjointFiniteAdeleHaar_of_apply_selfAdjointFiniteAdeleDual_eq_one`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), §4.1.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields Topology TopologicalSpace
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- The **dual lattice** `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}` of the self-adjoint finite adeles of a CM
field: the trace on `𝔸_f⁺` of the annihilator of the integral finite adeles `Ô` under the pairing
`(u, z) ↦ ψ_f (u z)`, that is, the self-adjoint finite adeles `z` with `ψ_f (z u) = 1` for every
integral finite adele `u`. -/
def selfAdjointFiniteAdeleDual : AddSubgroup (selfAdjoint 𝔸ᶠ[E]) :=
  ((integralAdeles (𝓞 E) E).toSubring.toAddSubgroup.characterAnnihilator (finiteAdeleAddChar E)
    (LinearMap.mul 𝔸ᶠ[E] 𝔸ᶠ[E])).comap (selfAdjoint 𝔸ᶠ[E]).subtype

variable {E}

/-- A self-adjoint finite adele `z` lies in the dual lattice `𝔡` exactly when `ψ_f (z u) = 1` for
every integral finite adele `u`. -/
theorem mem_selfAdjointFiniteAdeleDual_iff {z : selfAdjoint 𝔸ᶠ[E]} :
    z ∈ selfAdjointFiniteAdeleDual E ↔
      ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E ((z : 𝔸ᶠ[E]) * u) = 1 := by
  simp_rw [selfAdjointFiniteAdeleDual, AddSubgroup.mem_comap, AddSubgroup.mem_characterAnnihilator,
    LinearMap.mul_apply', mul_comm]
  rfl

/-- A self-adjoint finite adele lies in the dual lattice `𝔡` exactly when it lies in the finite
adelic ideal `𝔇⁻¹Ô` of the inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1`. -/
theorem mem_selfAdjointFiniteAdeleDual_iff_mem_finiteAdelicIdeal {z : selfAdjoint 𝔸ᶠ[E]} :
    z ∈ selfAdjointFiniteAdeleDual E ↔
      (z : 𝔸ᶠ[E]) ∈ finiteAdelicIdeal (Units.mk0 (FractionalIdeal.dual ℤ ℚ 1)
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) :=
  mem_selfAdjointFiniteAdeleDual_iff.trans (forall_finiteAdeleAddChar_mul_eq_one_iff (z : 𝔸ᶠ[E]))

/-- The dual lattice `𝔡` is the preimage in `𝔸_f⁺` of the finite adelic ideal of the inverse
different. -/
theorem coe_selfAdjointFiniteAdeleDual :
    (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])) =
      Subtype.val ⁻¹' (finiteAdelicIdeal (R := 𝓞 E) (K := E)
        (Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) :
          Set 𝔸ᶠ[E]) :=
  Set.ext fun _ ↦ mem_selfAdjointFiniteAdeleDual_iff_mem_finiteAdelicIdeal

/-- If the integral finite adeles `Ô` of a CM field contain an element `τ` with
`τ + star τ = 1`, then `ψ_f(b s / 2) = 1` for every `b` in the dual lattice
`𝔡 = {b ∈ 𝔸_f⁺ : ψ_f(bÔ) = 1}` and every self-adjoint `s ∈ Ô`. -/
theorem finiteAdeleAddChar_inv_two_smul_mul_eq_one
    (hτ : ∃ τ ∈ integralAdeles (𝓞 E) E, τ + star τ = 1)
    {b : selfAdjoint 𝔸ᶠ[E]} (hb : b ∈ selfAdjointFiniteAdeleDual E)
    {s : 𝔸ᶠ[E]} (hs : s ∈ integralAdeles (𝓞 E) E) (hss : IsSelfAdjoint s) :
    finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * s)) = 1 := by
  obtain ⟨τ, hτO, hτ1⟩ := hτ
  -- `b s / 2 = a + star a` with `a = b τ s / 2`, so `ψ_f(b s / 2) = ψ_f(a)² = ψ_f(b (τ s))`
  set a : 𝔸ᶠ[E] := (2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (τ * s))
  have hstar : star a = (2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star τ * s)) := by
    simp only [a, star_smul, star_mul, b.property.star_eq, hss.star_eq, star_inv₀, star_ofNat]
    congr 1
    ring
  have hsplit : (2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * s) = a + star a := by
    rw [hstar, ← smul_add]
    congr 1
    linear_combination (-((b : 𝔸ᶠ[E]) * s)) * hτ1
  have hdouble : a + a = (b : 𝔸ᶠ[E]) * (τ * s) := by
    simp only [a]
    module
  rw [hsplit, AddChar.map_add_eq_mul, finiteAdeleAddChar_star, ← AddChar.map_add_eq_mul, hdouble]
  exact mem_selfAdjointFiniteAdeleDual_iff.mp hb _ (mul_mem hτO hs)

variable (E)

/-- The dual lattice `𝔡` is open in the self-adjoint finite adeles. -/
theorem isOpen_selfAdjointFiniteAdeleDual :
    IsOpen (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])) := by
  rw [selfAdjointFiniteAdeleDual, AddSubgroup.coe_comap]
  exact (AddSubgroup.isOpen_characterAnnihilator isCompact_integralAdeles
    ((continuous_finiteAdeleAddChar.comp continuous_mul).congr fun _ ↦ by simp)).preimage
      continuous_subtypeVal

/-- The dual lattice `𝔡` is compact. -/
theorem isCompact_selfAdjointFiniteAdeleDual :
    IsCompact (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])) := by
  rw [coe_selfAdjointFiniteAdeleDual]
  exact (isClosed_setOfPred_isSelfAdjoint (α := 𝔸ᶠ[E])).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage (Units.isCompact_finiteAdelicIdeal _)

/-- The dual lattice `𝔡`, as a compact subset of `𝔸_f⁺` with nonempty interior. -/
def selfAdjointFiniteAdeleDualPositiveCompacts : PositiveCompacts (selfAdjoint 𝔸ᶠ[E]) where
  carrier := selfAdjointFiniteAdeleDual E
  isCompact' := isCompact_selfAdjointFiniteAdeleDual E
  interior_nonempty' := by
    rw [(isOpen_selfAdjointFiniteAdeleDual E).interior_eq]
    exact ⟨0, zero_mem _⟩

/-- The underlying set of `selfAdjointFiniteAdeleDualPositiveCompacts` is the dual lattice. -/
@[simp]
theorem coe_selfAdjointFiniteAdeleDualPositiveCompacts :
    (selfAdjointFiniteAdeleDualPositiveCompacts E : Set (selfAdjoint 𝔸ᶠ[E])) =
      selfAdjointFiniteAdeleDual E :=
  (rfl)

/-- The **Haar measure of the self-adjoint finite adeles** `𝔸_f⁺` of a CM field normalised by
`vol(𝔡) = 1` for the dual lattice `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}`. -/
def selfAdjointFiniteAdeleHaar : Measure (selfAdjoint 𝔸ᶠ[E]) :=
  addHaarMeasure (selfAdjointFiniteAdeleDualPositiveCompacts E)

/-- The Haar measure of `𝔸_f⁺` is Mathlib's Haar measure normalised by the compact set `𝔡`. -/
theorem selfAdjointFiniteAdeleHaar_def :
    selfAdjointFiniteAdeleHaar E = addHaarMeasure (selfAdjointFiniteAdeleDualPositiveCompacts E) :=
  (rfl)

instance : (selfAdjointFiniteAdeleHaar E).IsAddHaarMeasure := by
  rw [selfAdjointFiniteAdeleHaar_def]
  exact isAddHaarMeasure_addHaarMeasure _

instance : (selfAdjointFiniteAdeleHaar E).Regular := by
  rw [selfAdjointFiniteAdeleHaar_def]
  exact regular_addHaarMeasure

/-- The dual lattice `𝔡` has measure one. -/
@[simp]
theorem selfAdjointFiniteAdeleHaar_selfAdjointFiniteAdeleDual :
    selfAdjointFiniteAdeleHaar E (selfAdjointFiniteAdeleDual E) = 1 := by
  rw [selfAdjointFiniteAdeleHaar_def, ← coe_selfAdjointFiniteAdeleDualPositiveCompacts]
  exact addHaarMeasure_self

end TauCeti

open TauCeti

namespace MeasureTheory.Measure

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A left invariant measure on `𝔸_f⁺` giving the dual lattice `𝔡` measure one is the Haar
measure `selfAdjointFiniteAdeleHaar`. -/
theorem eq_selfAdjointFiniteAdeleHaar_of_apply_selfAdjointFiniteAdeleDual_eq_one
    (μ : Measure (selfAdjoint 𝔸ᶠ[E])) [μ.IsAddLeftInvariant]
    (hμ : μ (selfAdjointFiniteAdeleDual E) = 1) : μ = selfAdjointFiniteAdeleHaar E := by
  have : μ.IsAddHaarMeasure := isAddHaarMeasure_of_isCompact_nonempty_interior μ _
    (isCompact_selfAdjointFiniteAdeleDual E)
    (selfAdjointFiniteAdeleDualPositiveCompacts E).interior_nonempty (by simp [hμ]) (by simp [hμ])
  exact ((addHaarMeasure_eq_iff (selfAdjointFiniteAdeleDualPositiveCompacts E) μ).2 hμ).symm

end MeasureTheory.Measure
