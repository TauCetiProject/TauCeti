/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Semilocal
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.Topology.Algebra.Group.Equiv.Pi

/-!
# Local units at split primes

For a number field `K` and a completely split prime `p`, the local units form
a product of copies of `ℤ_[p]ˣ`, one for each place above `p`. In degree two this gives two copies.
The identification uses `PadicIntegralAlgebra.semilocalEquivPiPadicInt`.

Adapted from the Tau Ceti contributors' formalization of local units in
[Tau Ceti #65190](https://github.com/TauCetiProject/TauCeti/pull/65190).
-/

public noncomputable section

open NumberField
open scoped AdicCompletionExtension
open TauCeti.NumberField.PadicIntegralAlgebra

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- At a completely split prime the local units are a product of copies of
`ℤ_[p]ˣ`, one for each place over `p`. -/
def equivPiPadicIntUnitsOfSplit
    (hs : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K) :
    LocalUnitsAt (𝓞 K) K p ≃ₜ* (PrimesDividingNat (𝓞 K) p → ℤ_[p]ˣ) :=
  let e := PrimesDividingNat.equivLiesOver (𝓞 K) p
  let split := semilocalEquivPiPadicInt K p fun w ↦
    mul_eq_one.mpr <|
      Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal
        w.val.asIdeal (by
          rw [Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := ℤ) ⟨p, Fact.out⟩,
            RingOfIntegers.rank, hs])
  let units := Units.mapContinuousMulEquiv
    { split.toAlgEquiv.toMulEquiv, split.toHomeomorph with }
  let coords := (ContinuousMulEquiv.piCongrLeft (fun _ ↦ ℤ_[p]ˣ) e).symm
  (padicIntegralAlgebraUnitsEquiv K p).trans <|
    units.trans <| ContinuousMulEquiv.piUnits.trans coords

section

attribute [local instance] PrimesDividingNat.liesOver

variable (hs : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K)

/-- The local image of a split coordinate is the original local unit. -/
@[simp]
theorem algebraMap_equivPiPadicIntUnitsOfSplit_apply (u : LocalUnitsAt (𝓞 K) K p)
    (w : PrimesDividingNat (𝓞 K) p) :
    algebraMap ℤ_[p] (w.val.adicCompletionIntegers K)
      (equivPiPadicIntUnitsOfSplit hs u w).val = (u w).val := by
  simp only [equivPiPadicIntUnitsOfSplit, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.piCongrLeft_symm_apply, ContinuousMulEquiv.val_piUnits_apply,
    Units.mapContinuousMulEquiv_apply, Units.coe_map, MonoidHom.coe_ofClass,
    ContinuousMulEquiv.coe_toMulEquiv]
  rw [PrimesDividingNat.equivLiesOver_apply]
  -- The multiplicative equivalence has the same forward map as the algebra equivalence.
  exact (algebraMap_semilocalEquivPiPadicInt_apply K p _ _ ⟨w.val, w.liesOver⟩).trans
    (semilocalEquiv_padicIntegralAlgebraUnitsEquiv_apply u w)

/-- The inverse comparison sends each `p`-adic unit into its local factor. -/
@[simp] theorem equivPiPadicIntUnitsOfSplit_symm_apply
    (u : PrimesDividingNat (𝓞 K) p → ℤ_[p]ˣ)
    (w : PrimesDividingNat (𝓞 K) p) :
    ((equivPiPadicIntUnitsOfSplit hs).symm u w).val =
      algebraMap ℤ_[p] (w.val.adicCompletionIntegers K) (u w).val := by
  rw [← algebraMap_equivPiPadicIntUnitsOfSplit_apply hs, ContinuousMulEquiv.apply_symm_apply]

end

/-- At a split prime of a quadratic field the two local factors are both `ℤ_[p]ˣ`. -/
theorem nonempty_continuousMulEquiv_prod_padicInt_units_of_split (hK : Module.finrank ℚ K = 2)
    (hs : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = 2) :
    Nonempty (LocalUnitsAt (𝓞 K) K p ≃ₜ* ℤ_[p]ˣ × ℤ_[p]ˣ) := by
  let e := equivPiPadicIntUnitsOfSplit (hs.trans hK.symm)
  have hc : Nat.card (PrimesDividingNat (𝓞 K) p) = 2 := card_primesDividingNat.trans hs
  let b := Finite.equivFinOfCardEq hc
  let coords := (ContinuousMulEquiv.piCongrLeft (fun _ ↦ ℤ_[p]ˣ) b.symm).symm
  exact ⟨e.trans <| coords.trans <| .mk' Homeomorph.finTwoArrow fun _ _ ↦ by
    simp only [Homeomorph.finTwoArrow_apply, Pi.mul_apply, Prod.mk_mul_mk]⟩

end TauCeti.GlobalNumberFields.LocalUnitsAt
