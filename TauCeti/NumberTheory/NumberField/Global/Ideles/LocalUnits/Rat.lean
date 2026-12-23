/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Semilocal
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree

/-!
# Local units of the rationals

At a prime `p`, evaluation at the unique place of `ℚ` above `p` identifies the
local unit group with `ℤ_[p]ˣ`. This identification preserves the diagonal sign.
-/

public noncomputable section

open NumberField IsDedekindDomain
open TauCeti.NumberField.PadicIntegralAlgebra
open scoped AdicCompletionExtension

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable (p : ℕ) [Fact p.Prime]

/-- The unique rational place over a rational prime. -/
abbrev ratPrimePlace : Places ℚ p :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, Fact.out⟩ : Nat.Primes),
    (Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).dvd⟩

/-- There is just one component in the rational local unit group. -/
instance uniqueRatPrimePlace : Unique (Places ℚ p) where
  default := ratPrimePlace p
  uniq v := by
    apply Subtype.ext
    apply HeightOneSpectrum.asIdeal_dvd_asIdeal_iff.mp
    rw [Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, Fact.out⟩]
    exact v.property

/-- Read a rational local unit at the unique place over `p`. -/
def ratLocalUnitsEquiv : LocalUnitsAt ℚ p ≃ₜ* ℤ_[p]ˣ :=
  (padicIntegralAlgebraUnitsEquiv ℚ p).trans (ratUnitsEquiv p)

/-- At the rational place over `p`, the completion equivalence is the scalar map. -/
theorem adicCompletionIntegersEquiv_ratPrimePlace_apply (a : ℤ_[p]) :
    letI := (ratPrimePlace p).liesOver
    PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes) a =
      algebraMap ℤ_[p] ((ratPrimePlace p).val.adicCompletionIntegers ℚ) a := by
  let w := ratPrimePlace p
  have := w.liesOver
  let E := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)
  simpa only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv] using
    DFunLike.congr_fun (PadicInt.ringHom_ext_of_continuous
      (f := E.toAlgEquiv.toRingEquiv.toRingHom)
      (g := algebraMap ℤ_[p] (w.val.adicCompletionIntegers ℚ))
      (map_continuous E) (continuous_algebraMap ℤ_[p] (w.val.adicCompletionIntegers ℚ))) a

/-- The rational identification reads the unit at the sole place over `p`. -/
@[simp] theorem ratLocalUnitsEquiv_apply (u : LocalUnitsAt ℚ p) :
    (ratLocalUnitsEquiv p u).val =
      (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).symm
        (u (ratPrimePlace p)).val := by
  let w := ratPrimePlace p
  have := w.liesOver
  rw [ratLocalUnitsEquiv, ContinuousMulEquiv.trans_apply, coe_ratUnitsEquiv_apply,
    ContinuousAlgEquiv.eq_symm_apply, adicCompletionIntegersEquiv_ratPrimePlace_apply,
    ← semilocalEquiv_algebraMap_padicInt ℚ p _ ⟨w.val, w.liesOver⟩,
    ← ratAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply,
    semilocalEquiv_padicIntegralAlgebraUnitsEquiv_apply]

/-- The inverse identification puts the given `p`-adic unit at that place. -/
@[simp] theorem ratLocalUnitsEquiv_symm_apply (u : ℤ_[p]ˣ) :
    ((ratLocalUnitsEquiv p).symm u (ratPrimePlace p)).val =
      PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes) u.val := by
  have h := congrArg Units.val ((ratLocalUnitsEquiv p).apply_symm_apply u)
  rw [ratLocalUnitsEquiv_apply] at h
  exact (ContinuousAlgEquiv.symm_apply_eq _).mp h

@[simp] theorem ratLocalUnitsEquiv_neg_one : ratLocalUnitsEquiv p (-1) = -1 :=
  Units.ext (by simp)

end TauCeti.GlobalNumberFields.LocalUnitsAt
