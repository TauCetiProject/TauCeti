/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Basic

/-!
# Algebra maps on completed multiplicative groups

An algebra map `K → L` induces a homomorphism on the inverse limits of p-power unit classes.
This file constructs that homomorphism using `padicCompletionUnitsLift`, characterizes its
coordinates and its action on units, and bundles its linearity for the intrinsic p-adic
module structures. It is used to compare field restriction with the limit Kummer map.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) (K L : Type*)

variable [CommSemiring K] [CommSemiring L] [Algebra K L]

/-- The algebra map on completed multiplicative groups, as a homomorphism of groups.
Its `m`-th coordinate is the map on `p^m`-power classes induced by `Kˣ → Lˣ`. -/
def padicCompletionUnitsInclusion :
    ↑(padicCompletionUnits p K) →* ↑(padicCompletionUnits p L) :=
  padicCompletionUnitsLift p K L
    (fun m ↦ _root_.QuotientGroup.map _ _ (Units.map (algebraMap K L).toMonoidHom) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨Units.map (algebraMap K L).toMonoidHom a, by simp⟩))
    (fun m x ↦ by
      induction x using QuotientGroup.induction_on with
      | H a => simp)

/-- The coordinate of an included completed class is the class of the included unit. -/
theorem padicCompletionUnitsInclusion_apply_of_eq {x : ↑(padicCompletionUnits p K)}
    {m : ℕ} {a : Kˣ} (ha : x.val m = a) :
    (padicCompletionUnitsInclusion p K L x).val m =
      (Units.map (algebraMap K L).toMonoidHom a :
        Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) := by
  simp [padicCompletionUnitsInclusion, ha]

/-- Inclusion carries the canonical completed class of a unit to that of its image. -/
@[simp]
theorem padicCompletionUnitsInclusion_of (a : Kˣ) :
    padicCompletionUnitsInclusion p K L (padicCompletionUnitsOf p K a) =
      padicCompletionUnitsOf p L (Units.map (algebraMap K L).toMonoidHom a) := by
  ext m
  simpa only [padicCompletionUnitsOf_apply, QuotientGroup.mk'_apply] using
    padicCompletionUnitsInclusion_apply_of_eq p K L
      (x := padicCompletionUnitsOf p K a) (a := a) (by simp)

section Padic

variable [Fact p.Prime]

/-- Inclusion on multiplicative completions is linear for the intrinsic p-adic actions. -/
theorem padicCompletionUnitsInclusion_smul (a : ℤ_[p])
    (x : Additive ↑(padicCompletionUnits p K)) :
    Additive.ofMul (padicCompletionUnitsInclusion p K L (a • x).toMul) =
      a • Additive.ofMul (padicCompletionUnitsInclusion p K L x.toMul) := by
  apply Additive.toMul.injective
  ext m
  simp [padicCompletionUnitsInclusion, padicCompletionUnits_smul_apply, map_pow]

/-- The p-adic linear inclusion of completed multiplicative groups. -/
def padicCompletionUnitsInclusionLinear :
    Additive ↑(padicCompletionUnits p K) →ₗ[ℤ_[p]]
      Additive ↑(padicCompletionUnits p L) where
  toFun x := Additive.ofMul (padicCompletionUnitsInclusion p K L x.toMul)
  map_add' x y := map_mul (padicCompletionUnitsInclusion p K L) x.toMul y.toMul
  map_smul' := padicCompletionUnitsInclusion_smul p K L

/-- The linear inclusion has the underlying multiplicative inclusion. -/
@[simp]
theorem padicCompletionUnitsInclusionLinear_apply
    (x : Additive ↑(padicCompletionUnits p K)) :
    padicCompletionUnitsInclusionLinear p K L x =
      Additive.ofMul (padicCompletionUnitsInclusion p K L x.toMul) :=
  (rfl)

end Padic

end TauCeti
