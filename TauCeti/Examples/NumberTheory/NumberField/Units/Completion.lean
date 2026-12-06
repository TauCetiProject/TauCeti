/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Units
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.Completion

/-!
# Tests of the `p`-adic completion of global units and `S`-units

* For a number field `F`, the `p`-adic completion of the global units `(𝓞 F)ˣ` injects into that
  of `Fˣ`, and so does the completion of the `S`-units; for finite `S` the latter is
  `ℤ_[p] ⊗ Set.unit S F`.
* Over `ℚ` with `p = 2`, the class of `-1` survives in the `2`-adic completion of `ℚˣ`, since `-1`
  is not a square in `ℚ`: discarding the torsion of the units would give the wrong completion.
* Over `ℚ` with `p` odd, the `p`-adic completion of the units `{±1}` of `ℤ` is zero, since every
  unit is its own `p`-th power.
-/

open IsDedekindDomain NumberField
open scoped TensorProduct

namespace TauCeti.Examples

variable (p : ℕ)

/-- The `p`-adic completion of the global units of a number field injects into that of `Fˣ`. -/
example (F : Type*) [Field F] [NumberField F] :
    Function.Injective (AdicCompletion.map (Ideal.span {(p : ℤ)})
      (MonoidHom.toAdditive (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F))).toIntLinearMap) :=
  IsIntegrallyClosedIn.adicCompletion_map_units_injective _

/-- The `p`-adic completion of the `S`-units of a number field injects into that of `Fˣ`. -/
example (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (AdicCompletion.map (Ideal.span {(p : ℤ)})
      (MonoidHom.toAdditive (S.unit F).subtype).toIntLinearMap) :=
  Set.adicCompletion_map_unit_injective S F _

/-- For finite `S`, the `p`-adic completion of the `S`-units of a number field is
`ℤ_[p] ⊗ Set.unit S F`. -/
noncomputable example [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] :
    ℤ_[p] ⊗[ℤ] Additive (S.unit F) ≃ₗ[ℤ]
      AdicCompletion (Ideal.span {(p : ℤ)}) (Additive (S.unit F)) :=
  PadicInt.tensorAdicCompletionEquiv p _

/-- The class of `-1` in the `2`-adic completion of `ℚˣ` is nonzero: `-1` is not a square. -/
example : AdicCompletion.of (Ideal.span {(2 : ℤ)}) (Additive ℚˣ) (Additive.ofMul (-1)) ≠ 0 := by
  intro h
  rw [← LinearMap.mem_ker, AdicCompletion.ker_of_span_singleton, Submodule.mem_iInf] at h
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp (h 1)
  have hy' : ((y.toMul : ℚˣ) : ℚ) ^ 2 = -1 := by
    simpa using congr(((Additive.toMul $hy : ℚˣ) : ℚ))
  nlinarith [sq_nonneg ((y.toMul : ℚˣ) : ℚ)]

/-- For odd `p`, the `p`-adic completion of the units `{±1}` of `ℤ` is zero. -/
example (hp : Odd p) : Subsingleton (AdicCompletion (Ideal.span {(p : ℤ)}) (Additive ℤˣ)) := by
  refine ⟨fun x y ↦ AdicCompletion.ext fun n ↦ ?_⟩
  suffices h : (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ (Additive ℤˣ)) = ⊤ by
    have : Subsingleton (Additive ℤˣ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ :
        Submodule ℤ (Additive ℤˣ))) := by
      rw [h]
      infer_instance
    exact Subsingleton.elim _ _
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, eq_top_iff]
  intro u _
  refine (Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨u, trivial, ?_⟩
  apply Additive.toMul.injective
  rw [toMul_zsmul, ← Nat.cast_pow, zpow_natCast, Int.units_pow_eq_pow_mod_two,
    Nat.odd_iff.mp (hp.pow (n := n)), pow_one]

end TauCeti.Examples
