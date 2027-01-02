/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.ResidueOverN

/-!
# The additive character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S`

Let `E` be a CM field with a Weil datum `W`, `S` a finite set of finite places of `E` and `N` a
natural number. The character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S`
(`TauCeti.WeilData.residueAddChar`) evaluates the self-dual character `ψ₀` of the finite adeles
of `W` at minus the finite adele `c / N` (`TauCeti.residueOverN`). For `N > 0` it is additive
since the carries of `c_w + c'_w` form an integral adele, on which `ψ₀` is trivial; for `N = 0`
the finite adele `c / N` is `0` and the character is trivial.

## Main definitions

* `TauCeti.WeilData.residueAddChar`: the additive character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S`.

## Provenance

Adapted from the use of `New.IsSplitLevel.psiN` and `selfDualAddChar` in
`grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The additive character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S` for a finite set `S` of finite places,
where `ψ₀` is the self-dual character of the finite adeles and `c / N` is the finite adele
`TauCeti.residueOverN`. For `N > 0` the component of `c / N` is `c_w / N` at `w ∈ S`, `c_w` read
in `[0, N)`, and `0` elsewhere; the character is additive since the carries of `c_w + c'_w` form an
integral adele, on which `ψ₀` is trivial. For `N = 0` the finite adele `c / N` is `0` and the
character is trivial. -/
def residueAddChar (S : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) : AddChar (S → ZMod N) ℂ where
  toFun c := W.selfDualAddChar (-residueOverN S N c)
  map_zero_eq_one' := by simp
  map_add_eq_mul' c c' := by
    rw [show -residueOverN S N (c + c') = -residueOverN S N c + -residueOverN S N c' +
        (residueOverN S N c + residueOverN S N c' - residueOverN S N (c + c')) by abel,
      AddChar.map_add_eq_mul,
      W.selfDualAddChar_eq_one_of_mem (residueOverN_add_sub_mem_integralAdeles c c'), mul_one,
      AddChar.map_add_eq_mul, Circle.coe_mul]

/-- The defining formula of the character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S`. -/
@[simp]
theorem residueAddChar_apply (S : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (c : S → ZMod N) :
    W.residueAddChar S N c = W.selfDualAddChar (-residueOverN S N c) :=
  (rfl)

end TauCeti.WeilData
