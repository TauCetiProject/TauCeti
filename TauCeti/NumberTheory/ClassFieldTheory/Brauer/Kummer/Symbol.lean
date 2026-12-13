/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Contraction
public import TauCeti.RingTheory.MilnorK.SteinbergPairing

/-!
# The Brauer symbol on `K₂` of a field

Let `K` be a field and `ζ ∈ K` a primitive `n`-th root of unity, so that `n` is invertible in `K`.
The Kummer-cup Brauer class `kummerBrauerClass ζ hζ a b` is the image in `Br K` of the cup product
of the Kummer classes of `a` and `b`, taken along the coefficient pairing `μₙ × μₙ → μₙ`,
`ζ ^ i, ζ ^ j ↦ ζ ^ (i j)`, selected by `ζ` (the root contraction `kummerContraction ζ hζ` on pure
tensors), followed by the inclusion `H²(K, μₙ) → Br K`. It is bimultiplicative and satisfies the
Steinberg relation, so it descends along the Matsumoto presentation `SymbolGroup K` of `K₂(K)` to
the **Brauer symbol**

`brauerSymbol ζ hζ : K₂(K) → Br K`,   `{a, b} ↦ kummerBrauerClass ζ hζ a b`,

with the first symbol entry as the first cup factor. Its values are `n`-torsion, so it factors
through `K₂(K)/n` (`brauerSymbolMod`), and it is the only additive map with these values on
symbols, on `K₂(K)` and on `K₂(K)/n` alike. Through the identification `brauerGroupEquivBr` of the
Brauer group of central simple algebras with `Br K`, it also gives an algebraic Brauer class
(`brauerSymbolClass`).

The Brauer symbol depends on `ζ`: if `ζ ^ k` is another primitive `n`-th root of unity and
`k l ≡ 1 [MOD n]`, then `β_(ζ ^ k) = l • β_ζ` (`brauerSymbol_pow_eq_nsmul`), that is, replacing `ζ`
by `ζ ^ u` multiplies the Brauer symbol by `u⁻¹` in `(ℤ/n)ˣ`. It is natural in field extensions
`L/K`, with the root transported to `L`: base change of Brauer classes after `β_ζ` is `β_ζ` of `L`
after `K₂(K) → K₂(L)` (`brBaseChange_brauerSymbol`).

## Main definitions

* `TauCeti.ClassFieldTheory.brauerSymbol`: the Brauer symbol `K₂(K) → Br K` of `ζ`.
* `TauCeti.ClassFieldTheory.brauerSymbolMod`: its factorization through `K₂(K)/n`.
* `TauCeti.ClassFieldTheory.brauerSymbolClass`: the Brauer symbol read in the Brauer group of
  central simple algebras.

## Main results

* `TauCeti.ClassFieldTheory.isSteinbergPairing_kummerBrauerClass`: the Kummer-cup Brauer class is
  a Steinberg pairing.
* `TauCeti.ClassFieldTheory.brauerSymbol_symbol`: `β_ζ {a, b} = kummerBrauerClass ζ hζ a b`.
* `TauCeti.ClassFieldTheory.nsmul_brauerSymbol_eq_zero`,
  `TauCeti.ClassFieldTheory.nsmul_brauerSymbolMod_eq_zero`: the Brauer symbol is `n`-torsion.
* `TauCeti.ClassFieldTheory.eq_brauerSymbol`, `TauCeti.ClassFieldTheory.eq_brauerSymbolMod`:
  uniqueness from the values on symbols.
* `TauCeti.ClassFieldTheory.brauerSymbol_pow_eq_nsmul`,
  `TauCeti.ClassFieldTheory.brauerSymbolMod_pow_eq_nsmul`: the root-change formula.
* `TauCeti.ClassFieldTheory.brBaseChange_brauerSymbol`,
  `TauCeti.ClassFieldTheory.brBaseChange_brauerSymbolMod`: naturality in field extensions.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, 6.10.1 and Remark 6.10.4,
  pp. 242–243.
* J.-P. Serre, *Local Fields*, Chapter XIV, §2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open SymbolGroup

universe u v

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)

/-- The Kummer-cup Brauer class is a Steinberg pairing on `Kˣ`: it is bimultiplicative and
vanishes on `(a, b)` with `a + b = 1`. -/
theorem isSteinbergPairing_kummerBrauerClass : IsSteinbergPairing (kummerBrauerClass ζ hζ) where
  map_mul_left := kummerBrauerClass_mul_left ζ hζ
  map_mul_right := kummerBrauerClass_mul_right ζ hζ
  map_one_left := kummerBrauerClass_one_left ζ hζ
  map_one_right := kummerBrauerClass_one_right ζ hζ
  map_add_eq_one _ _ := kummerBrauerClass_eq_zero_of_add_eq_one ζ hζ

/-! ### The Brauer symbol on `K₂` -/

/-- **The Brauer symbol** `β_ζ : K₂(K) → Br K` of a primitive `n`-th root of unity `ζ`: the descent
along the Matsumoto presentation `SymbolGroup K` of `K₂(K)` of the Kummer-cup Brauer class, so
that `{a, b}` goes to the Brauer class of the cup of the Kummer classes of `a` and `b` along the
pairing selected by `ζ`, in this order. -/
def brauerSymbol : SymbolGroup K →+ Br K :=
  (lift _ (isSteinbergPairing_kummerBrauerClass ζ hζ)).toAddMonoidHom

/-- The Brauer symbol sends `{a, b}` to the Kummer-cup Brauer class of `(a, b)`. -/
@[simp]
theorem brauerSymbol_symbol (a b : Kˣ) :
    brauerSymbol ζ hζ (symbol a b) = kummerBrauerClass ζ hζ a b := by
  rw [brauerSymbol, LinearMap.toAddMonoidHom_coe, lift_symbol]

/-- **Uniqueness of the Brauer symbol**: an additive map `K₂(K) → Br K` sending every symbol
`{a, b}` to the Kummer-cup Brauer class of `(a, b)` is the Brauer symbol. -/
theorem eq_brauerSymbol {f : SymbolGroup K →+ Br K}
    (hf : ∀ a b : Kˣ, f (symbol a b) = kummerBrauerClass ζ hζ a b) : f = brauerSymbol ζ hζ :=
  addMonoidHom_ext fun a b ↦ by rw [hf, brauerSymbol_symbol]

/-- The values of the Brauer symbol are `n`-torsion. -/
@[simp]
theorem nsmul_brauerSymbol_eq_zero (x : SymbolGroup K) : n • brauerSymbol ζ hζ x = 0 := by
  induction x using SymbolGroup.induction_on with
  | symbol a b => rw [brauerSymbol_symbol, nsmul_kummerBrauerClass_eq_zero]
  | add x y hx hy => rw [map_add, nsmul_add, hx, hy, add_zero]

/-- The Brauer symbol vanishes on `n • K₂(K)`. -/
@[simp]
theorem brauerSymbol_nsmul (x : SymbolGroup K) : brauerSymbol ζ hζ (n • x) = 0 := by
  rw [map_nsmul, nsmul_brauerSymbol_eq_zero]

/-! ### The Brauer symbol on `K₂ / n` -/

/-- **The Brauer symbol on `K₂(K)/n`**: the factorization of `brauerSymbol ζ hζ`, which vanishes on
`n • K₂(K)`, through the reduction `K₂(K) → K₂(K)/n`. Its values are `n`-torsion
(`nsmul_brauerSymbolMod_eq_zero`). -/
def brauerSymbolMod : QuotSMulTop (n : ℤ) (SymbolGroup K) →+ Br K :=
  -- `Br K` carries the `ℤ`-module structure of continuous cohomology, while `SymbolGroup.lift`
  -- produces a map that is linear for the `ℤ`-module structure of the additive group.
  letI : Module ℤ (Br K) := AddCommGroup.toIntModule _
  (Submodule.liftQ _ (lift _ (isSteinbergPairing_kummerBrauerClass ζ hζ)) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [LinearMap.mem_ker, LinearMap.map_smul, natCast_zsmul]
    exact nsmul_brauerSymbol_eq_zero ζ hζ y)).toAddMonoidHom

/-- The Brauer symbol on `K₂(K)/n` evaluated on the reduction of `x` is the Brauer symbol of `x`. -/
@[simp]
theorem brauerSymbolMod_mk (x : SymbolGroup K) :
    brauerSymbolMod ζ hζ (Submodule.Quotient.mk x) = brauerSymbol ζ hζ x :=
  (rfl)

/-- The values of the Brauer symbol on `K₂(K)/n` are `n`-torsion. -/
@[simp]
theorem nsmul_brauerSymbolMod_eq_zero (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    n • brauerSymbolMod ζ hζ x = 0 := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk, nsmul_brauerSymbol_eq_zero]

/-- **Uniqueness of the Brauer symbol on `K₂(K)/n`**: an additive map `K₂(K)/n → Br K` sending the
reduction of every symbol `{a, b}` to the Kummer-cup Brauer class of `(a, b)` is the Brauer
symbol. -/
theorem eq_brauerSymbolMod {f : QuotSMulTop (n : ℤ) (SymbolGroup K) →+ Br K}
    (hf : ∀ a b : Kˣ, f (Submodule.Quotient.mk (symbol a b)) = kummerBrauerClass ζ hζ a b) :
    f = brauerSymbolMod ζ hζ := by
  have h := eq_brauerSymbol ζ hζ (f := f.comp (Submodule.mkQ _).toAddMonoidHom) hf
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk, ← h, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Submodule.mkQ_apply]

/-! ### The algebraic Brauer class -/

/-- The Brauer symbol read in the Brauer group of central simple algebras over `K`, through the
identification `brauerGroupEquivBr K` of that group with `Br K`. -/
def brauerSymbolClass : SymbolGroup K →+ Additive (BrauerGroup.{u, u} K) :=
  (brauerGroupEquivBr K).symm.toAddMonoidHom.comp (brauerSymbol ζ hζ)

/-- The identification `brauerGroupEquivBr K` sends the algebraic Brauer class of `x` to the Brauer
symbol of `x`. -/
@[simp]
theorem brauerGroupEquivBr_brauerSymbolClass (x : SymbolGroup K) :
    brauerGroupEquivBr K (brauerSymbolClass ζ hζ x) = brauerSymbol ζ hζ x := by
  rw [brauerSymbolClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]

/-! ### Changing the root -/

section RootChange

variable {ζ} {k : ℕ} (hζk : IsPrimitiveRoot (ζ ^ k) n)

/-- **The Brauer symbol under a change of root**: `k` times the Brauer symbol of `ζ ^ k` is the
Brauer symbol of `ζ`. -/
theorem nsmul_brauerSymbol_pow (x : SymbolGroup K) :
    k • brauerSymbol (ζ ^ k) hζk x = brauerSymbol ζ hζ x := by
  induction x using SymbolGroup.induction_on with
  | symbol a b => rw [brauerSymbol_symbol, brauerSymbol_symbol, nsmul_kummerBrauerClass_pow hζ hζk]
  | add x y hx hy => rw [map_add, nsmul_add, hx, hy, map_add]

/-- **The Brauer symbol of `ζ ^ u` is `u⁻¹` times that of `ζ`**: if `l` is an inverse of `k` modulo
`n`, the Brauer symbol of `ζ ^ k` is `l` times the Brauer symbol of `ζ`. -/
theorem brauerSymbol_pow_eq_nsmul {l : ℕ} (hkl : k * l ≡ 1 [MOD n]) (x : SymbolGroup K) :
    brauerSymbol (ζ ^ k) hζk x = l • brauerSymbol ζ hζ x := by
  rw [← nsmul_brauerSymbol_pow hζ hζk, smul_smul, mul_comm,
    nsmul_eq_nsmul_of_modEq hkl (nsmul_brauerSymbol_eq_zero (ζ ^ k) hζk x), one_smul]

/-- **The Brauer symbol of `ζ ^ u` on `K₂(K)/n` is `u⁻¹` times that of `ζ`**: if `l` is an inverse
of `k` modulo `n`, the Brauer symbol of `ζ ^ k` on `K₂(K)/n` is `l` times that of `ζ`. -/
theorem brauerSymbolMod_pow_eq_nsmul {l : ℕ} (hkl : k * l ≡ 1 [MOD n])
    (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    brauerSymbolMod (ζ ^ k) hζk x = l • brauerSymbolMod ζ hζ x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk, brauerSymbolMod_mk, brauerSymbol_pow_eq_nsmul hζ hζk hkl]

end RootChange

/-! ### Naturality in field extensions -/

variable (L : Type v) [Field L] [Algebra K L]

/-- **Naturality of the Brauer symbol**: for a field extension `L/K`, base change `Br K → Br L`
after the Brauer symbol of `ζ` is the Brauer symbol of the image of `ζ` in `L` after the map
`K₂(K) → K₂(L)`. -/
theorem brBaseChange_brauerSymbol (x : SymbolGroup K) :
    brBaseChange K L (brauerSymbol ζ hζ x) =
      brauerSymbol (algebraMap K L ζ) (hζ.map_of_injective (algebraMap K L).injective)
        (SymbolGroup.map (algebraMap K L) x) := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    rw [brauerSymbol_symbol, brBaseChange_kummerBrauerClass, map_symbol, brauerSymbol_symbol,
      RingHom.toMonoidHom_eq_coe]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **Naturality of the Brauer symbol on `K₂(K)/n`**: for a field extension `L/K`, base change
`Br K → Br L` after the Brauer symbol of `ζ` on `K₂(K)/n` is the Brauer symbol of the image of `ζ`
in `L` on `K₂(L)/n` after the map `K₂(K)/n → K₂(L)/n`. -/
theorem brBaseChange_brauerSymbolMod (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    brBaseChange K L (brauerSymbolMod ζ hζ x) =
      brauerSymbolMod (algebraMap K L ζ) (hζ.map_of_injective (algebraMap K L).injective)
        (QuotSMulTop.map (n : ℤ) (SymbolGroup.map (algebraMap K L)) x) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [QuotSMulTop.map_apply_mk, brauerSymbolMod_mk, brauerSymbolMod_mk,
    brBaseChange_brauerSymbol]

end TauCeti.ClassFieldTheory
