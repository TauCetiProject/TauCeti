/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

/-!
# Bicharacters which define braidings

Let `D` be a Cartan datum with weight lattice `X`, let `k` be a field, and let `q` in `kˣ` be the
image of `v`. The braiding of the category of type-1 modules depends on a bicharacter of `X` with
values in `kˣ` whose restriction to `Q × X` and to `X × Q`, for the root lattice `Q`, is
`(αᵢ, μ) ↦ q^(dᵢ⟨μ, hᵢ⟩)`. This file defines the type `BraidingBicharacter D k` of these
bicharacters and computes their values on `Q⁺ × X` and `X × Q⁺`.

A bicharacter of this kind need not exist for given `q`, and need not be unique: two of them differ
by a bicharacter of `X/Q`. If `s` in `kˣ` satisfies `s^L = q` and `B` is a bilinear form on `X` with
integer values such that `B(αᵢ, μ) = B(μ, αᵢ) = L dᵢ⟨μ, hᵢ⟩`, then `(μ, λ) ↦ s^B(μ, λ)` is one
(`BraidingBicharacter.ofRoot`).

`CartanDatum.ToralForm.bichar` is the analogous bicharacter on the coweight lattice `Y`, which
enters the pairing of the two Borel halves.

## Main definitions

* `TauCeti.CartanDatum.positiveRootSum`: the map `ν ↦ ∑ᵢ νᵢ αᵢ` from `Q⁺` to `X`.
* `TauCeti.BraidingBicharacter`: the bicharacters of `X` with the given values on `Q × X` and
  `X × Q`.
* `TauCeti.BraidingBicharacter.ofRoot`: the bicharacter `s^B(μ, λ)`.

## Main results

* `TauCeti.CartanDatum.positiveRootSum_injective`: `Q⁺` embeds in `X`.
* `TauCeti.BraidingBicharacter.map_positiveRootSum_left`,
  `TauCeti.BraidingBicharacter.map_positiveRootSum_right`: the values at `∑ᵢ νᵢ αᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §32.1.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The element `∑ᵢ νᵢ αᵢ` of `X`, for `ν` in `Q⁺`. -/
noncomputable def positiveRootSum : (ι →₀ ℕ) →+ X :=
  (Finsupp.linearCombination ℤ D.root).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

/-- `positiveRootSum` as a linear combination of the simple roots. -/
theorem positiveRootSum_apply (ν : ι →₀ ℕ) : D.positiveRootSum ν =
    Finsupp.linearCombination ℤ D.root
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) := (rfl)

/-- `positiveRootSum` sends `n εᵢ` to `n αᵢ`. -/
@[simp]
theorem positiveRootSum_single (i : ι) (n : ℕ) :
    D.positiveRootSum (Finsupp.single i n) = n • D.root i := by
  simp [positiveRootSum_apply]

/-- An element of `Q⁺` is determined by its image in `X`. -/
theorem positiveRootSum_injective : Function.Injective D.positiveRootSum :=
  Function.Injective.comp (g := Finsupp.linearCombination ℤ D.root) D.linearIndependent_root
    (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)

end CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A bicharacter `β : X × X → kˣ` of the weight lattice which defines a braiding on type-1 modules.
It must satisfy the following conditions, where `q` in `kˣ` is the image of `v`.

* `β` is multiplicative in each variable.
* `β(αᵢ, μ) = β(μ, αᵢ) = q^(dᵢ⟨μ, hᵢ⟩)` for every simple root `αᵢ` and every weight `μ`.

So the values on `Q × X` and `X × Q` are forced, where `Q` is the root lattice, and in particular
`β(αᵢ, αⱼ) = q^(dᵢ aᵢⱼ)`. The remaining freedom is a bicharacter of `X/Q`. No symmetry of `β` is
assumed. -/
structure BraidingBicharacter (D : CartanDatum ι X Y) (k : Type*) [Field k]
    [Algebra ℤ[T;T⁻¹] k] where
  /-- The underlying bicharacter. -/
  toBichar : AddChar X (AddChar X kˣ)
  /-- The value at a simple root in the first variable. -/
  map_root_left (i : ι) (μ : X) :
    toBichar (D.root i) μ = laurentParameterUnit k ^ D.pairing μ (D.simpleTorus i)
  /-- The value at a simple root in the second variable. -/
  map_root_right (i : ι) (μ : X) :
    toBichar μ (D.root i) = laurentParameterUnit k ^ D.pairing μ (D.simpleTorus i)

namespace BraidingBicharacter

variable {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

instance : CoeFun (BraidingBicharacter D k) fun _ => X → AddChar X kˣ := ⟨fun β => β.toBichar⟩

@[ext]
theorem ext {β γ : BraidingBicharacter D k} (h : ∀ μ ν, β μ ν = γ μ ν) : β = γ := by
  cases β
  cases γ
  congr
  ext μ ν : 2
  exact h μ ν

variable (β : BraidingBicharacter D k)

/-- `β` is multiplicative in the first variable. -/
theorem map_add_left (μ μ' ν : X) : β (μ + μ') ν = β μ ν * β μ' ν := by
  rw [AddChar.map_add_eq_mul, mul_apply]

/-- `β` is multiplicative in the second variable. -/
theorem map_add_right (μ ν ν' : X) : β μ (ν + ν') = β μ ν * β μ ν' :=
  AddChar.map_add_eq_mul _ _ _

theorem map_zero_left (ν : X) : β 0 ν = 1 := by simp

theorem map_zero_right (μ : X) : β μ 0 = 1 := by simp

theorem map_sub_left (μ μ' ν : X) : β (μ - μ') ν = β μ ν / β μ' ν := by
  rw [eq_div_iff_mul_eq', ← map_add_left, sub_add_cancel]

theorem map_sub_right (μ ν ν' : X) : β μ (ν - ν') = β μ ν / β μ ν' := by
  rw [eq_div_iff_mul_eq', ← map_add_right, sub_add_cancel]

/-- The values of `β` on `Q⁺ × X` are forced. -/
theorem map_positiveRootSum_left (ν : ι →₀ ℕ) (μ : X) :
    β (D.positiveRootSum ν) μ = laurentParameterUnit k ^ D.pairing μ (D.degreeTorus ν) := by
  have hn (i : ι) (n : ℕ) : β (n • D.root i) μ =
      laurentParameterUnit k ^ D.pairing μ (n • D.simpleTorus i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, map_add_left, ih, β.map_root_left, succ_nsmul, map_add, zpow_add]
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν ν' h h' => rw [map_add, map_add_left, h, h', D.degreeTorus_add, map_add, zpow_add]
  | single i n => rw [D.positiveRootSum_single, D.degreeTorus_single, hn]

/-- The values of `β` on `X × Q⁺` are forced. -/
theorem map_positiveRootSum_right (ν : ι →₀ ℕ) (μ : X) :
    β μ (D.positiveRootSum ν) = laurentParameterUnit k ^ D.pairing μ (D.degreeTorus ν) := by
  have hn (i : ι) (n : ℕ) : β μ (n • D.root i) =
      laurentParameterUnit k ^ D.pairing μ (n • D.simpleTorus i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, map_add_right, ih, β.map_root_right, succ_nsmul, map_add, zpow_add]
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν ν' h h' => rw [map_add, map_add_right, h, h', D.degreeTorus_add, map_add, zpow_add]
  | single i n => rw [D.positiveRootSum_single, D.degreeTorus_single, hn]

/-- The value at `(n αᵢ, μ)`. -/
theorem map_nsmul_root_left (i : ι) (n : ℕ) (μ : X) :
    β (n • D.root i) μ = laurentParameterUnit k ^ (D.pairing μ (D.simpleTorus i) * n) := by
  rw [← D.positiveRootSum_single, map_positiveRootSum_left, D.degreeTorus_single, map_nsmul,
    nsmul_eq_mul, mul_comm]

/-- The value at `(μ, n αᵢ)`. -/
theorem map_nsmul_root_right (i : ι) (n : ℕ) (μ : X) :
    β μ (n • D.root i) = laurentParameterUnit k ^ (D.pairing μ (D.simpleTorus i) * n) := by
  rw [← D.positiveRootSum_single, map_positiveRootSum_right, D.degreeTorus_single, map_nsmul,
    nsmul_eq_mul, mul_comm]

/-- The bicharacter `(μ, ν) ↦ s^B(μ, ν)`, for a unit `s` with `s^L = q` and a bilinear form `B` on
`X` with integer values such that `B(αᵢ, μ) = B(μ, αᵢ) = L dᵢ⟨μ, hᵢ⟩`. For instance `B` can be `L`
times a form on `X` with values in `L⁻¹ℤ` which extends the form `(αᵢ, αⱼ) = dᵢ aᵢⱼ` of `Q`. -/
def ofRoot (s : kˣ) (L : ℤ) (hs : s ^ L = laurentParameterUnit k) (B : X →+ X →+ ℤ)
    (hl : ∀ i μ, B (D.root i) μ = L * D.pairing μ (D.simpleTorus i))
    (hr : ∀ i μ, B μ (D.root i) = L * D.pairing μ (D.simpleTorus i)) :
    BraidingBicharacter D k where
  toBichar :=
    { toFun := fun μ =>
        { toFun := fun ν => s ^ B μ ν
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun ν ν' => by rw [map_add, zpow_add] }
      map_zero_eq_one' := by ext; simp
      map_add_eq_mul' := fun μ μ' => by ext; simp [zpow_add] }
  map_root_left i μ := (congrArg (s ^ ·) (hl i μ)).trans (by rw [zpow_mul, hs])
  map_root_right i μ := (congrArg (s ^ ·) (hr i μ)).trans (by rw [zpow_mul, hs])

@[simp]
theorem ofRoot_apply (s : kˣ) (L : ℤ) (hs : s ^ L = laurentParameterUnit k) (B : X →+ X →+ ℤ)
    (hl : ∀ i μ, B (D.root i) μ = L * D.pairing μ (D.simpleTorus i))
    (hr : ∀ i μ, B μ (D.root i) = L * D.pairing μ (D.simpleTorus i)) (μ ν : X) :
    ofRoot s L hs B hl hr μ ν = s ^ B μ ν := (rfl)

end BraidingBicharacter

end TauCeti
