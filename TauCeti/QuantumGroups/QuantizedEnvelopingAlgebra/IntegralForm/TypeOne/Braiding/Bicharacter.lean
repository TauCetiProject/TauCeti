/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Bilinear
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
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

* `TauCeti.BraidingBicharacter`: the bicharacters of `X` with the given values on `Q × X` and
  `X × Q`.
* `TauCeti.BraidingBicharacter.ofRoot`: the bicharacter `s^B(μ, λ)`.

## Main results

* `TauCeti.BraidingBicharacter.map_degreeWeight_left`,
  `TauCeti.BraidingBicharacter.map_degreeWeight_right`: the values at `∑ᵢ νᵢ αᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §32.1.
-/

public section

open LaurentPolynomial

namespace TauCeti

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

/-- The values of `β` on `Q⁺ × X` are forced. -/
theorem map_degreeWeight_left (ν : ι →₀ ℕ) (μ : X) :
    β (D.degreeWeight ν) μ = laurentParameterUnit k ^ D.pairing μ (D.degreeTorus ν) :=
  -- The character `x ↦ β(x, μ)`.
  D.addChar_degreeWeight_eq_zpow
    { toFun := fun x => β x μ
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [AddChar.map_add_eq_mul, mul_apply] }
    (fun i => β.map_root_left i μ) ν

/-- The values of `β` on `X × Q⁺` are forced. -/
theorem map_degreeWeight_right (ν : ι →₀ ℕ) (μ : X) :
    β μ (D.degreeWeight ν) = laurentParameterUnit k ^ D.pairing μ (D.degreeTorus ν) :=
  D.addChar_degreeWeight_eq_zpow (β μ) (fun i => β.map_root_right i μ) ν

/-- The bicharacter `(μ, ν) ↦ s^B(μ, ν)`, for a unit `s` with `s^L = q` and a bilinear form `B` on
`X` with integer values such that `B(αᵢ, μ) = B(μ, αᵢ) = L dᵢ⟨μ, hᵢ⟩`. For instance `B` can be `L`
times a form `b` on `X` with values in `L⁻¹ℤ` such that `b(αᵢ, μ) = b(μ, αᵢ) = dᵢ⟨μ, hᵢ⟩` for all
`μ` in `X`. -/
def ofRoot (s : kˣ) (L : ℤ) (hs : s ^ L = laurentParameterUnit k) (B : X →+ X →+ ℤ)
    (hl : ∀ i μ, B (D.root i) μ = L * D.pairing μ (D.simpleTorus i))
    (hr : ∀ i μ, B μ (D.root i) = L * D.pairing μ (D.simpleTorus i)) :
    BraidingBicharacter D k where
  toBichar := AddChar.zpowBichar B (toUnits s)
  map_root_left i μ := by simp [hl, zpow_mul, hs]
  map_root_right i μ := by simp [hr, zpow_mul, hs]

@[simp]
theorem ofRoot_apply (s : kˣ) (L : ℤ) (hs : s ^ L = laurentParameterUnit k) (B : X →+ X →+ ℤ)
    (hl : ∀ i μ, B (D.root i) μ = L * D.pairing μ (D.simpleTorus i))
    (hr : ∀ i μ, B μ (D.root i) = L * D.pairing μ (D.simpleTorus i)) (μ ν : X) :
    ofRoot s L hs B hl hr μ ν = s ^ B μ ν :=
  (AddChar.zpowBichar_apply B (toUnits s) μ ν).trans (by simp)

end BraidingBicharacter

end TauCeti
