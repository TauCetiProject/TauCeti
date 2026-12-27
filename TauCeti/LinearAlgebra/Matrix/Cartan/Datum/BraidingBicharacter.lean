/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.WeightForm.Basic

import TauCeti.Algebra.Group.AddChar.Finsupp

/-!
# Bicharacters for the braiding of finite-dimensional type-1 modules

Let `D` be a Cartan datum with weight lattice `X`, simple roots `αᵢ`, coroots `hᵢ` and symmetrizer
`dᵢ`, and let `q` be a unit of a commutative monoid `M`. The braiding of the finite-dimensional
type-1 modules over the quantum group of `D` at `q` is composed of the quasi-R-matrix, a diagonal
operator and the flip. The diagonal operator multiplies the tensor product of the weight spaces of
weights `μ` and `ν` by `β(μ, ν)`, for a bicharacter `β` of `X` whose value at `(αᵢ, μ)` and at
`(μ, αᵢ)` is `q^(dᵢ⟨μ, hᵢ⟩)`. This file defines the type `D.BraidingBicharacter q` of these
bicharacters and computes their values on `Q⁺ × X` and `X × Q⁺`, where `Q⁺` is the set of sums of
simple roots. It does not construct the braiding. On type-1 modules of infinite dimension the sum
which defines the quasi-R-matrix need not be finite, so a bicharacter alone does not give a braiding
there.

A bicharacter of this kind need not exist for given `q`, and need not be unique: the values on
`Q × X` and `X × Q`, for the root lattice `Q`, are forced, and the remaining freedom is a
bicharacter of `X/Q`. If `B` is a weight form of `D` with scale `N`, and a unit `s` satisfies
`s^N = q`, then `(μ, ν) ↦ s^B(μ, ν)` is one (`CartanDatum.WeightForm.toBraidingBicharacter`).

`CartanDatum.ToralForm.bichar` is the analogous bicharacter on the coweight lattice `Y`, which
enters the pairing of the two Borel halves. The proofs of `CartanDatum.addChar_degreeWeight`,
`BraidingBicharacter.map_degreeWeight_left` and `BraidingBicharacter.map_degreeWeight_right` follow
those of `CartanDatum.addChar_degreeTorus`, `CartanDatum.bichar_degreeTorus_left` and
`CartanDatum.bichar_degreeTorus_right` in `Datum/ToralForm.lean`.

## Main definitions

* `TauCeti.CartanDatum.BraidingBicharacter`: the bicharacters of `X` with the given values at the
  simple roots.
* `TauCeti.CartanDatum.WeightForm.toBraidingBicharacter`: the bicharacter `s^B(μ, ν)` of a weight
  form `B` with scale `N`, for `s^N = q`.

## Main results

* `TauCeti.CartanDatum.BraidingBicharacter.map_degreeWeight_left`,
  `TauCeti.CartanDatum.BraidingBicharacter.map_degreeWeight_right`: the values at `∑ᵢ νᵢ αᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §32.1.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y M : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- If a character `χ` of the weight lattice has the value `q^(dᵢ⟨μ, hᵢ⟩)` at every simple root
`αᵢ`, then its value at `∑ᵢ νᵢ αᵢ` is `q^⟨μ, κ(ν)⟩`, where `κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ`. -/
theorem addChar_degreeWeight [Monoid M] {D : CartanDatum ι X Y} {q : Mˣ} {χ : AddChar X M} {μ : X}
    (hχ : ∀ i, χ (D.root i) = ↑(q ^ D.pairing μ (D.simpleTorus i))) (ν : ι →₀ ℕ) :
    χ (D.degreeWeight ν) = ↑(q ^ D.pairing μ (D.degreeTorus ν)) := by
  rw [D.degreeWeight_def, AddChar.map_linearCombination_eq_zpow hχ, D.pairing_degreeTorus]

variable [CommMonoid M]

/-- A bicharacter `β` of the weight lattice, with values in a commutative monoid, such that
`β(αᵢ, μ) = β(μ, αᵢ) = q^(dᵢ⟨μ, hᵢ⟩)` for every simple root `αᵢ` and every weight `μ`, where `q`
is a unit. It supplies the diagonal factor in the braiding of finite-dimensional type-1 modules at
the parameter `q`; the other factor is the quasi-R-matrix.

So the values on `Q × X` and `X × Q` are forced, where `Q` is the root lattice, and in particular
`β(αᵢ, αⱼ) = q^(dᵢ aᵢⱼ)`. No symmetry of `β` is assumed. -/
structure BraidingBicharacter (D : CartanDatum ι X Y) (q : Mˣ) where
  /-- The underlying bicharacter. -/
  toBichar : AddChar X (AddChar X M)
  /-- The value at a simple root in the first variable. -/
  map_root_left (i : ι) (μ : X) :
    toBichar (D.root i) μ = ↑(q ^ D.pairing μ (D.simpleTorus i))
  /-- The value at a simple root in the second variable. -/
  map_root_right (i : ι) (μ : X) :
    toBichar μ (D.root i) = ↑(q ^ D.pairing μ (D.simpleTorus i))

namespace BraidingBicharacter

attribute [simp] map_root_left map_root_right

variable {D : CartanDatum ι X Y} {q : Mˣ}

instance : CoeFun (D.BraidingBicharacter q) fun _ => X → AddChar X M := ⟨fun β => β.toBichar⟩

@[ext]
theorem ext {β γ : D.BraidingBicharacter q} (h : ∀ μ ν, β μ ν = γ μ ν) : β = γ := by
  cases β
  cases γ
  congr
  ext μ ν
  exact h μ ν

variable (β : D.BraidingBicharacter q)

/-- `β(αᵢ, αⱼ) = q^(dᵢ aᵢⱼ)`. The priority makes `simp` use this lemma before `map_root_left` and
`map_root_right`. -/
@[simp high]
theorem map_root_root (i j : ι) :
    β (D.root i) (D.root j) = ↑(q ^ (D.symmetrizer i * D.cartan i j : ℤ)) := by
  rw [β.map_root_left, D.pairing_root_simpleTorus_comm j i, D.pairing_root_simpleTorus]

/-- The values of `β` on `Q⁺ × X` are forced: `β(∑ᵢ νᵢ αᵢ, μ) = q^⟨μ, κ(ν)⟩`, where
`κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ`. -/
@[simp]
theorem map_degreeWeight_left (ν : ι →₀ ℕ) (μ : X) :
    β (D.degreeWeight ν) μ = ↑(q ^ D.pairing μ (D.degreeTorus ν)) := by
  -- The character `x ↦ β(x, μ)`.
  let ev := FunLike.evalMonoidHom (AddChar X M) μ
  have hev (x : X) : ev.compAddChar β.toBichar x = β x μ :=
    congrFun (MonoidHom.coe_compAddChar ev β.toBichar) x
  rw [← hev]
  exact addChar_degreeWeight (fun i => (hev _).trans (β.map_root_left i μ)) ν

/-- The values of `β` on `X × Q⁺` are forced: `β(μ, ∑ᵢ νᵢ αᵢ) = q^⟨μ, κ(ν)⟩`, where
`κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ`. -/
@[simp]
theorem map_degreeWeight_right (ν : ι →₀ ℕ) (μ : X) :
    β μ (D.degreeWeight ν) = ↑(q ^ D.pairing μ (D.degreeTorus ν)) :=
  addChar_degreeWeight (fun i => β.map_root_right i μ) ν

end BraidingBicharacter

namespace WeightForm

variable {D : CartanDatum ι X Y} {q s : Mˣ}

/-- The bicharacter `(μ, ν) ↦ s^B(μ, ν)` of a weight form `B` with scale `N`, for a unit `s` with
`s^N = q`. It is `q^(μ, ν)` for the rational form `(-, -) = N⁻¹B`. -/
def toBraidingBicharacter (B : D.WeightForm) (hs : s ^ B.scale = q) : D.BraidingBicharacter q where
  toBichar := B.bichar s
  map_root_left := B.bichar_root_left hs
  map_root_right := B.bichar_root_right hs

/-- The underlying bicharacter is `B.bichar s`, whose values are given by `bichar_apply`. -/
@[simp]
theorem toBichar_toBraidingBicharacter (B : D.WeightForm) (hs : s ^ B.scale = q) :
    (B.toBraidingBicharacter hs).toBichar = B.bichar s :=
  (rfl)

end WeightForm

end CartanDatum

end TauCeti
