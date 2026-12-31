/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basic
public import TauCeti.FieldTheory.RatFunc.Laurent.Regular
public import TauCeti.QuantumGroups.HalfAlgebra.Bar
public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Lattice
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

import TauCeti.QuantumGroups.QuantumInteger.Transcendental

/-!
# The global basis map of the half quantum algebra

Let `k` be a field and `D` a Cartan datum. Kashiwara's algebra `f` over `k(T)`, with his parameter
equal to `T`, is the half algebra for the bicharacter `T^(-(αᵢ, αⱼ))`. His global basis comes from a
balanced triple in `f`, formed by a `k[T, T⁻¹]`-submodule `Q`, his lattice `L(∞)`
(`TauCeti.halfCrystalLattice`) over the functions regular at `T = 0`, and the span of the image of
`L(∞)` under the bar involution over the functions regular at `T = ∞`.

This file shows that the global basis map of such a triple sends the class of a divided power
`θᵢ^(n)` modulo `T L(∞)` to `θᵢ^(n)`, if `Q` contains `θᵢ^(n)`. That the triple is balanced is a
hypothesis here. For one index it is proved in `HalfAlgebra/GlobalBasis/RankOne.lean`.

## Main results

* `TauCeti.quantumFactorial_ratFunc_X_inv_pow_symmetrizer_ne_zero`: the quantum factorials at the
  parameters of `f` are not zero, so Kashiwara's operators and `L(∞)` are defined. Here `k` can be
  any integral domain.
* `TauCeti.globalBasis_quantumDividedPower`: the global basis map on the classes of the `θᵢ^(n)`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §12.
-/

public section

namespace TauCeti

open Equiv RationalSpecialization _root_.Submodule

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y)

/-- Let `k` be an integral domain. No quantum factorial at the parameter `(T⁻¹)^(dᵢ)` of the half
algebra over `k(T)` is zero. -/
theorem quantumFactorial_ratFunc_X_inv_pow_symmetrizer_ne_zero {k : Type*} [CommRing k] [IsDomain k]
    (i : I) (n : ℕ) :
    quantumFactorial ((RatFunc.X : RatFunc k)⁻¹ ^ D.symmetrizer i) n ≠ 0 :=
  quantumFactorial_ne_zero ((isGenericQuantumParameter_ratFunc_X k).inv.pow (D.symmetrizer_pos i)) n

variable {k : Type*} [Field k] [DecidableEq I]

local notation "χ" => cartanBraiding D (RatFunc.X : RatFunc k)⁻¹
local notation "hχ" => cartanBraiding_symm D (RatFunc.X : RatFunc k)⁻¹
local notation "P(" i ")" => quantumDividedPower ((RatFunc.X : RatFunc k)⁻¹ ^ D.symmetrizer i)
  (halfGenerator (cartanBraiding D (RatFunc.X : RatFunc k)⁻¹) (cartanBraiding_symm D _) i)
/-- The lattice `L(∞)`. -/
local notation "L∞" => halfCrystalLattice (cartanBraiding D (RatFunc.X : RatFunc k)⁻¹)
  (cartanBraiding_symm D _) (cartanBraiding_self D _)
  (quantumFactorial_ratFunc_X_inv_pow_symmetrizer_ne_zero D) (regularSubring (0 : k))
/-- The span at `T = ∞` of the bar image of `L(∞)`. -/
local notation "L_bar" => span (Place.integers (Place.infty k))
  (halfBar (cartanBraiding D (RatFunc.X : RatFunc k)⁻¹) (cartanBraiding_symm D _)
    (RatFunc.branchPointAut k (swap 0 2) : RatFunc k →+* RatFunc k)
    (map_cartanBraiding_mul_cartanBraiding D (inv_ne_zero RatFunc.X_ne_zero) (by simp)) ''
      (L∞ : Set _))

/-- Let `Q` be a `k[T, T⁻¹]`-submodule of the half algebra that forms a balanced triple with `L(∞)`
and the span of its image under the bar involution. If `Q` contains `θᵢ^(n)`, then the global basis
map sends the class of `θᵢ^(n)` modulo `T L(∞)` to `θᵢ^(n)`. -/
theorem globalBasis_quantumDividedPower (i : I)
    {Q : Submodule (laurentToRatFunc k).range (Half χ hχ)} (h : IsBalancedTriple Q L∞ L_bar) {n : ℕ}
    (hQ : P(i) n ∈ Q) :
    (h.globalBasis (Submodule.Quotient.mk
      ⟨P(i) n, quantumDividedPower_mem_halfCrystalLattice _ _ i n⟩) : Half χ hχ) = P(i) n :=
  h.coe_globalBasis_mk hQ _ (subset_span ⟨_, quantumDividedPower_mem_halfCrystalLattice _ _ i n,
    halfBar_quantumDividedPower_generator _ _ _ _ (by simp) i n⟩)

end TauCeti
