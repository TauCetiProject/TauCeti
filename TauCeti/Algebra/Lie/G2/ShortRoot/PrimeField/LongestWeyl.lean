/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.IntegralToralClosure.LongestWeyl
public import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.Braid
public import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.SpecialIsogeny
public import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.Weyl

/-!
# The longest Weyl representative in the characteristic-three G₂ carrier

The short-root `G₂` carrier generated over `𝔽₃` contains the product

```text
n = (n₀ n₁)³ = (n₁ n₀)³
```

of the pinned rank-one words `nᵢ = xᵢ(1) x₋ᵢ(-1) xᵢ(1)`, a representative of the longest element
of the Weyl group. Over every commutative `𝔽₃`-algebra it is an involution, it inverts the weight
torus, and it exchanges each numbered simple root subgroup with its opposite. These equations are
transferred from the integral carrier through the faithful matrix inclusions.

The exceptional isogeny of the carrier exchanges the two pinned words, because `-1` is its own
cube. By the braid relation it therefore fixes `n`. This is the property that makes `n` a Weyl
representative inside the Ree groups `²G₂(q)`, whose Steinberg endomorphism is an odd power of
the isogeny.

The carrier is not identified here with an independently pinned group scheme of type `G₂`.

## Main declarations

* `TauCeti.G2ShortRoot.PrimeField.longestWeylPoint`: the point `(n₀ n₁)³`.
* `TauCeti.G2ShortRoot.PrimeField.longestWeylPoint_mul_self`: it is an involution.
* `TauCeti.G2ShortRoot.PrimeField.longestWeylPoint_conj_weightTorusPoints` and
  `TauCeti.G2ShortRoot.PrimeField.longestWeylPoint_conj_rootSubgroupPoints`: its action on the
  weight torus and on the numbered simple root subgroups.
* `TauCeti.G2ShortRoot.PrimeField.specialIsogeny_simpleWeylPoint` and
  `TauCeti.G2ShortRoot.PrimeField.specialIsogeny_longestWeylPoint`: the exceptional isogeny
  exchanges the two pinned words and fixes the longest Weyl representative.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §§12.4 and 13.7.
* R. Steinberg, *Lectures on Chevalley Groups*, §11.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. **83** (1961), 432–462.
-/

public section

namespace TauCeti.G2ShortRoot.PrimeField

universe v w

noncomputable section

/-- The representative `(n₀ n₁)³` of the longest element of the Weyl group of type `G₂`, in the
carrier generated over `𝔽₃`. -/
def longestWeylPoint (A : Type v) [CommRing A] [Algebra (ZMod 3) A] : points A :=
  (simpleWeylPoint 0 A * simpleWeylPoint 1 A) ^ 3

/-- The longest Weyl representative is the cube of the product of the two pinned rank-one
words. -/
theorem longestWeylPoint_def (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    longestWeylPoint A = (simpleWeylPoint 0 A * simpleWeylPoint 1 A) ^ 3 :=
  (rfl)

/-- The longest Weyl representative is also the cube of the product of the two pinned rank-one
words in the other order: this is the braid relation of type `G₂`. -/
theorem longestWeylPoint_eq_simpleWeylPoint_one_mul_simpleWeylPoint_zero_pow (A : Type v)
    [CommRing A] [Algebra (ZMod 3) A] :
    longestWeylPoint A = (simpleWeylPoint 1 A * simpleWeylPoint 0 A) ^ 3 := by
  rw [longestWeylPoint_def, simpleWeylPoint_def, simpleWeylPoint_def]
  exact rootSubgroupPoints_braid A

/-- The generated carrier's longest Weyl representative and the integral carrier's are the same
invertible matrix. This asserts no equality of their group schemes. -/
@[simp]
theorem coe_longestWeylPoint (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    (longestWeylPoint A : Matrix.GeneralLinearGroup (Fin 7) A) =
      (IntegralToralClosure.longestWeylPoint A : Matrix.GeneralLinearGroup (Fin 7) A) := by
  simp only [longestWeylPoint_def, IntegralToralClosure.longestWeylPoint_def, Subgroup.coe_pow,
    Subgroup.coe_mul, coe_simpleWeylPoint]

/-- The longest Weyl representative is natural in the value algebra. -/
@[simp]
theorem pointsMap_longestWeylPoint {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [Algebra (ZMod 3) A] [Algebra (ZMod 3) B] (f : A →ₐ[ZMod 3] B) :
    pointsMap f (longestWeylPoint A) = longestWeylPoint B := by
  simp only [longestWeylPoint_def, map_pow, map_mul, pointsMap_simpleWeylPoint]

/-- **The longest Weyl representative is an involution**, over every commutative
`𝔽₃`-algebra. -/
@[simp]
theorem longestWeylPoint_mul_self (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    longestWeylPoint A * longestWeylPoint A = 1 := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, Subgroup.coe_one, coe_longestWeylPoint] using
    congrArg Subtype.val (IntegralToralClosure.longestWeylPoint_mul_self A)

/-- The longest Weyl representative is its own inverse. -/
theorem inv_longestWeylPoint (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    (longestWeylPoint A)⁻¹ = longestWeylPoint A :=
  inv_eq_of_mul_eq_one_left (longestWeylPoint_mul_self A)

variable {A : Type v} [CommRing A] [Algebra (ZMod 3) A]

/-- **The longest Weyl representative inverts the weight torus** of the characteristic-three
carrier. -/
@[simp]
theorem longestWeylPoint_conj_weightTorusPoints (s : Fin 2 → Aˣ) :
    longestWeylPoint A * weightTorusPoints A s * (longestWeylPoint A)⁻¹ =
      (weightTorusPoints A s)⁻¹ := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_longestWeylPoint,
    coe_weightTorusPoints] using
    congrArg Subtype.val (IntegralToralClosure.longestWeylPoint_conj_weightTorusPoints s)

/-- The longest Weyl representative normalizes the weight torus of the characteristic-three
carrier. -/
theorem longestWeylPoint_mem_normalizer_weightTorusPoints (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] :
    longestWeylPoint A ∈ Subgroup.normalizer (weightTorusPoints A).range :=
  (weightTorusPoints A).mem_normalizer_range_of_surjective inv_surjective fun s => by
    rw [longestWeylPoint_conj_weightTorusPoints, map_inv]

/-- Over a nontrivial `𝔽₃`-algebra the longest Weyl representative is not a point of the weight
torus. -/
theorem longestWeylPoint_notMem_range_weightTorusPoints [Nontrivial A] :
    longestWeylPoint A ∉ (weightTorusPoints A).range := by
  rintro ⟨s, hs⟩
  refine IntegralToralClosure.longestWeylPoint_notMem_range_weightTorusPoints ⟨s, ?_⟩
  apply Subtype.ext
  simpa only [coe_weightTorusPoints, coe_longestWeylPoint] using congrArg Subtype.val hs

/-- **The longest Weyl representative exchanges each numbered simple root subgroup with its
opposite**, negating the root parameter: `n x_{±αᵢ}(t) n⁻¹ = x_{∓αᵢ}(-t)`. -/
@[simp]
theorem longestWeylPoint_conj_rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (u : Multiplicative A) :
    longestWeylPoint A * rootSubgroupPoints k A u * (longestWeylPoint A)⁻¹ =
      rootSubgroupPoints k.swap A u⁻¹ := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_longestWeylPoint,
    coe_rootSubgroupPoints] using
    congrArg Subtype.val (IntegralToralClosure.longestWeylPoint_conj_rootSubgroupPoints k u)

/-! ### The exceptional isogeny -/

/-- **The exceptional isogeny exchanges the two pinned rank-one words.** The parameters `1` and
`-1` of the word are their own cubes, so the cubing at the short node is not visible. -/
@[simp]
theorem specialIsogeny_simpleWeylPoint (i : Fin 2) :
    specialIsogeny A (simpleWeylPoint i A) = simpleWeylPoint (Equiv.swap 0 1 i) A := by
  have hodd : Odd (if i = 0 then 3 else 1 : ℕ) := by split_ifs <;> decide
  rw [simpleWeylPoint_def, map_mul, map_mul, specialIsogeny_rootSubgroupPoints,
    specialIsogeny_rootSubgroupPoints, specialIsogenyRootIndex_inl, specialIsogenyRootIndex_inr,
    specialIsogenyExponent_inl, specialIsogenyExponent_inr, one_pow, hodd.neg_one_pow,
    simpleWeylPoint_def]

/-- **The exceptional isogeny fixes the longest Weyl representative**: it exchanges the two
pinned words, and the two resulting expressions agree by the braid relation. -/
@[simp]
theorem specialIsogeny_longestWeylPoint :
    specialIsogeny A (longestWeylPoint A) = longestWeylPoint A := by
  rw [longestWeylPoint_def, map_pow, map_mul, specialIsogeny_simpleWeylPoint,
    specialIsogeny_simpleWeylPoint, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← longestWeylPoint_eq_simpleWeylPoint_one_mul_simpleWeylPoint_zero_pow, longestWeylPoint_def]

end

end TauCeti.G2ShortRoot.PrimeField
