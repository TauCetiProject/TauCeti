/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.WeightTorus
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.CharacterMap

/-!
# The split torus in the Ree F₄ fixed-point group

For `q = 2^(2m+1)` put `θ = 2^m`, so that `2θ² = q`. The exceptional isogeny of the
characteristic-two carrier of type `F₄` sends the torus point with fundamental-weight
coordinates `(s₀, s₁, s₂, s₃)` to `(s₃², s₂², s₁, s₀)`, and the Steinberg endomorphism of the
Ree group `²F₄(q)`, its `(2m+1)`-st power, sends it to

```text
(s₃^(2θ), s₂^(2θ), s₁^θ, s₀^θ).
```

Its fixed points in the ambient weight torus are therefore exactly the points
`(a, b, b^θ, a^θ)` with `a` and `b` nonzero elements of the field with `q` elements.

We embed two copies of the units of that field into the actual Steinberg fixed-point group. The
embedding exhausts the intersection of the fixed-point group with the ambient weight torus, and
its image has order `(q - 1)²`. This is the torus of the Ree group, of rank two. No comparison
with a different realization of the Ree groups is used.

## Main declarations

* `TauCeti.ReeF4LieIndex.steinberg_weightTorusPoints`: the Steinberg endomorphism on the
  ambient weight torus.
* `TauCeti.ReeF4LieIndex.weightTorusPoints_mem_fixedSubgroup_steinberg_iff`: its fixed points
  there.
* `TauCeti.ReeF4LieIndex.fixedTorus`: the torus of the fixed-point group.
* `TauCeti.ReeF4LieIndex.mem_range_fixedTorus_iff`: it is the intersection of the fixed-point
  group with the ambient weight torus.
* `TauCeti.ReeF4LieIndex.natCard_range_fixedTorus`: it has order `(q - 1)²`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§13.7 and 14.1.
* R. Steinberg, *Endomorphisms of linear algebraic groups*, Memoirs AMS **80** (1968), §11.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (F₄)*,
  Amer. J. Math. **83** (1961), 401–420.
-/

public section

noncomputable section

namespace TauCeti.ReeF4LieIndex

open F4ShortRoot.PrimeField

variable (d : ReeF4LieIndex)

/-! ### The ambient weight torus -/

/-- The indexed weight torus has the same points as the weight torus of the carrier: the two
differ by the identification of the rank of the index with four. -/
theorem range_weightTorus :
    d.weightTorus.range = (weightTorusPoints d.val.Closure).range := by
  ext g
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (d.weightTorus_apply s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨fun i ↦ s (finCongr d.rank_eq_four i), ?_⟩
    rw [weightTorus_apply]
    simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]

/-- The indexed weight torus has unique fundamental-weight parameters. -/
theorem weightTorus_injective : Function.Injective d.weightTorus := by
  intro s t h
  rw [weightTorus_apply, weightTorus_apply] at h
  funext i
  simpa only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using
    congrFun (weightTorusPoints_injective d.val.Closure h) (finCongr d.rank_eq_four i)

/-- The half-Frobenius reverses the four weight-torus coordinates and squares the two that move
to the first two places. -/
@[simp]
theorem halfFrobenius_weightTorusPoints (s : Fin 4 → d.val.Closureˣ) :
    d.halfFrobenius (weightTorusPoints d.val.Closure s) =
      weightTorusPoints d.val.Closure ![s 3 ^ 2, s 2 ^ 2, s 1, s 0] := by
  rw [halfFrobenius_def, specialIsogeny_weightTorusPoints,
    DynkinType.f4SpecialIsogenyTorusMap_def]

/-- **The Ree Steinberg map on the ambient weight torus.** For the parameter `q = 2^(2m+1)` it
reverses the four coordinates, with exponent `2^(m+1)` on the two that move to the first two
places and `2^m` on the other two. -/
@[simp]
theorem steinberg_weightTorusPoints (s : Fin 4 → d.val.Closureˣ) :
    d.steinberg (weightTorusPoints d.val.Closure s) =
      weightTorusPoints d.val.Closure
        ![s 3 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1),
          s 2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1),
          s 1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent,
          s 0 ^ 2 ^ d.toSuzukiReeIndex.halfExponent] := by
  let reverse (t : Fin 4 → d.val.Closureˣ) : Fin 4 → d.val.Closureˣ :=
    ![t 3 ^ 2, t 2 ^ 2, t 1, t 0]
  -- The odd-power lemma uses the composition monoid; the pointwise rules use `MonoidHom`.
  have h := d.toSuzukiReeIndex.pow_fieldExponent_apply_pow
    (τ := d.halfFrobenius) (x := fun t ↦ weightTorusPoints d.val.Closure t)
    (y := fun t ↦ weightTorusPoints d.val.Closure (reverse t)) (c := 1)
    (fun t ↦ by simpa only [pow_one, reverse] using! d.halfFrobenius_weightTorusPoints t)
    (fun t ↦ by
      -- Unfold the one-parameter map `y`, so that the half-Frobenius is applied twice to a
      -- torus point.
      change d.halfFrobenius (d.halfFrobenius (weightTorusPoints d.val.Closure (reverse t))) = _
      rw [d.halfFrobenius_halfFrobenius, primeFrobenius_def, frobenius_weightTorusPoints]
      apply congrArg (weightTorusPoints d.val.Closure)
      funext i
      simp only [reverse, Pi.pow_apply, characteristic_eq_two, pow_one]
      fin_cases i <;> rfl) s
  rw [steinberg_def]
  refine h.trans ?_
  apply congrArg (weightTorusPoints d.val.Closure)
  funext i
  fin_cases i <;>
    simp [reverse, characteristic_eq_two, pow_succ, pow_mul]

/-- The two exponents of the Steinberg map on the weight torus multiply to the field order:
`2^m * 2^(m+1) = q` for `q = 2^(2m+1)`. -/
theorem two_pow_halfExponent_mul_two_pow_halfExponent_add_one :
    2 ^ d.toSuzukiReeIndex.halfExponent * 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) =
      d.val.fieldOrder := by
  simpa only [characteristic_eq_two] using
    d.toSuzukiReeIndex.fieldOrder_eq_characteristic_pow_halfExponent_mul.symm

/-- **The fixed points of the Steinberg map in the ambient weight torus.** A torus point is fixed
precisely when its first two parameters are `q`-rational and the last two are their
`2^m`-th powers, in reverse order. -/
theorem weightTorusPoints_mem_fixedSubgroup_steinberg_iff (s : Fin 4 → d.val.Closureˣ) :
    weightTorusPoints d.val.Closure s ∈ fixedSubgroup d.steinberg ↔
      s 0 ^ d.val.fieldOrder = s 0 ∧ s 1 ^ d.val.fieldOrder = s 1 ∧
        s 2 = s 1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent ∧
        s 3 = s 0 ^ 2 ^ d.toSuzukiReeIndex.halfExponent := by
  rw [mem_fixedSubgroup, steinberg_weightTorusPoints,
    (weightTorusPoints_injective d.val.Closure).eq_iff]
  constructor
  · intro h
    have h0 : s 3 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) = s 0 := congrFun h 0
    have h1 : s 2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) = s 1 := congrFun h 1
    have h2 : s 1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent = s 2 := congrFun h 2
    have h3 : s 0 ^ 2 ^ d.toSuzukiReeIndex.halfExponent = s 3 := congrFun h 3
    refine ⟨?_, ?_, h2.symm, h3.symm⟩
    · rw [← d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, pow_mul, h3, h0]
    · rw [← d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, pow_mul, h2, h1]
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · -- Evaluate the vector at the `Fin` constructor produced by `fin_cases` before rewriting.
      change s 3 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) = s 0
      rw [h3, ← pow_mul, d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, h0]
    · -- As in the previous case, evaluate the vector first.
      change s 2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) = s 1
      rw [h2, ← pow_mul, d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, h1]
    · exact h2.symm
    · exact h3.symm

/-! ### The torus of the fixed-point group -/

/-- The fundamental-weight coordinates `(a, b, b^(2^m), a^(2^m))` of the torus of the fixed-point
group. -/
private def torusParameters : d.val.fixedFieldˣ × d.val.fixedFieldˣ →* (Fin 4 → d.val.Closureˣ) :=
  MonoidHom.pi
    ![(Units.map d.val.fixedField.subtype.toMonoidHom).comp (MonoidHom.fst _ _),
      (Units.map d.val.fixedField.subtype.toMonoidHom).comp (MonoidHom.snd _ _),
      (powMonoidHom (2 ^ d.toSuzukiReeIndex.halfExponent)).comp
        ((Units.map d.val.fixedField.subtype.toMonoidHom).comp (MonoidHom.snd _ _)),
      (powMonoidHom (2 ^ d.toSuzukiReeIndex.halfExponent)).comp
        ((Units.map d.val.fixedField.subtype.toMonoidHom).comp (MonoidHom.fst _ _))]

private theorem torusParameters_apply (t : d.val.fixedFieldˣ × d.val.fixedFieldˣ) :
    d.torusParameters t =
      ![Units.map d.val.fixedField.subtype.toMonoidHom t.1,
        Units.map d.val.fixedField.subtype.toMonoidHom t.2,
        Units.map d.val.fixedField.subtype.toMonoidHom t.2 ^
          2 ^ d.toSuzukiReeIndex.halfExponent,
        Units.map d.val.fixedField.subtype.toMonoidHom t.1 ^
          2 ^ d.toSuzukiReeIndex.halfExponent] := by
  funext i
  rw [torusParameters, MonoidHom.pi_apply]
  fin_cases i <;> rfl

/-- **The torus of the Ree fixed-point group**, parametrized faithfully by two nonzero elements
`a` and `b` of the fixed field. Its ambient fundamental-weight coordinates are
`(a, b, b^(2^m), a^(2^m))`. -/
def fixedTorus : d.val.fixedFieldˣ × d.val.fixedFieldˣ →* d.FixedPoints :=
  ((weightTorusPoints d.val.Closure).comp d.torusParameters).codRestrict
    (fixedSubgroup d.steinberg) fun t ↦ by
      rw [MonoidHom.comp_apply, torusParameters_apply,
        weightTorusPoints_mem_fixedSubgroup_steinberg_iff]
      exact ⟨Units.ext (d.val.mem_fixedField.mp (t.1 : d.val.fixedField).property),
        Units.ext (d.val.mem_fixedField.mp (t.2 : d.val.fixedField).property), rfl, rfl⟩

/-- The torus embedding has the specified fundamental-weight coordinates in the actual
algebraic-closure carrier. -/
@[simp]
theorem coe_fixedTorus (t : d.val.fixedFieldˣ × d.val.fixedFieldˣ) :
    (d.fixedTorus t : d.AmbientGroup) = weightTorusPoints d.val.Closure
      ![Units.map d.val.fixedField.subtype.toMonoidHom t.1,
        Units.map d.val.fixedField.subtype.toMonoidHom t.2,
        Units.map d.val.fixedField.subtype.toMonoidHom t.2 ^
          2 ^ d.toSuzukiReeIndex.halfExponent,
        Units.map d.val.fixedField.subtype.toMonoidHom t.1 ^
          2 ^ d.toSuzukiReeIndex.halfExponent] :=
  congrArg (weightTorusPoints d.val.Closure) (d.torusParameters_apply t)

/-- Distinct pairs of nonzero fixed-field parameters give distinct Ree torus elements. -/
theorem fixedTorus_injective : Function.Injective d.fixedTorus := by
  intro t u h
  have hp := weightTorusPoints_injective d.val.Closure
    ((d.coe_fixedTorus t).symm.trans
      ((congrArg (fun g : d.FixedPoints ↦ (g : d.AmbientGroup)) h).trans (d.coe_fixedTorus u)))
  exact Prod.ext (Units.map_injective Subtype.val_injective (congrFun hp 0))
    (Units.map_injective Subtype.val_injective (congrFun hp 1))

/-- **The embedded Ree torus is exactly the intersection of the ambient weight torus with the
Steinberg fixed points.** -/
theorem mem_range_fixedTorus_iff (g : d.FixedPoints) :
    g ∈ d.fixedTorus.range ↔ (g : d.AmbientGroup) ∈ d.weightTorus.range := by
  rw [range_weightTorus]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (d.coe_fixedTorus t).symm⟩
  · rintro ⟨s, hs⟩
    have hmem : weightTorusPoints d.val.Closure s ∈ fixedSubgroup d.steinberg := by
      rw [hs]
      exact g.property
    obtain ⟨h0, h1, h2, h3⟩ := (d.weightTorusPoints_mem_fixedSubgroup_steinberg_iff s).mp hmem
    let a : d.val.fixedField := ⟨s 0, d.val.mem_fixedField.mpr (congrArg Units.val h0)⟩
    let b : d.val.fixedField := ⟨s 1, d.val.mem_fixedField.mpr (congrArg Units.val h1)⟩
    have ha : a ≠ 0 := fun h ↦ (s 0).ne_zero (congrArg Subtype.val h)
    have hb : b ≠ 0 := fun h ↦ (s 1).ne_zero (congrArg Subtype.val h)
    refine ⟨(Units.mk0 a ha, Units.mk0 b hb), Subtype.ext ?_⟩
    rw [coe_fixedTorus, ← hs]
    apply congrArg (weightTorusPoints d.val.Closure)
    funext i
    fin_cases i
    · exact Units.ext rfl
    · exact Units.ext rfl
    · exact Units.ext (congrArg Units.val h2).symm
    · exact Units.ext (congrArg Units.val h3).symm

/-- **The torus of the Ree fixed-point group has order `(q - 1)²`.** -/
theorem natCard_range_fixedTorus :
    Nat.card d.fixedTorus.range = (d.val.fieldOrder - 1) ^ 2 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective d.fixedTorus_injective).toEquiv, Nat.card_prod,
    Nat.card_units, d.val.card_fixedField, sq]

end TauCeti.ReeF4LieIndex
