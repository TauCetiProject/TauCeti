/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.Points
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.AmbientGroup
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.HalfFrobenius.CharacterMap
import TauCeti.GroupTheory.SpecificGroups.CFSG.OddPowerSteinberg

/-!
# Half-Frobenius Steinberg maps on the canonical ambient group

Let `d` be a Suzuki--Ree index: a Suzuki index `²B₂(2 ^ (2m + 1))`, a Ree index
`²G₂(3 ^ (2m + 1))` or `²F₄(2 ^ (2m + 1))`, or the Tits index, with Dynkin type `t` equal to `B₂`,
`G₂` or `F₄` and defining characteristic `p` equal to `2`, `3` or `2`. Its canonical ambient group
`Gᶜ_d` is the group of points of `G_sc(t)` over the algebraic closure `K` of `𝔽_p`.

The **canonical half-Frobenius** `TauCeti.SuzukiReeIndex.canonicalHalfFrobenius` is the exceptional
isogeny `τ` of `G_sc(t)` in characteristic `p`, as an endomorphism of `Gᶜ_d`. It is pinned by its
values on the positive and negative simple root subgroups,

```text
τ (x_{±αᵢ}(u)) = x_{±α_{σ i}}(u ^ eᵢ),
```

where `σ` is the length permutation `TauCeti.SuzukiReeIndex.lengthPerm` and the exponent `eᵢ` is `1`
on a long and `p` on a short simple root (`TauCeti.SuzukiReeIndex.exponent`). Since these root
subgroups generate `Gᶜ_d`, the values determine `τ`. Its square is the `p`-power Frobenius.

The **canonical Steinberg map** `TauCeti.SuzukiReeIndex.canonicalSteinberg` is the odd power
`Fᶜ = τ ^ (2m + 1)`, for `2m + 1` the field exponent of the index, so that `q = p ^ (2m + 1)` is the
field order (`m = 0` and `Fᶜ = τ` for the Tits index). It acts on the simple root subgroups by
`Fᶜ (x_{±αᵢ}(u)) = x_{±α_{σ i}}(u ^ (p ^ m eᵢ))`, its square is the `q`-power Frobenius, and it
pulls characters of the torus back by the weight map of the root-datum Steinberg map
`TauCeti.SuzukiReeIndex.datumSteinberg`.

## Main definitions

* `TauCeti.SuzukiReeIndex.canonicalHalfFrobenius`: the exceptional isogeny `τ` on `Gᶜ_d`.
* `TauCeti.SuzukiReeIndex.canonicalSteinberg`: the Steinberg map `τ ^ (2m + 1)` on `Gᶜ_d`.

## Main results

* `TauCeti.SuzukiReeIndex.canonicalHalfFrobenius_canonicalRootSubgroup_simpleIndex` and
  `TauCeti.SuzukiReeIndex.canonicalHalfFrobenius_canonicalRootSubgroup_reflectionPerm_simpleIndex`:
  the values of `τ` on the positive and negative simple root subgroups.
* `TauCeti.SuzukiReeIndex.canonicalHalfFrobenius_canonicalHalfFrobenius`: `τ ∘ τ = Frob_p`.
* `TauCeti.SuzukiReeIndex.isCharacterMap_canonicalHalfFrobenius`: `τ` pulls characters back by the
  weight map of the root-datum special isogeny.
* `TauCeti.SuzukiReeIndex.canonicalHalfFrobenius_canonicalTorus`: the values of `τ` on the canonical
  torus.
* `TauCeti.SuzukiReeIndex.canonicalSteinberg_canonicalRootSubgroup_simpleIndex` and
  `TauCeti.SuzukiReeIndex.canonicalSteinberg_canonicalRootSubgroup_reflectionPerm_simpleIndex`:
  the values of `Fᶜ` on the positive and negative simple root subgroups.
* `TauCeti.SuzukiReeIndex.canonicalSteinberg_canonicalSteinberg`: `Fᶜ ∘ Fᶜ = Frob_q`.
* `TauCeti.SuzukiReeIndex.canonicalSteinberg_canonicalTorus`: the values of `Fᶜ` on the canonical
  torus.
* `TauCeti.SuzukiReeIndex.isCharacterMap_canonicalSteinberg`: `Fᶜ` pulls characters back by the
  weight map of `TauCeti.SuzukiReeIndex.datumSteinberg`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 10, Theorem 28, and Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§12.3–12.4 and Chapter 13.
* A.-C. Radu, *On the cohomology of the Ree groups and kernels of exceptional isogenies*,
  arXiv:2108.06291v2, §2.2, for the odd-power construction.
-/

public section

namespace TauCeti.SuzukiReeIndex

open DynkinType LieTypeIndex

noncomputable section

/-- **The canonical half-Frobenius of a Suzuki--Ree index**: the exceptional isogeny `τ` of the
simply connected Chevalley group of type `B₂`, `G₂` or `F₄` in the defining characteristic, as an
endomorphism of the canonical ambient group. It sends `x_{±αᵢ}(u)` to `x_{±α_{σ i}}(u ^ eᵢ)`
(`TauCeti.SuzukiReeIndex.canonicalHalfFrobenius_canonicalRootSubgroup_simpleIndex`), and its square
is the prime-field Frobenius
(`TauCeti.SuzukiReeIndex.canonicalHalfFrobenius_canonicalHalfFrobenius`). -/
def canonicalHalfFrobenius :
    (d : SuzukiReeIndex) → d.val.CanonicalAmbientGroup →* d.val.CanonicalAmbientGroup
  | ⟨⟨.A _ _, _⟩, h⟩ | ⟨⟨.twistedA _ _, _⟩, h⟩ | ⟨⟨.B _ _, _⟩, h⟩ | ⟨⟨.C _ _, _⟩, h⟩
  | ⟨⟨.D _ _, _⟩, h⟩ | ⟨⟨.twistedD _ _, _⟩, h⟩ | ⟨⟨.E6 _, _⟩, h⟩ | ⟨⟨.E7 _, _⟩, h⟩
  | ⟨⟨.E8 _, _⟩, h⟩ | ⟨⟨.F4 _, _⟩, h⟩ | ⟨⟨.G2 _, _⟩, h⟩ | ⟨⟨.twistedE6 _, _⟩, h⟩
  | ⟨⟨.trialityD4 _, _⟩, h⟩ => absurd h (by simp [usesHalfFrobenius_iff])
  | ⟨⟨.suzuki m, hv⟩, _⟩ =>
      haveI := ValidLieTypeIndex.charP_closure_of_characteristic_eq
        (d := ⟨_, hv⟩) (characteristic_suzuki m)
      b2ChevalleyGroupSpecialIsogeny _ _
  | ⟨⟨.reeG2 m, hv⟩, _⟩ =>
      haveI := ValidLieTypeIndex.charP_closure_of_characteristic_eq
        (d := ⟨_, hv⟩) (characteristic_reeG2 m)
      g2ChevalleyGroupSpecialIsogeny _ _
  | ⟨⟨.reeF4 m, hv⟩, _⟩ =>
      haveI := ValidLieTypeIndex.charP_closure_of_characteristic_eq
        (d := ⟨_, hv⟩) (characteristic_reeF4 m)
      f4ChevalleyGroupSpecialIsogeny _ _
  | ⟨⟨.tits, hv⟩, _⟩ =>
      haveI := ValidLieTypeIndex.charP_closure_of_characteristic_eq
        (d := ⟨_, hv⟩) characteristic_tits
      f4ChevalleyGroupSpecialIsogeny _ _

/-- The values of the canonical half-Frobenius on both signs of the simple root subgroups:
`τ (x_{±αᵢ}(u)) = x_{±α_{σ i}}(u ^ eᵢ)`. -/
private theorem canonicalHalfFrobenius_simpleIndex_and_reflectionPerm_simpleIndex
    (d : SuzukiReeIndex) :
    (∀ i (u : d.val.Closure),
      d.canonicalHalfFrobenius (d.val.canonicalRootSubgroup
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) (Multiplicative.ofAdd u)) =
        d.val.canonicalRootSubgroup
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
          (Multiplicative.ofAdd (u ^ d.exponent i))) ∧
    (∀ i (u : d.val.Closure),
      d.canonicalHalfFrobenius (d.val.canonicalRootSubgroup
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) (Multiplicative.ofAdd u)) =
        d.val.canonicalRootSubgroup
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i)))
          (Multiplicative.ofAdd (u ^ d.exponent i))) := by
  -- Each family is handled by the values of the exceptional isogeny of its type.
  have hσ := d.isSpecialNodePerm_lengthPerm
  simp only [ValidLieTypeIndex.canonicalRootSubgroup_def, exponent_eq_ite]
  -- On each family the canonical half-Frobenius is the exceptional isogeny of its type, by the
  -- definition, and the defining characteristic is a numeral.
  obtain ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m | m | m | _, hv⟩, h⟩ := d
  all_goals try { simp [usesHalfFrobenius_iff] at h }
  · have := ValidLieTypeIndex.charP_closure_of_characteristic_eq
      (d := ⟨_, hv⟩) (characteristic_suzuki m)
    simp only [ValidLieTypeIndex.characteristic, characteristic_suzuki]
    exact ⟨b2ChevalleyGroupSpecialIsogeny_simpleIndex _ _ hσ,
      b2ChevalleyGroupSpecialIsogeny_reflectionPerm_simpleIndex _ _ hσ⟩
  · have := ValidLieTypeIndex.charP_closure_of_characteristic_eq
      (d := ⟨_, hv⟩) (characteristic_reeG2 m)
    simp only [ValidLieTypeIndex.characteristic, characteristic_reeG2]
    exact ⟨g2ChevalleyGroupSpecialIsogeny_simpleIndex _ _ hσ,
      g2ChevalleyGroupSpecialIsogeny_reflectionPerm_simpleIndex _ _ hσ⟩
  · have := ValidLieTypeIndex.charP_closure_of_characteristic_eq
      (d := ⟨_, hv⟩) (characteristic_reeF4 m)
    simp only [ValidLieTypeIndex.characteristic, characteristic_reeF4]
    exact ⟨f4ChevalleyGroupSpecialIsogeny_simpleIndex _ _ hσ,
      f4ChevalleyGroupSpecialIsogeny_reflectionPerm_simpleIndex _ _ hσ⟩
  · have := ValidLieTypeIndex.charP_closure_of_characteristic_eq
      (d := ⟨_, hv⟩) characteristic_tits
    simp only [ValidLieTypeIndex.characteristic, characteristic_tits]
    exact ⟨f4ChevalleyGroupSpecialIsogeny_simpleIndex _ _ hσ,
      f4ChevalleyGroupSpecialIsogeny_reflectionPerm_simpleIndex _ _ hσ⟩

variable (d : SuzukiReeIndex)

/-- **The canonical half-Frobenius on a positive simple root subgroup**:
`τ (x_{αᵢ}(u)) = x_{α_{σ i}}(u ^ eᵢ)`, for `σ` the length permutation and `eᵢ` the exponent of the
index, `1` on a long and the defining characteristic on a short simple root. -/
@[simp]
theorem canonicalHalfFrobenius_canonicalRootSubgroup_simpleIndex (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.canonicalHalfFrobenius (d.val.canonicalRootSubgroup
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) u) =
      d.val.canonicalRootSubgroup
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.exponent i)) := by
  have h := (canonicalHalfFrobenius_simpleIndex_and_reflectionPerm_simpleIndex d).1 i
    (Multiplicative.toAdd u)
  rwa [ofAdd_toAdd] at h

/-- **The canonical half-Frobenius on a negative simple root subgroup**:
`τ (x_{-αᵢ}(u)) = x_{-α_{σ i}}(u ^ eᵢ)`, for `σ` the length permutation and `eᵢ` the exponent of
the index. -/
@[simp]
theorem canonicalHalfFrobenius_canonicalRootSubgroup_reflectionPerm_simpleIndex
    (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.canonicalHalfFrobenius (d.val.canonicalRootSubgroup
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) u) =
      d.val.canonicalRootSubgroup
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i)))
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.exponent i)) := by
  have h := (canonicalHalfFrobenius_simpleIndex_and_reflectionPerm_simpleIndex d).2 i
    (Multiplicative.toAdd u)
  rwa [ofAdd_toAdd] at h

/-- **The square of the canonical half-Frobenius is the prime-field Frobenius**:
`τ (τ g) = Frob_p g`, for `p` the defining characteristic of the index and `Frob_p` the entrywise
`p`-power Frobenius `TauCeti.ValidLieTypeIndex.canonicalFrobenius` with exponent `1`. -/
@[simp]
theorem canonicalHalfFrobenius_canonicalHalfFrobenius (g : d.val.CanonicalAmbientGroup) :
    d.canonicalHalfFrobenius (d.canonicalHalfFrobenius g) = d.val.canonicalFrobenius 1 g := by
  -- Both sides send `x_{±αᵢ}(u)` to `x_{±αᵢ}(u ^ p)`, because the length permutation is an
  -- involution and `eᵢ e_{σ i} = p`, and these elements generate the canonical ambient group.
  have h : d.canonicalHalfFrobenius.comp d.canonicalHalfFrobenius = d.val.canonicalFrobenius 1 := by
    refine d.val.canonicalAmbientGroup_hom_ext (fun i u => ?_) (fun i u => ?_) <;>
    · simp only [MonoidHom.comp_apply, canonicalHalfFrobenius_canonicalRootSubgroup_simpleIndex,
        canonicalHalfFrobenius_canonicalRootSubgroup_reflectionPerm_simpleIndex,
        ValidLieTypeIndex.canonicalFrobenius_canonicalRootSubgroup, lengthPerm_lengthPerm,
        ← pow_mul, exponent_mul_exponent_lengthPerm, pow_one, toAdd_ofAdd]
  exact DFunLike.congr_fun h g

/-- The square relation `τ ^ 2 = Frob_p` as an equation in the endomorphism monoid. -/
theorem canonicalHalfFrobenius_sq :
    HPow.hPow (α := Monoid.End d.val.CanonicalAmbientGroup) d.canonicalHalfFrobenius 2 =
      d.val.canonicalFrobenius 1 :=
  (pow_two (M := Monoid.End _) _).trans
    (MonoidHom.ext d.canonicalHalfFrobenius_canonicalHalfFrobenius)

/-- **The character map of the canonical half-Frobenius**: on the canonical torus, `τ` pulls
characters back by the weight map of the root-datum special isogeny
`TauCeti.SuzukiReeIndex.datumSpecialIsogeny`. -/
theorem isCharacterMap_canonicalHalfFrobenius :
    IsCharacterMap d.val.canonicalTorus d.canonicalHalfFrobenius
      d.datumSpecialIsogeny.weightMap := by
  rw [ValidLieTypeIndex.canonicalTorus_def]
  refine d.isCharacterMap_datumSpecialIsogeny_of_rootSubgroupPoints d.canonicalHalfFrobenius 1
    (fun i u => ?_) (fun i u => ?_)
  · have h := d.canonicalHalfFrobenius_canonicalRootSubgroup_simpleIndex i u
    rw [ValidLieTypeIndex.canonicalRootSubgroup_def,
      ValidLieTypeIndex.canonicalRootSubgroup_def] at h
    rw [Pi.one_apply, Units.val_one, one_mul]
    exact h
  · have h := d.canonicalHalfFrobenius_canonicalRootSubgroup_reflectionPerm_simpleIndex i u
    rw [ValidLieTypeIndex.canonicalRootSubgroup_def,
      ValidLieTypeIndex.canonicalRootSubgroup_def] at h
    rw [Pi.one_apply, inv_one, Units.val_one, one_mul]
    exact h

/-- **The canonical half-Frobenius on the canonical torus**: in fundamental-weight coordinates,
`τ (T s) = T (j ↦ s (σ j) ^ e_{σ j})`, for `σ` the length permutation and `e` the exponent of the
index. -/
@[simp]
theorem canonicalHalfFrobenius_canonicalTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    d.canonicalHalfFrobenius (d.val.canonicalTorus s) =
      d.val.canonicalTorus (fun j => s (d.lengthPerm j) ^ d.exponent (d.lengthPerm j)) := by
  rw [d.isCharacterMap_canonicalHalfFrobenius.map_apply]
  congr 1
  funext j
  -- The special isogeny pulls the basic character at `j` back to `e_{σ j}` times the basic
  -- character at `σ j`.
  have h : d.datumSpecialIsogeny.weightMap (Pi.single j 1) =
      Pi.single (d.lengthPerm j) (d.exponent (d.lengthPerm j) : ℤ) := by
    funext i
    rw [datumSpecialIsogeny_weightMap_apply]
    by_cases hi : i = d.lengthPerm j
    · subst hi
      simp [lengthPerm_lengthPerm]
    · have hj : d.lengthPerm i ≠ j := fun hij => hi (by rw [← hij, lengthPerm_lengthPerm])
      simp [hi, hj]
  rw [torusPointMap_apply, h, torusCharacter_single, zpow_natCast]

/-! ### The canonical Steinberg map -/

/-- **The canonical Steinberg map of a Suzuki--Ree index**: the odd power `τ ^ (2m + 1)` of the
canonical half-Frobenius, for `2m + 1` the field exponent of the index. Its square is the
`q`-power Frobenius (`TauCeti.SuzukiReeIndex.canonicalSteinberg_canonicalSteinberg`). -/
def canonicalSteinberg : d.val.CanonicalAmbientGroup →* d.val.CanonicalAmbientGroup :=
  HPow.hPow (α := Monoid.End d.val.CanonicalAmbientGroup) d.canonicalHalfFrobenius
    d.val.fieldExponent

/-- The canonical Steinberg map is the power of the canonical half-Frobenius with the field
exponent of the index. -/
theorem canonicalSteinberg_def :
    d.canonicalSteinberg =
      HPow.hPow (α := Monoid.End d.val.CanonicalAmbientGroup) d.canonicalHalfFrobenius
        d.val.fieldExponent :=
  (rfl)

/-- **The canonical Steinberg map on a positive simple root subgroup**:
`Fᶜ (x_{αᵢ}(u)) = x_{α_{σ i}}(u ^ (p ^ m eᵢ))`, for `σ` the length permutation, `eᵢ` the exponent of
the index and `2m + 1` its field exponent. -/
@[simp]
theorem canonicalSteinberg_canonicalRootSubgroup_simpleIndex (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.canonicalSteinberg (d.val.canonicalRootSubgroup
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) u) =
      d.val.canonicalRootSubgroup
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^
          (d.val.characteristic ^ d.halfExponent * d.exponent i))) := by
  rw [canonicalSteinberg_def]
  -- The odd-power lemmas evaluate `τ ^ (2m + 1)` through the coercion of `Monoid.End`, which is
  -- definitionally that of the bundled homomorphism `Fᶜ`.
  exact d.pow_fieldExponent_apply_lengthPerm
    (x := fun j => d.val.canonicalRootSubgroup
      (d.val.dynkinType.simpleIndex d.val.dynkinType_valid j))
    d.canonicalHalfFrobenius_canonicalRootSubgroup_simpleIndex i u

/-- **The canonical Steinberg map on a negative simple root subgroup**:
`Fᶜ (x_{-αᵢ}(u)) = x_{-α_{σ i}}(u ^ (p ^ m eᵢ))`, for `σ` the length permutation, `eᵢ` the
exponent of the index and `2m + 1` its field exponent. -/
@[simp]
theorem canonicalSteinberg_canonicalRootSubgroup_reflectionPerm_simpleIndex
    (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.canonicalSteinberg (d.val.canonicalRootSubgroup
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) u) =
      d.val.canonicalRootSubgroup
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i)))
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^
          (d.val.characteristic ^ d.halfExponent * d.exponent i))) := by
  rw [canonicalSteinberg_def]
  -- The odd-power lemmas evaluate `τ ^ (2m + 1)` through the coercion of `Monoid.End`, which is
  -- definitionally that of the bundled homomorphism `Fᶜ`.
  exact d.pow_fieldExponent_apply_lengthPerm
    (x := fun j => d.val.canonicalRootSubgroup
      ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid j)
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid j)))
    d.canonicalHalfFrobenius_canonicalRootSubgroup_reflectionPerm_simpleIndex i u

/-- **The square of the canonical Steinberg map is the `q`-power Frobenius**: `Fᶜ (Fᶜ g)` is the
canonical Frobenius of `g` for the field exponent of the index. -/
@[simp]
theorem canonicalSteinberg_canonicalSteinberg (g : d.val.CanonicalAmbientGroup) :
    d.canonicalSteinberg (d.canonicalSteinberg g) =
      d.val.canonicalFrobenius d.val.fieldExponent g := by
  have h := d.pow_fieldExponent_pow_fieldExponent d.canonicalHalfFrobenius_canonicalHalfFrobenius g
  rw [d.val.canonicalFrobenius_pow 1 d.val.fieldExponent, one_mul] at h
  rw [canonicalSteinberg_def]
  -- The odd-power lemmas evaluate `τ ^ (2m + 1)` through the coercion of `Monoid.End`, which is
  -- definitionally that of the bundled homomorphism `Fᶜ`.
  exact h

/-- **The canonical Steinberg map on the canonical torus**: in fundamental-weight coordinates,
`Fᶜ (T s) = T (j ↦ s (σ j) ^ (p ^ m e_{σ j}))`, for `σ` the length permutation, `e` the exponent of
the index and `2m + 1` its field exponent. -/
@[simp]
theorem canonicalSteinberg_canonicalTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    d.canonicalSteinberg (d.val.canonicalTorus s) =
      d.val.canonicalTorus (fun j => s (d.lengthPerm j) ^
        (d.val.characteristic ^ d.halfExponent * d.exponent (d.lengthPerm j))) := by
  -- The torus is a one-parameter map with parameters in `Fin r → Kˣ`: `τ` carries it to the
  -- relabelled and rescaled torus, with parameter exponent `1`, on which `τ ∘ τ = Frob_p`.
  have h := d.pow_fieldExponent_apply_pow (τ := d.canonicalHalfFrobenius) (c := 1)
    (x := d.val.canonicalTorus)
    (y := fun t => d.val.canonicalTorus fun j => t (d.lengthPerm j) ^ d.exponent (d.lengthPerm j))
    (fun t => by
      rw [pow_one]
      exact d.canonicalHalfFrobenius_canonicalTorus t)
    (fun t => (d.canonicalHalfFrobenius_canonicalHalfFrobenius _).trans
      ((d.val.canonicalFrobenius_canonicalTorus 1 _).trans (by
        rw [pow_one]
        congr 1
        funext j
        simp only [Pi.pow_apply, ← pow_mul, mul_comm]))) s
  rw [mul_one] at h
  simp only [Pi.pow_apply, ← pow_mul] at h
  rw [canonicalSteinberg_def]
  -- As above, through the coercion of `Monoid.End`.
  exact h

/-- **The character map of the canonical Steinberg map**: on the canonical torus, `Fᶜ` pulls
characters back by the weight map of the root-datum Steinberg map
`TauCeti.SuzukiReeIndex.datumSteinberg`. -/
theorem isCharacterMap_canonicalSteinberg :
    IsCharacterMap d.val.canonicalTorus d.canonicalSteinberg d.datumSteinberg.weightMap := by
  rw [datumSteinberg_weightMap_eq_pow, canonicalSteinberg_def]
  exact d.isCharacterMap_canonicalHalfFrobenius.pow d.val.fieldExponent

end

end TauCeti.SuzukiReeIndex
