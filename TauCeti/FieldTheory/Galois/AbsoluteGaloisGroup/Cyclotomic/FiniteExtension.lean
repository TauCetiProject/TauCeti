/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The cyclotomic character along a finite extension

Let `L/K` be a finite extension embedded in a separable closure `Kˢ` by `σ`. The absolute Galois
group `G_L` is identified with the open subgroup of `G_K` fixing `σ(L)`, and
`absoluteGaloisGroupExtend K L σ : G_L →* G_K` is the resulting embedding. Since `G_L` acts on the
roots of unity of `Lˢ = Kˢ` through this embedding, the `p`-adic cyclotomic character of `G_L` is
the restriction of that of `G_K`:

```text
χ_K (absoluteGaloisGroupExtend K L σ τ) = χ_L τ.
```

This is the comparison through which a statement about the cyclotomic character of `G_K`, such as
its value on the image of a local Artin symbol, passes to finite extensions of `K` by norm
functoriality.

When `L/K` is finite separable, `G_L` is a subgroup of index `[L : K]` in `G_K`, and the relative
index of the two images divides `[L : K]`. Over `ℚ_p` the cyclotomic character is
surjective, so the cyclotomic image of a finite extension `K` of `ℚ_p` has index dividing
`[K : ℚ_p]` in `ℤ_pˣ`. For instance, when `[K : ℚ₂]` is odd the image is an open subgroup of the
pro-`2` group `ℤ₂ˣ` of odd index, hence all of `ℤ₂ˣ`; while `ℚ₂(i)` has image `1 + 4ℤ₂`, of
index `2 = [ℚ₂(i) : ℚ₂]`.

The characters `localCyclotomicCharacter p K` are defined on Mathlib's absolute Galois group, at the
algebraic closure, while `absoluteGaloisGroupExtend` is built from separable closures. The
comparison therefore first computes the character at the separable closure
(`cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv`). Both steps are instances of the
naturality of the cyclotomic character, `TauCeti.cyclotomicCharacter_eq_of_injective`. No
hypothesis on the characteristic is needed: when `p` is the characteristic, all characters
involved are trivial.

## Main results

* `TauCeti.cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv`: the cyclotomic character of
  `G_K` may be computed on the separable closure.
* `TauCeti.localCyclotomicCharacter_absoluteGaloisGroupExtend`,
  `TauCeti.localCyclotomicCharacter_comp_absoluteGaloisGroupExtend`: the cyclotomic character of
  `G_L` is that of `G_K` read through `absoluteGaloisGroupExtend K L σ`.
* `TauCeti.relIndex_range_localCyclotomicCharacter_dvd_finrank`: for a separable extension
  `L/K`, the relative index of these images divides `[L : K]`.
* `TauCeti.isOpen_range_localCyclotomicCharacter_of_finiteIndex`: if the image over `K` has
  finite index, the image over any finite extension `L/K` is open.
* `TauCeti.range_localCyclotomicCharacter_le_ratPadic`: the comparison with `ℚ_p`; the
  cyclotomic image of a finite extension `K` of `ℚ_p` has relative index dividing `[K : ℚ_p]`
  in the image of `G_{ℚ_p}`.
* `TauCeti.isOpen_range_localCyclotomicCharacter`: that image is an open subgroup of `ℤ_pˣ`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §4.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- **The cyclotomic character at the separable closure.** The cyclotomic character of
`g ∈ Gal(AlgebraicClosure K/K)` is that of its restriction to the separable closure. -/
@[simp]
theorem cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv (g : Field.absoluteGaloisGroup K) :
    cyclotomicCharacter (SeparableClosure K) p
        (absoluteGaloisGroupRestrictEquiv K g : AbsoluteGaloisGroup K).toRingEquiv =
      localCyclotomicCharacter p K g := by
  rw [localCyclotomicCharacter_apply]
  -- The algebra map of the intermediate field `SeparableClosure K` is its coercion
  -- (`IntermediateField.algebraMap_apply`), so restriction intertwines the two automorphisms.
  exact (cyclotomicCharacter_eq_of_injective p
    (algebraMap (SeparableClosure K) (AlgebraicClosure K)).injective
    (fun _ x _ ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply K g x).symm)
    fun H i ↦ let ⟨_, hζ⟩ := H i; hζ.exists_isPrimitiveRoot_of_isSepClosed K).symm

variable (L : Type*) [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)
  [FiniteDimensional K L]

/-- **The cyclotomic character along a finite extension.** For `L/K` finite embedded in `Kˢ` by
`σ`, the cyclotomic character of `τ ∈ G_L` is that of its image in `G_K`. -/
theorem localCyclotomicCharacter_absoluteGaloisGroupExtend (τ : Field.absoluteGaloisGroup L) :
    localCyclotomicCharacter p K (absoluteGaloisGroupExtend K L σ τ) =
      localCyclotomicCharacter p L τ := by
  rw [← cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv,
    ← cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv]
  exact cyclotomicCharacter_eq_of_injective p
    (f := (separableClosureRingEquiv K L σ).toRingHom) (separableClosureRingEquiv K L σ).injective
    (fun _ x _ ↦ absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L σ τ x)
    fun H i ↦ let ⟨ζ, hζ⟩ := H i
      ⟨_, hζ.map_of_injective (separableClosureRingEquiv K L σ).symm.injective⟩

/-- **The cyclotomic character of `G_L` is that of `G_K` read through
`absoluteGaloisGroupExtend K L σ`.** -/
@[simp]
theorem localCyclotomicCharacter_comp_absoluteGaloisGroupExtend :
    (localCyclotomicCharacter p K).comp (absoluteGaloisGroupExtend K L σ) =
      localCyclotomicCharacter p L :=
  MonoidHom.ext (localCyclotomicCharacter_absoluteGaloisGroupExtend p K L σ)

/-! ### The cyclotomic image along a finite extension -/

omit [FiniteDimensional K L] in
/-- **The cyclotomic image of `G_L` has index dividing `[L : K]` in that of `G_K`**, for a
separable extension `L/K`: when it is finite, it is the image of the subgroup `G_L` of `G_K`, which
has index `[L : K]`; otherwise `[L : K] = 0` by convention. -/
theorem relIndex_range_localCyclotomicCharacter_dvd_finrank [Algebra.IsSeparable K L] :
    (localCyclotomicCharacter p L).range.relIndex (localCyclotomicCharacter p K).range ∣
      Module.finrank K L := by
  by_cases hL : FiniteDimensional K L
  swap
  · rw [Module.finrank_of_not_finite hL]
    exact dvd_zero _
  -- Both images are images under `χ_K`, of `G_L` and of `G_K`, so the relative index is that of
  -- `G_L ⊔ ker χ_K` in `G_K`, which divides the index `[L : K]` of `G_L`.
  rw [← localCyclotomicCharacter_comp_absoluteGaloisGroupExtend p K L IsSepClosed.lift,
    MonoidHom.range_comp, MonoidHom.range_eq_map (localCyclotomicCharacter p K)]
  simpa [Subgroup.relIndex_map_map, index_range_absoluteGaloisGroupExtend] using
    Subgroup.index_dvd_of_le
      (le_sup_left (a := (absoluteGaloisGroupExtend K L IsSepClosed.lift).range)
        (b := (localCyclotomicCharacter p K).ker))

/-- If the cyclotomic image over `K` has finite index in `ℤ_pˣ`, the image over any finite
extension `L/K` is open. Only the separable part of the extension changes the image. -/
theorem isOpen_range_localCyclotomicCharacter_of_finiteIndex
    [hK : (localCyclotomicCharacter p K).range.FiniteIndex] :
    IsOpen ((localCyclotomicCharacter p L).range : Set ℤ_[p]ˣ) := by
  rw [range_localCyclotomicCharacter_eq_of_isPurelyInseparable p (separableClosure K L) L]
  have hrel : (localCyclotomicCharacter p (separableClosure K L)).range.IsFiniteRelIndex
      (localCyclotomicCharacter p K).range :=
    ⟨ne_zero_of_dvd_ne_zero Module.finrank_pos.ne'
      (relIndex_range_localCyclotomicCharacter_dvd_finrank p K (separableClosure K L))⟩
  have := Subgroup.isFiniteRelIndex_top_iff.mp
    (hrel.trans (Subgroup.isFiniteRelIndex_top_iff.mpr hK))
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (isClosed_range_localCyclotomicCharacter p (separableClosure K L))

/-! ### The cyclotomic image of a finite extension of `ℚ_p` -/

variable [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- **The cyclotomic image of a finite extension `K` of `ℚ_p` inside that of `G_{ℚ_p}`**: it is a
subgroup of relative index dividing `[K : ℚ_p]`. -/
theorem range_localCyclotomicCharacter_le_ratPadic :
    (localCyclotomicCharacter p K).range ≤ (localCyclotomicCharacter p ℚ_[p]).range ∧
      (localCyclotomicCharacter p K).range.relIndex (localCyclotomicCharacter p ℚ_[p]).range ∣
        Module.finrank ℚ_[p] K :=
  ⟨range_localCyclotomicCharacter_le_range p ℚ_[p] K,
    relIndex_range_localCyclotomicCharacter_dvd_finrank p ℚ_[p] K⟩

/-- **The cyclotomic image of a finite extension `K` of `ℚ_p` is open in `ℤ_pˣ`**: it is closed,
and its index divides `[K : ℚ_p]` since the cyclotomic character of `G_{ℚ_p}` is surjective. -/
theorem isOpen_range_localCyclotomicCharacter :
    IsOpen ((localCyclotomicCharacter p K).range : Set ℤ_[p]ˣ) := by
  have : (localCyclotomicCharacter p ℚ_[p]).range.FiniteIndex := by
    simp [Subgroup.finiteIndex_iff, range_localCyclotomicCharacter_ratPadic]
  exact isOpen_range_localCyclotomicCharacter_of_finiteIndex p ℚ_[p] K

end TauCeti
