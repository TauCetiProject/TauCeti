/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
public import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
public import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# The unit group of a Hilbert cusp

Let `K` be a totally real field with ring of integers `𝓞 K`. At a cusp of a Hilbert modular
variety of tame level `n`, given by fractional ideals `b ⊆ b′` with `b′ ⊆ n⁻¹ b`, the diagonal
part of the cusp stabilizer is the group `o_C^×` of pairs `(u, ε)` of units of `𝓞 K` with `ε`
totally positive and

`u - 1 ∈ n b′ b⁻¹`,  `u ε - 1 ∈ b b′⁻¹`.

Both ideals are integral under the hypotheses on `b` and `b′`. Here they are arbitrary ideals
`I` and `J` of `𝓞 K`, and `TauCeti.HilbertCusp.cuspUnits I J` is the subgroup of
`(𝓞 K)ˣ × (𝓞 K)ˣ` of pairs `(u, ε)` with `ε` totally positive, `u - 1 ∈ I` and
`u ε - 1 ∈ J`. The stabilizer is an extension of this group by the unipotent translations, and
`(u, ε)` acts on the character and cocharacter lattices of the cusp through the multiplier
`u² ε` (`TauCeti.HilbertCusp.unitMultiplier`), which is a totally positive unit.

The pairs with `ε = 1` form the group `o_{C,1}^×` of units `u` with `u - 1 ∈ I ⊓ J`
(`TauCeti.HilbertCusp.cuspUnitsOne`). It is the group of units congruent to one modulo the
ideal `I ⊓ J`, so for nonzero `I` and `J` it has finite index in `(𝓞 K)ˣ`; its elements act
on the character lattice through `u²`. This finite-index group is the one along whose orbits
Koecher's principle propagates nonvanishing Fourier coefficients
(`TauCeti.HilbertCusp.bounded_cusp_support_is_positive`). The whole group
`o_C^×` has finite index in `(𝓞 K)ˣ × (𝓞 K)ˣ`.

## Main definitions

* `TauCeti.HilbertCusp.cuspUnits I J`: the pairs `(u, ε)` of units with `ε` totally positive,
  `u - 1 ∈ I` and `u ε - 1 ∈ J`.
* `TauCeti.HilbertCusp.unitMultiplier`: the homomorphism `(u, ε) ↦ u² ε`.
* `TauCeti.HilbertCusp.cuspUnitsOne I J`: the units `u` with `(u, 1) ∈ cuspUnits I J`.

## Main statements

* `TauCeti.HilbertCusp.unitMultiplier_mem_totallyPositiveIntegerUnits`: the multiplier of a
  cusp unit is totally positive.
* `TauCeti.HilbertCusp.cuspUnitsOne_eq_unitsCongruenceSubgroup`: for `I ⊓ J ≠ ⊥`, the units
  with `ε = 1` are the units congruent to one modulo `I ⊓ J`.
* `TauCeti.HilbertCusp.finiteIndex_cuspUnitsOne` and
  `TauCeti.HilbertCusp.finiteIndex_cuspUnits`: for nonzero `I` and `J` both groups have finite
  index.

## References

* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour `Γ₁(c, n)`*, in *Geometric aspects of Dwork theory*, de Gruyter (2004),
  Proposition 3.3(iv)–(v), pp. 533–534.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.HilbertCusp

variable {K : Type*} [Field K]

/-! ### The cusp unit group -/

/-- The *unit group of a Hilbert cusp*: the pairs `(u, ε)` of units of `𝓞 K` with `ε` totally
positive, `u - 1 ∈ I` and `u ε - 1 ∈ J` (`TauCeti.HilbertCusp.mem_cuspUnits`). For the cusp of
level `n` given by `b ⊆ b′` one takes `I = n b′ b⁻¹` and `J = b b′⁻¹`. -/
noncomputable def cuspUnits (I J : Ideal (𝓞 K)) : Subgroup ((𝓞 K)ˣ × (𝓞 K)ˣ) :=
  (Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I)).ker.prod totallyPositiveIntegerUnits ⊓
    (Units.map (Ideal.Quotient.mk J : 𝓞 K →* 𝓞 K ⧸ J)).ker.comap mulMonoidHom

variable {I J : Ideal (𝓞 K)}

/-- A pair `(u, ε)` of units is a cusp unit exactly when `ε` is totally positive, `u - 1 ∈ I` and
`u ε - 1 ∈ J`. -/
@[simp]
theorem mem_cuspUnits {g : (𝓞 K)ˣ × (𝓞 K)ˣ} :
    g ∈ cuspUnits I J ↔ g.2 ∈ totallyPositiveIntegerUnits ∧ (g.1 : 𝓞 K) - 1 ∈ I ∧
      (g.1 : 𝓞 K) * g.2 - 1 ∈ J := by
  simp only [cuspUnits, Subgroup.mem_inf, Subgroup.mem_prod, Subgroup.mem_comap,
    MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one,
    Ideal.Quotient.mk_eq_one_iff_sub_mem, mulMonoidHom_apply]
  tauto

/-- Enlarging the congruence ideals enlarges the cusp unit group. -/
theorem cuspUnits_mono {I' J' : Ideal (𝓞 K)} (hI : I ≤ I') (hJ : J ≤ J') :
    cuspUnits I J ≤ cuspUnits I' J' :=
  fun _ hg ↦ by
    rw [mem_cuspUnits] at hg ⊢
    exact ⟨hg.1, hI hg.2.1, hJ hg.2.2⟩

/-! ### The multiplier -/

/-- The *multiplier* `(u, ε) ↦ u² ε` by which a cusp unit acts on the character and cocharacter
lattices of the cusp. -/
noncomputable def unitMultiplier : (𝓞 K)ˣ × (𝓞 K)ˣ →* (𝓞 K)ˣ :=
  (powMonoidHom 2).comp (MonoidHom.fst _ _) * MonoidHom.snd _ _

/-- The multiplier of `(u, ε)` is `u² ε`. -/
@[simp]
theorem unitMultiplier_apply (g : (𝓞 K)ˣ × (𝓞 K)ˣ) : unitMultiplier g = g.1 ^ 2 * g.2 := by
  simp [unitMultiplier]

/-- The multiplier of a pair `(u, ε)` with `ε` totally positive, in particular of a cusp unit, is
totally positive. -/
theorem unitMultiplier_mem_totallyPositiveIntegerUnits {g : (𝓞 K)ˣ × (𝓞 K)ˣ}
    (hg : g.2 ∈ totallyPositiveIntegerUnits) :
    unitMultiplier g ∈ totallyPositiveIntegerUnits := by
  rw [unitMultiplier_apply]
  exact mul_mem (sq_mem_totallyPositiveIntegerUnits g.1) hg

/-! ### The cusp units with trivial second component -/

/-- The units `u` such that `(u, 1)` is a cusp unit: the group `o_{C,1}^×` of a Hilbert cusp,
acting on the character lattice through `u²`. -/
noncomputable def cuspUnitsOne (I J : Ideal (𝓞 K)) : Subgroup (𝓞 K)ˣ :=
  (cuspUnits I J).comap (MonoidHom.inl _ _)

/-- A unit `u` lies in `cuspUnitsOne I J` exactly when `(u, 1)` is a cusp unit. -/
theorem mem_cuspUnitsOne_iff_mem_cuspUnits {u : (𝓞 K)ˣ} :
    u ∈ cuspUnitsOne I J ↔ (u, 1) ∈ cuspUnits I J :=
  Iff.rfl

/-- A unit `u` lies in `cuspUnitsOne I J` exactly when `u - 1 ∈ I ⊓ J`. -/
@[simp]
theorem mem_cuspUnitsOne {u : (𝓞 K)ˣ} : u ∈ cuspUnitsOne I J ↔ (u : 𝓞 K) - 1 ∈ I ⊓ J := by
  simp [mem_cuspUnitsOne_iff_mem_cuspUnits, one_mem]

/-- The multiplier of `(u, 1)` is `u²`. -/
theorem unitMultiplier_mk_one (u : (𝓞 K)ˣ) : unitMultiplier (u, 1) = u ^ 2 := by
  simp

/-- For `I ⊓ J ≠ ⊥`, the units `u` with `(u, 1)` a cusp unit are the units congruent to one modulo
`I ⊓ J`. -/
theorem cuspUnitsOne_eq_unitsCongruenceSubgroup [NumberField K] (h : I ⊓ J ≠ ⊥) :
    cuspUnitsOne I J = unitsCongruenceSubgroup (Modulus.ofIdeal (I ⊓ J) h) := by
  ext u
  rw [mem_cuspUnitsOne, mem_unitsCongruenceSubgroup_ofIdeal_iff]

/-- For nonzero `I` and `J`, the units `u` with `(u, 1)` a cusp unit have finite index in the
units of `𝓞 K`. Its `FiniteIndex.index_ne_zero` is the hypothesis on the unit group in
`TauCeti.HilbertCusp.bounded_cusp_support_is_positive`. -/
theorem finiteIndex_cuspUnitsOne [NumberField K] (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    (cuspUnitsOne I J).FiniteIndex := by
  rw [cuspUnitsOne_eq_unitsCongruenceSubgroup (Ideal.inf_ne_bot_of_ne_bot hI hJ)]
  infer_instance

/-- For nonzero `I` and `J`, the cusp unit group has finite index in `(𝓞 K)ˣ × (𝓞 K)ˣ`: it
contains the pairs `(u, ε)` with `u - 1 ∈ I ⊓ J`, `ε - 1 ∈ J` and `ε` totally positive. -/
theorem finiteIndex_cuspUnits [NumberField K] (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    (cuspUnits I J).FiniteIndex := by
  have := finiteIndex_cuspUnitsOne hI hJ
  have := finiteIndex_cuspUnitsOne (I := ⊤) top_ne_bot hJ
  refine Subgroup.finiteIndex_of_le (H := (cuspUnitsOne I J).prod
    (cuspUnitsOne ⊤ J ⊓ totallyPositiveIntegerUnits)) fun g hg ↦ ?_
  simp only [Subgroup.mem_prod, Subgroup.mem_inf, mem_cuspUnitsOne, top_inf_eq,
    Ideal.mem_inf] at hg
  refine mem_cuspUnits.mpr ⟨hg.2.2, hg.1.1, ?_⟩
  have h : (g.1 : 𝓞 K) * g.2 - 1 = (g.1 : 𝓞 K) * ((g.2 : 𝓞 K) - 1) + ((g.1 : 𝓞 K) - 1) := by
    ring
  exact h ▸ J.add_mem (J.mul_mem_left _ hg.2.1) hg.1.2

/-! ### Example: the rational field -/

/-- Over `ℚ` every cusp unit has trivial multiplier: the units of `𝓞 ℚ` are `±1`, whose squares
are `1`, and the only totally positive one is `1`. So `u = -1` acts trivially on the cusp's
cone. -/
example {I J : Ideal (𝓞 ℚ)} {g : (𝓞 ℚ)ˣ × (𝓞 ℚ)ˣ} (hg : g ∈ cuspUnits I J) :
    unitMultiplier g = 1 := by
  let f := Units.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →* ℤ)
  have hf : Function.Injective f := Units.map_injective Rat.ringOfIntegersEquiv.injective
  have hsq : ∀ u : (𝓞 ℚ)ˣ, u ^ 2 = 1 := fun u ↦ hf (by rw [map_pow, map_one, Int.units_sq])
  have hε : g.2 = 1 := by
    obtain h | h := Int.units_eq_one_or (f g.2)
    · exact hf (h.trans (map_one f).symm)
    · -- `ε = -1` has negative norm, so it is not totally positive.
      have hpos := norm_pos_of_isTotallyPositive (by simp)
        (mem_totallyPositiveIntegerUnits.mp (mem_cuspUnits.mp hg).1)
      have : ((g.2 : 𝓞 ℚ) : ℚ) = -1 := by
        simpa [f] using congr(((↑$h : ℤ) : ℚ))
      norm_num [this] at hpos
  rw [unitMultiplier_apply, hsq, hε, mul_one]

end TauCeti.HilbertCusp
