/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.NumberTheory.Padics.Complex

/-!
# Weights with values in a normed field over `ℚ_p`

Put `q = p` for odd `p` and `q = 4` for `p = 2`, and `Δ = (ℤ/qℤ)ˣ`. For a complete ultrametric
normed commutative `ℤ_p`-algebra `R`, `TauCeti.weightSpaceEquiv p R` parametrises the weights
`κ : ℤ_pˣ → Rˣ` by their finite part `η : Δ →* Rˣ` and their coordinate `T_κ`, which ranges over
the topologically nilpotent elements of `R`. This file reads that parametrisation over a complete
normed field `K` over `ℚ_p`, such as `ℂ_p` or a finite extension of `ℚ_p`.

Over such a field the norm is multiplicative, so the topologically nilpotent elements are exactly
the elements of the open unit disc `‖t‖ < 1`. The weights with values in `K` are therefore the
pairs of a character of `Δ` and a point of the open unit disc
(`TauCeti.weightSpaceEquivBall p K`). The field `K` need not carry a `ℤ_p`-algebra instance: the
one used to build the equivalence is the restriction of scalars of its `ℚ_p`-algebra structure,
and the equivalence is characterised by the finite part and the coordinate alone
(`TauCeti.weightSpaceEquivBall_apply`, `TauCeti.WeightSpace.finiteChar_weightSpaceEquivBall_symm`,
`TauCeti.WeightSpace.coord_weightSpaceEquivBall_symm`).

The group `Δ` is finite abelian, and its section `ω : Δ → ℤ_pˣ` embeds it into the roots of unity
of `ℚ_p`, hence of `K`. So `K` has enough roots of unity for `Δ`
(`TauCeti.hasEnoughRootsOfUnity_exponent_zmodUnits`), and the characters of `Δ` with values in `Kˣ`
form a group isomorphic to `Δ` (Mathlib's `CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity`).
The weights with values in `K`, in particular in `ℂ_p`, are thus `|Δ|` copies of the open unit disc,
`|Δ| = φ(q)` being `p - 1` for odd `p` and `2` for `p = 2`
(`TauCeti.nonempty_weightSpace_equiv_prod_ball`). This identification of sets is not canonical,
because the isomorphism between `Δ` and its character group is not; the analytic structure on the
space of weights is not constructed here.

Over a field the values of a weight have norm one
(`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace`). In an arbitrary seminormed ring they
still form a bounded set, as the image of the compact group `ℤ_pˣ`
(`TauCeti.WeightSpace.isBounded_range`), but the bound need not be one: the trivial weight takes
the value `1`, whose norm can exceed one.

## Main definitions

* `TauCeti.weightSpaceEquivBall p K`: for a complete normed field `K` over `ℚ_p`, the
  parametrisation `κ ↦ (η, T_κ)` of the weights with values in `K` by the characters of `Δ` and
  the open unit disc of `K`.

## Main results

* `TauCeti.WeightSpace.isBounded_range`: the values of a weight in a seminormed ring form a bounded
  set.
* `TauCeti.hasEnoughRootsOfUnity_exponent_zmodUnits`: a normed field over `ℚ_p` has enough roots
  of unity for the characters of `Δ`.
* `TauCeti.nonempty_weightSpace_equiv_prod_ball`: over a complete normed field over `ℚ_p`, such as
  `ℂ_p`, the weights are in bijection with `Δ` times the open unit disc.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Remark 3.47.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace WeightSpace

/-- The values of a weight with values in a seminormed ring form a bounded set, as the image of
the compact group `ℤ_pˣ`. Over a field they have norm one
(`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace`); in general the bound need not be one. -/
theorem isBounded_range {R : Type*} [SeminormedRing R] (κ : WeightSpace p R) :
    Bornology.IsBounded (Set.range fun x ↦ (κ x : R)) :=
  (isCompact_range (Units.continuous_val.comp (map_continuous κ))).isBounded

end WeightSpace

variable (p) in
/-- A normed field over `ℚ_p` has enough roots of unity for the characters of `(ℤ/qℤ)ˣ`: the
section `ω` and the inclusion `ℤ_p → K` embed `(ℤ/qℤ)ˣ` into the roots of unity of `K` of order the
exponent of `(ℤ/qℤ)ˣ`, which is at most its cardinality. No separable closedness is needed: the
`φ(q)`-th roots of unity already lie in `ℚ_p`. -/
theorem hasEnoughRootsOfUnity_exponent_zmodUnits (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] :
    HasEnoughRootsOfUnity K (Monoid.exponent (ZMod (p ^ padicUnitsDepth p))ˣ) := by
  have : NeZero (Monoid.exponent (ZMod (p ^ padicUnitsDepth p))ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  let ι : (ZMod (p ^ padicUnitsDepth p))ˣ →*
      rootsOfUnity (Monoid.exponent (ZMod (p ^ padicUnitsDepth p))ˣ) K :=
    ((WeightSpace.inclusion (p := p) K).toMonoidHom.comp (padicUnitsSection p)).codRestrict
      _ fun δ ↦ by rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have hι : Function.Injective ι := fun δ δ' h ↦ by
    have h' := congrArg (fun u ↦ PadicInt.unitsToZModPow (padicUnitsDepth p) u)
      (WeightSpace.inclusion_injective (p := p) (K := K) (congrArg Subtype.val h))
    simpa [ι] using h'
  refine .of_card_le ((Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card).trans ?_)
  exact Nat.card_le_card_of_injective ι hι

section Field

variable (p) (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **The weights with values in a normed field over `ℚ_p`.** For a complete normed field `K` over
`ℚ_p`, such as `ℂ_p`, a weight `κ` is determined by its finite part `η = κ ∘ ω : (ℤ/qℤ)ˣ →* Kˣ` and
its coordinate `T_κ = κ(γ) - 1`, which lies in the open unit disc of `K`, and every such pair
arises. -/
noncomputable def weightSpaceEquivBall :
    WeightSpace p K ≃ ((ZMod (p ^ padicUnitsDepth p))ˣ →* Kˣ) × Metric.ball (0 : K) 1 :=
  letI : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  haveI : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x ↦ norm_smul_le (r : ℚ_[p]) x
  haveI := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  (weightSpaceEquiv p K).trans <| .prodCongr (.refl _) <| .subtypeEquivRight fun _ ↦ by
    rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, mem_ball_zero_iff]

variable {p K}

@[simp]
theorem weightSpaceEquivBall_apply (κ : WeightSpace p K) :
    weightSpaceEquivBall p K κ = (κ.finiteChar, ⟨κ.coord,
      mem_ball_zero_iff.2 κ.norm_coord_lt_one_of_normedAlgebra⟩) := by
  simp [weightSpaceEquivBall, Subtype.ext_iff]

@[simp]
theorem WeightSpace.finiteChar_weightSpaceEquivBall_symm
    (ηt : ((ZMod (p ^ padicUnitsDepth p))ˣ →* Kˣ) × Metric.ball (0 : K) 1) :
    ((weightSpaceEquivBall p K).symm ηt).finiteChar = ηt.1 := by
  have h := congrArg Prod.fst ((weightSpaceEquivBall p K).apply_symm_apply ηt)
  rwa [weightSpaceEquivBall_apply] at h

@[simp]
theorem WeightSpace.coord_weightSpaceEquivBall_symm
    (ηt : ((ZMod (p ^ padicUnitsDepth p))ˣ →* Kˣ) × Metric.ball (0 : K) 1) :
    ((weightSpaceEquivBall p K).symm ηt).coord = ηt.2 := by
  have h := congrArg (fun ηt ↦ (ηt.2 : K)) ((weightSpaceEquivBall p K).apply_symm_apply ηt)
  rwa [weightSpaceEquivBall_apply] at h

variable (p K) in
/-- **The weights with values in `ℂ_p` are `|Δ|` copies of the open unit disc.** For a complete
normed field `K` over `ℚ_p`, such as `ℂ_p`, the weights with values in `K` are in bijection with
`(ℤ/qℤ)ˣ × {t : K // ‖t‖ < 1}`. The bijection is not canonical: it composes
`TauCeti.weightSpaceEquivBall p K` with a choice of isomorphism between `(ℤ/qℤ)ˣ` and its group of
`Kˣ`-valued characters. -/
theorem nonempty_weightSpace_equiv_prod_ball :
    Nonempty (WeightSpace p K ≃ (ZMod (p ^ padicUnitsDepth p))ˣ × Metric.ball (0 : K) 1) := by
  have := hasEnoughRootsOfUnity_exponent_zmodUnits p K
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (ZMod (p ^ padicUnitsDepth p))ˣ K
  exact ⟨(weightSpaceEquivBall p K).trans (.prodCongr e.toEquiv (.refl _))⟩

/-- The weights with values in `ℂ_p` are `|Δ|` copies of the open unit disc of `ℂ_p`. -/
example : Nonempty (WeightSpace p ℂ_[p] ≃
    (ZMod (p ^ padicUnitsDepth p))ˣ × Metric.ball (0 : ℂ_[p]) 1) :=
  nonempty_weightSpace_equiv_prod_ball p ℂ_[p]

end Field

end TauCeti
