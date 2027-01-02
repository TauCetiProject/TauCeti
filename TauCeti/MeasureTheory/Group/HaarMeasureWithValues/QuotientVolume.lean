/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.AutModulus
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Nonarchimedean.Lattice
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Index.SetMul
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Volumes in `(H ∩ N) \ N` with values in a ring of coefficients

Let `G` be a group with a topology, `N` a nonarchimedean subgroup of `G`, and `H` a subgroup of `G`
such that `H ∩ N` is closed in `N`, for instance a closed one. For a compact open subgroup
`U` of `N` whose pro-order is invertible in a commutative semiring `A`, the volume of the subset
`(H ∩ N) \ (H ∩ N) U` of `(H ∩ N) \ N` is `μ_N(U) / μ_{H ∩ N}(H ∩ U)`, for `A`-valued Haar
measures `μ_N` on `N` and `μ_{H ∩ N}` on `H ∩ N`. No invariant measure on the quotient is used. If
a subgroup `P` normalizes `N` and `H ∩ N`, for instance `P = H` for `H` normalizing `N`, then
conjugation by `p ∈ P` multiplies all these volumes by the value at `p` of a character of `P`. For
this the multiplication of `G` is assumed to be separately continuous.

## Main definitions

* `TauCeti.HaarMeasureWithValues.quotientVolume hH h₀ hU`: the volume of `(H ∩ N) \ (H ∩ N) U`, for
  `U` of invertible pro-order.
* `TauCeti.HaarMeasureWithValues.quotientConjModulus hPN hPM hH h₀`: the character of `P` by which
  conjugation scales the volumes of `(H ∩ N) \ N`, the quotient of the moduli of conjugation on `N`
  and on `H ∩ N`.

## Main results

* `TauCeti.HaarMeasureWithValues.quotientVolume_eq_mul`: change of the subgroup `U₀` that normalises
  the measures.
* `TauCeti.HaarMeasureWithValues.quotientVolume_def`: the volume as a quotient of two volumes.
* `TauCeti.HaarMeasureWithValues.quotientVolume_mul_relIndex`,
  `TauCeti.HaarMeasureWithValues.quotientVolume_eq_mul_inverse_relIndex`: change of the compact open
  subgroup.
* `TauCeti.HaarMeasureWithValues.quotientVolume_congr`: the volume depends only on the set
  `(H ∩ N) U`, for `U` in a fixed compact open subgroup.
* `TauCeti.HaarMeasureWithValues.quotientVolume_normalizerConj_smul`: conjugation by `p ∈ P` scales
  the volumes by `quotientConjModulus`.
* `TauCeti.HaarMeasureWithValues.quotientConjModulus_apply_of_mem`: the character on `P ∩ H ∩ N`, in
  terms of the characters of right translation of `N` and `H ∩ N`.
* `TauCeti.HaarMeasureWithValues.quotientConjModulus_apply_eq_one_of_mem`,
  `TauCeti.HaarMeasureWithValues.subgroupOf_le_ker_quotientConjModulus`,
  `TauCeti.HaarMeasureWithValues.quotientConjModulus_eq_one`: the character is trivial on the
  elements of `P ∩ N` that lie in a compact open subgroup of `N`, hence on `P ∩ N` if these
  subgroups cover `N`, and it is trivial if `N ≤ H`.
* `TauCeti.HaarMeasureWithValues.isSmoothCharacter_quotientConjModulus`: the character is smooth if
  `G` is a topological group.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §1.7–1.8.
-/

public section

open Set TauCeti
open scoped Pointwise

noncomputable section

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  {N H : Subgroup G}

/-! ### Volumes in `(H ∩ N) \ N` -/

section Volume

variable [NonarchimedeanGroup N] (hH : IsClosed (H.subgroupOf N : Set N))
  {U₀ : CompactOpenSubgroup N} (h₀ : HasUnitProOrder A U₀.toSubgroup)

/-- The trace on `H ∩ N` of a compact open subgroup of invertible pro-order has unit volume. -/
private theorem isUnit_normalized_infTrace {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) :
    IsUnit (normalized A (U₀.infTrace hH).toOpenSubgroup (U₀.infTrace hH).isCompact
      (h₀.infTrace hH)
      ((U.infTrace hH).toOpenSubgroup.toCompactOpens (U.infTrace hH).isCompact)) :=
  (isUnit_normalized_apply_toCompactOpens_iff _ _ _ _).2 (hU.infTrace hH)

/-- **The volume of `(H ∩ N) \ (H ∩ N) U`**, for a compact open subgroup `U` of `N` of invertible
pro-order: the quotient of the volumes of `U` in `N` and of `H ∩ U` in `H ∩ N`, for the Haar
measures normalised by a fixed compact open subgroup `U₀` of `N` and by its trace on `H ∩ N`.

If `N` is exhausted by compact open subgroups, this depends only on the set `(H ∩ N) U`
(`TauCeti.HaarMeasureWithValues.quotientVolume_congr`). In general it depends on `U`: if
`N = G = GL₂(ℚ_p)`, `H` is a Borel subgroup and `A = ℚ`, then `H U = G` for all conjugates `U` of
`GL₂(ℤ_p)`, but the volumes of `H ∩ U` differ by values of the modulus of `H`. -/
def quotientVolume {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup) : A :=
  normalized A U₀.toOpenSubgroup U₀.isCompact h₀ (U.toOpenSubgroup.toCompactOpens U.isCompact) *
    ((isUnit_normalized_infTrace hH h₀ hU).unit⁻¹ : Aˣ)

/-- The volume of `(H ∩ N) \ (H ∩ N) U` is the quotient of the volumes of `U` in `N` and of `H ∩ U`
in `H ∩ N`, for the Haar measures normalised by `U₀` and by its trace on `H ∩ N`. -/
theorem quotientVolume_def {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup) :
    quotientVolume hH h₀ hU =
      normalized A U₀.toOpenSubgroup U₀.isCompact h₀ (U.toOpenSubgroup.toCompactOpens U.isCompact) *
        Ring.inverse (normalized A (U₀.infTrace hH).toOpenSubgroup (U₀.infTrace hH).isCompact
          (h₀.infTrace hH)
          ((U.infTrace hH).toOpenSubgroup.toCompactOpens (U.infTrace hH).isCompact)) := by
  rw [quotientVolume, ← Ring.inverse_unit, IsUnit.unit_spec]

/-- The volume of `(H ∩ N) \ (H ∩ N) U` times the volume of `H ∩ U` is the volume of `U`. -/
theorem quotientVolume_mul_normalized_infTrace {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) :
    quotientVolume hH h₀ hU * normalized A (U₀.infTrace hH).toOpenSubgroup
        (U₀.infTrace hH).isCompact (h₀.infTrace hH)
        ((U.infTrace hH).toOpenSubgroup.toCompactOpens (U.infTrace hH).isCompact) =
      normalized A U₀.toOpenSubgroup U₀.isCompact h₀
        (U.toOpenSubgroup.toCompactOpens U.isCompact) := by
  rw [quotientVolume, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- The volume of `(H ∩ N) \ (H ∩ N) U₀` is `1`, for the subgroup `U₀` that normalises the
measures. -/
@[simp]
theorem quotientVolume_self : quotientVolume hH h₀ h₀ = 1 := by
  have h := quotientVolume_mul_normalized_infTrace hH h₀ h₀
  rwa [normalized_apply_self, normalized_apply_self, mul_one] at h

/-- The volume of `(H ∩ N) \ (H ∩ N) U` is a unit. -/
theorem isUnit_quotientVolume {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup) :
    IsUnit (quotientVolume hH h₀ hU) :=
  ((isUnit_normalized_apply_toCompactOpens_iff _ _ _ _).2 hU).mul (Units.isUnit _)

/-- **Change of the normalisation.** The volume for the measures normalised by `U₀` is the volume of
`(H ∩ N) \ (H ∩ N) U₁` for these measures times the volume for the measures normalised by `U₁`. -/
theorem quotientVolume_eq_mul {U₁ U : CompactOpenSubgroup N} (h₁ : HasUnitProOrder A U₁.toSubgroup)
    (hU : HasUnitProOrder A U.toSubgroup) :
    quotientVolume hH h₀ hU = quotientVolume hH h₀ h₁ * quotientVolume hH h₁ hU := by
  refine (isUnit_normalized_infTrace hH h₀ hU).mul_right_cancel ?_
  rw [quotientVolume_mul_normalized_infTrace,
    apply_eq_normalized_mul U₁.isCompact h₁ (normalized A U₀.toOpenSubgroup U₀.isCompact h₀),
    apply_eq_normalized_mul (U₁.infTrace hH).isCompact (h₁.infTrace hH) (normalized A _ _ _),
    ← quotientVolume_mul_normalized_infTrace hH h₁ hU,
    ← quotientVolume_mul_normalized_infTrace hH h₀ h₁]
  ring

/-- **Change of the compact open subgroup.** For `U ≤ U'`, the volumes of `(H ∩ N) \ (H ∩ N) U'` and
`(H ∩ N) \ (H ∩ N) U` satisfy `vol U' * [H ∩ U' : H ∩ U] = [U' : U] * vol U`. -/
theorem quotientVolume_mul_relIndex {U U' : CompactOpenSubgroup N} (h : U ≤ U')
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup) :
    quotientVolume hH h₀ hU' *
        ((U.infTrace hH).toSubgroup.relIndex (U'.infTrace hH).toSubgroup : A) =
      (U.toSubgroup.relIndex U'.toSubgroup : A) * quotientVolume hH h₀ hU := by
  -- the volumes `ν` on `H ∩ N` and `μ` on `N` at the two levels
  have hν := (normalized A (U₀.infTrace hH).toOpenSubgroup (U₀.infTrace hH).isCompact
    (h₀.infTrace hH)).apply_toCompactOpens_eq_relIndex_smul (U'.infTrace hH).isCompact
      (U.infTrace hH).isCompact (CompactOpenSubgroup.infTrace_mono h hH)
  have hμ := (normalized A U₀.toOpenSubgroup U₀.isCompact h₀).apply_toCompactOpens_eq_relIndex_smul
    U'.isCompact U.isCompact h
  rw [nsmul_eq_mul] at hν hμ
  refine (isUnit_normalized_infTrace hH h₀ hU).mul_right_cancel ?_
  rw [mul_assoc, ← hν, mul_assoc, quotientVolume_mul_normalized_infTrace,
    quotientVolume_mul_normalized_infTrace, hμ]

/-- **Change of the compact open subgroup**, solved for the smaller volume: for `U ≤ U'`, the
volumes of `(H ∩ N) \ (H ∩ N) U` and `(H ∩ N) \ (H ∩ N) U'` satisfy
`vol U = vol U' * ([U' : U]⁻¹ * [H ∩ U' : H ∩ U])`. -/
theorem quotientVolume_eq_mul_inverse_relIndex {U U' : CompactOpenSubgroup N} (h : U ≤ U')
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup) :
    quotientVolume hH h₀ hU = quotientVolume hH h₀ hU' *
      (Ring.inverse (U.toSubgroup.relIndex U'.toSubgroup : A) *
        (U.infTrace hH).toSubgroup.relIndex (U'.infTrace hH).toSubgroup) := by
  rw [mul_left_comm, quotientVolume_mul_relIndex hH h₀ h hU hU', Ring.inverse_mul_cancel_left _ _
    (hU'.isUnit_relIndex_openSubgroup U'.isCompact U.toOpenSubgroup)]

/-- **The volume depends only on the subset of `(H ∩ N) \ N`.** If `(H ∩ N) U = (H ∩ N) U'`, and `U`
and `U'` lie in a common compact open subgroup of `N`, then `(H ∩ N) \ (H ∩ N) U` has the same
volume whether it is computed with `U` or with `U'`. -/
theorem quotientVolume_congr {U U' U₁ : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) (hU' : HasUnitProOrder A U'.toSubgroup)
    (h : U ≤ U₁) (h' : U' ≤ U₁)
    (hUU' : (H.subgroupOf N : Set N) * (U : Set N) = (H.subgroupOf N : Set N) * (U' : Set N)) :
    quotientVolume hH h₀ hU = quotientVolume hH h₀ hU' := by
  let T (V : CompactOpenSubgroup N) := (V.infTrace hH).toSubgroup
  obtain ⟨W, hWU, hWU'⟩ : ∃ W : CompactOpenSubgroup N, W ≤ U ∧ W ≤ U' :=
    ⟨U ⊓ U', inf_le_left, inf_le_right⟩
  have hW : HasUnitProOrder A W.toSubgroup :=
    HasUnitProOrder.mono_openSubgroup (K := U.toOpenSubgroup) hU U.isCompact hWU
  have hu {V : CompactOpenSubgroup N} (hV : HasUnitProOrder A V.toSubgroup) :
      IsUnit ((T W).relIndex (T V) : A) :=
    (hV.infTrace hH).isUnit_relIndex_openSubgroup (V.infTrace hH).isCompact
      (W.infTrace hH).toOpenSubgroup
  have h₁ : U.toSubgroup.relIndex (H.subgroupOf N ⊓ U₁.toSubgroup) ≠ 0 := by
    rw [← CompactOpenSubgroup.relIndex_infTrace U U₁ hH]
    exact Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact (U.infTrace hH).isOpen
      (U₁.infTrace hH).isCompact
  have key := congrArg (Nat.cast (R := A))
    (Subgroup.relIndex_mul_relIndex_inf_of_mul_eq_mul hWU hWU' h h' h₁ hUU')
  rw [← W.relIndex_infTrace U hH, ← W.relIndex_infTrace U' hH] at key
  push_cast at key
  have hq := quotientVolume_mul_relIndex hH h₀ hWU hW hU
  have hq' := quotientVolume_mul_relIndex hH h₀ hWU' hW hU'
  refine ((hu hU).mul (hu hU')).mul_right_cancel ?_
  calc quotientVolume hH h₀ hU * ((T W).relIndex (T U) * (T W).relIndex (T U') : A)
      = (W.toSubgroup.relIndex U.toSubgroup * (T W).relIndex (T U') : A) *
          quotientVolume hH h₀ hW := by rw [← mul_assoc, hq, mul_right_comm]
    _ = (W.toSubgroup.relIndex U'.toSubgroup * (T W).relIndex (T U) : A) *
          quotientVolume hH h₀ hW := by rw [key]
    _ = quotientVolume hH h₀ hU' * ((T W).relIndex (T U) * (T W).relIndex (T U') : A) := by
        rw [mul_right_comm, ← hq', mul_assoc, mul_comm ((T W).relIndex (T U') : A)]

end Volume

/-! ### The modulus of conjugation on `(H ∩ N) \ N` -/

section Conj

variable [SeparatelyContinuousMul G] [NonarchimedeanGroup N] {P : Subgroup G}
  (hPN : P ≤ Subgroup.normalizer (N : Set G))
  (hPM : P ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G))
  (hH : IsClosed (H.subgroupOf N : Set N)) {U₀ : CompactOpenSubgroup N}
  (h₀ : HasUnitProOrder A U₀.toSubgroup)

/-- **The quotient conjugation modulus**, for a subgroup `P` normalizing `N` and `H ∩ N`: the
character of `P` by which conjugation scales the volumes of `(H ∩ N) \ N`. It is the quotient of the
moduli of conjugation on `N` and on `H ∩ N`. The main case is `P = H`, for `H` normalizing `N`.

The relative modulus `δ_H / δ_G` of a closed subgroup
(`TauCeti.HaarMeasureWithValues.relativeModulus`) is a quotient in the other direction, with the
subgroup in the numerator; see
`TauCeti.HaarMeasureWithValues.quotientConjModulus_apply_of_mem`. -/
def quotientConjModulus : P →* Aˣ :=
  conjModulus A hPN U₀.isCompact h₀ *
    (conjModulus A hPM (U₀.infTrace hH).isCompact (h₀.infTrace hH))⁻¹

/-- The value of the quotient conjugation modulus at `p`, for the subgroup `U₀` that normalises the
measures and its trace on `H ∩ N`. -/
theorem quotientConjModulus_apply (p : P) : quotientConjModulus hPN hPM hH h₀ p =
    conjModulus A hPN U₀.isCompact h₀ p *
      (conjModulus A hPM (U₀.infTrace hH).isCompact (h₀.infTrace hH) p)⁻¹ :=
  (rfl)

/-- The quotient conjugation modulus is the quotient of the moduli of conjugation on `N` and on
`H ∩ N`, each computed with any compact open subgroup of invertible pro-order. -/
theorem quotientConjModulus_eq {U₁ : OpenSubgroup N}
    (hU₁ : IsCompact (U₁ : Set N)) (h₁ : HasUnitProOrder A U₁)
    {U₂ : OpenSubgroup (H ⊓ N : Subgroup G)} (hU₂ : IsCompact (U₂ : Set (H ⊓ N : Subgroup G)))
    (h₂ : HasUnitProOrder A U₂) :
    quotientConjModulus hPN hPM hH h₀ =
      conjModulus A hPN hU₁ h₁ * (conjModulus A hPM hU₂ h₂)⁻¹ := by
  rw [quotientConjModulus, conjModulus_eq _ _ _ hU₁ h₁, conjModulus_eq _ _ _ hU₂ h₂]

/-- On the elements of `P ∩ H ∩ N`, the quotient conjugation modulus is the quotient of the
characters of right translation of `H ∩ N` and of `N`. In
`TauCeti.HaarMeasureWithValues.relativeModulus_apply` the character of the ambient group is divided
by that of the subgroup, so that the relative modulus has the inverse convention. -/
theorem quotientConjModulus_apply_of_mem {p : P} (hp : (p : G) ∈ H ⊓ N) :
    quotientConjModulus hPN hPM hH h₀ p =
      rightTranslationCharacter A (U₀.infTrace hH).isCompact (h₀.infTrace hH) ⟨p, hp⟩ *
        (rightTranslationCharacter A U₀.isCompact h₀ ⟨p, hp.2⟩)⁻¹ := by
  rw [quotientConjModulus_apply, conjModulus_apply_of_mem _ _ _ hp.2,
    conjModulus_apply_of_mem _ _ _ hp, inv_inv, mul_comm]

/-- **Conjugation by `p ∈ P` scales the volumes of `(H ∩ N) \ (H ∩ N) U`** by the quotient
conjugation modulus. -/
theorem quotientVolume_normalizerConj_smul (p : P) {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) :
    quotientVolume hH h₀ (hU.smul_compactOpenSubgroup
        (N.normalizerConj (Subgroup.inclusion hPN p))) =
      quotientConjModulus hPN hPM hH h₀ p * quotientVolume hH h₀ hU := by
  set c := N.normalizerConj (Subgroup.inclusion hPN p)
  set d := (H ⊓ N).normalizerConj (Subgroup.inclusion hPM p)
  have hU' : HasUnitProOrder A (c • U).toSubgroup := hU.smul_compactOpenSubgroup c
  let μ := normalized A U₀.toOpenSubgroup U₀.isCompact h₀
  let ν := normalized A (U₀.infTrace hH).toOpenSubgroup (U₀.infTrace hH).isCompact
    (h₀.infTrace hH)
  -- the volumes of the conjugates in `N` and in `H ∩ N`
  have hμ : μ ((c • U).toOpenSubgroup.toCompactOpens (c • U).isCompact) =
      conjModulus A hPN U₀.isCompact h₀ p *
        μ (U.toOpenSubgroup.toCompactOpens U.isCompact) := by
    rw [conjModulus_apply]
    exact apply_smul_toCompactOpens U₀.isCompact h₀ c μ U
  have hν : ν (((c • U).infTrace hH).toOpenSubgroup.toCompactOpens
      ((c • U).infTrace hH).isCompact) =
      conjModulus A hPM (U₀.infTrace hH).isCompact (h₀.infTrace hH) p *
        ν ((U.infTrace hH).toOpenSubgroup.toCompactOpens (U.infTrace hH).isCompact) := by
    have e : (c • U).infTrace hH = d • U.infTrace hH :=
      CompactOpenSubgroup.infTrace_normalizerConj_smul hH
        ((Subgroup.coe_inclusion _ _).trans (Subgroup.coe_inclusion _ _).symm) U
    simp only [e, conjModulus_apply]
    exact apply_smul_toCompactOpens (U₀.infTrace hH).isCompact (h₀.infTrace hH) d ν (U.infTrace hH)
  have hrel : (quotientConjModulus hPN hPM hH h₀ p : A) *
      conjModulus A hPM (U₀.infTrace hH).isCompact (h₀.infTrace hH) p =
        conjModulus A hPN U₀.isCompact h₀ p := by
    rw [← Units.val_mul, quotientConjModulus_apply, inv_mul_cancel_right]
  refine (isUnit_normalized_infTrace hH h₀ hU').mul_right_cancel ?_
  calc quotientVolume hH h₀ hU' * ν _ = _ := quotientVolume_mul_normalized_infTrace hH h₀ hU'
    _ = _ := hμ
    _ = _ := by
      rw [← hrel, ← quotientVolume_mul_normalized_infTrace hH h₀ hU, mul_mul_mul_comm]
      exact congrArg (_ * ·) hν.symm

/-- The quotient conjugation modulus is trivial on the elements of `P ∩ N` that lie in a compact
open subgroup `U` of `N`. The pro-order of `U` need not be invertible. -/
theorem quotientConjModulus_apply_eq_one_of_mem {U : CompactOpenSubgroup N} {p : P}
    (hp : (p : G) ∈ N) (hpU : ⟨p, hp⟩ ∈ U) : quotientConjModulus hPN hPM hH h₀ p = 1 := by
  rw [quotientConjModulus_apply, conjModulus_apply_eq_one_of_mem _ U₀.isCompact h₀ hp hpU, one_mul,
    inv_eq_one]
  -- `p` normalizes `U` and `H ∩ N`, hence the trace of `U`
  have hU : N.normalizerConj (Subgroup.inclusion hPN p) • U = U :=
    (congrArg (· • U) (N.normalizerConj_eq_conj (g := Subgroup.inclusion hPN p) hp)).trans
      (ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_of_mem hpU)
  have hW := CompactOpenSubgroup.infTrace_normalizerConj_smul hH (x := Subgroup.inclusion hPN p)
    (y := Subgroup.inclusion hPM p)
    ((Subgroup.coe_inclusion _ _).trans (Subgroup.coe_inclusion _ _).symm) U
  rw [hU] at hW
  -- so the rational modulus of conjugation on `H ∩ N`, a locally profinite group, is `1`
  have := (U.infTrace hH).isCompact.locallyCompactSpace_of_mem_nhds_of_group
    (U.infTrace hH).mem_nhds_one
  refine conjModulus_apply_eq_one _ _ _ ((Subgroup.conjModulus_apply _ _).trans <|
    ContinuousAut.modulus_apply_eq_one _ (U.infTrace hH).isOpen (U.infTrace hH).isCompact ?_)
  rw [← ContinuousAut.smul_compactOpenSubgroup_toSubgroup, ← hW]

/-- The quotient conjugation modulus is trivial on `P ∩ N` if every element of `N` lies in a compact
open subgroup of `N`. -/
theorem subgroupOf_le_ker_quotientConjModulus (hN : ∀ n : N, ∃ U : CompactOpenSubgroup N, n ∈ U) :
    N.subgroupOf P ≤ (quotientConjModulus hPN hPM hH h₀).ker := fun p hp ↦
  let ⟨_, hU⟩ := hN ⟨p, Subgroup.mem_subgroupOf.1 hp⟩
  quotientConjModulus_apply_eq_one_of_mem hPN hPM hH h₀ _ hU

/-- If `N ≤ H`, the space `(H ∩ N) \ N` is a point and the quotient conjugation modulus is
trivial. -/
theorem quotientConjModulus_eq_one (hNH : N ≤ H) : quotientConjModulus hPN hPM hH h₀ = 1 := by
  -- the two moduli are those of conjugation on equal subgroups
  have key (M : Subgroup G) [IsTopologicalGroup M] (hM : M = N)
      (hM' : P ≤ Subgroup.normalizer (M : Set G))
      {V : OpenSubgroup M} (hV : IsCompact (V : Set M)) (hVA : HasUnitProOrder A V) :
      conjModulus A hPN U₀.isCompact h₀ = conjModulus A hM' hV hVA := by
    subst hM
    exact conjModulus_eq _ _ _ _ _
  rw [quotientConjModulus]
  exact mul_inv_eq_one.2 (key _ (inf_of_le_right hNH) _ _ _)

end Conj

/-- The quotient conjugation modulus is a smooth character. -/
theorem isSmoothCharacter_quotientConjModulus [IsTopologicalGroup G] [NonarchimedeanGroup N]
    {P : Subgroup G} (hPN : P ≤ Subgroup.normalizer (N : Set G))
    (hPM : P ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G))
    (hH : IsClosed (H.subgroupOf N : Set N)) {U₀ : CompactOpenSubgroup N}
    (h₀ : HasUnitProOrder A U₀.toSubgroup) :
    IsSmoothCharacter (quotientConjModulus hPN hPM hH h₀) :=
  (isSmoothCharacter_conjModulus _ _ _).mul (isSmoothCharacter_conjModulus _ _ _).inv

end TauCeti.HaarMeasureWithValues
