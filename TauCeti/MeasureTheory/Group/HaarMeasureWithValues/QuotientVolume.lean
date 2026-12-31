/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.AutModulus
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Connected
import TauCeti.GroupTheory.Coset.Card

/-!
# Volumes in `(H ∩ N) \ N` with values in a ring of coefficients

Let `H` be a closed subgroup of a topological group `G`, and let `N` be a totally disconnected
subgroup of `G`. For a compact open subgroup `U` of `N` whose pro-order is invertible in a
commutative semiring `A`, the volume of the subset `(H ∩ N) \ (H ∩ N) U` of `(H ∩ N) \ N` is
`μ_N(U) / μ_{H ∩ N}(H ∩ U)`, for `A`-valued Haar measures `μ_N` on `N` and `μ_{H ∩ N}` on `H ∩ N`.
No invariant measure on the quotient is used. If `H` normalizes `N`, conjugation by `h ∈ H`
multiplies all these volumes by the value at `h` of a character of `H`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.quotientVolume hH h₀ hU`: the volume of `(H ∩ N) \ (H ∩ N) U`, for
  `U` of invertible pro-order.
* `TauCeti.HaarMeasureWithValues.relConjModulus hHN hH h₀`: the character of `H` by which
  conjugation scales the volumes of `(H ∩ N) \ N`, the quotient of the moduli of conjugation on `N`
  and on `H ∩ N`.

## Main results

* `TauCeti.HaarMeasureWithValues.quotientVolume_eq_mul`: change of the subgroup `U₀` that normalises
  the measures.
* `TauCeti.HaarMeasureWithValues.quotientVolume_mul_relIndex`: change of the compact open subgroup.
* `TauCeti.HaarMeasureWithValues.quotientVolume_congr`: the volume depends only on the set
  `(H ∩ N) U`, for `U` in a fixed compact open subgroup.
* `TauCeti.HaarMeasureWithValues.quotientVolume_normalizerConj_smul`: conjugation by `h ∈ H` scales
  the volumes by `relConjModulus`.
* `TauCeti.HaarMeasureWithValues.relConjModulus_apply_eq_one`,
  `TauCeti.HaarMeasureWithValues.subgroupOf_le_ker_relConjModulus`,
  `TauCeti.HaarMeasureWithValues.relConjModulus_eq_one`: the character is trivial on the elements of
  `H ∩ N` that lie in a compact open subgroup of `N`, hence on `H ∩ N` if these subgroups cover `N`,
  and it is trivial if `N ≤ H`.
* `TauCeti.HaarMeasureWithValues.isSmoothCharacter_relConjModulus`: the character is smooth.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §1.7–1.8.
-/

public section

open Set TauCeti Topology
open scoped Pointwise

noncomputable section

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N H : Subgroup G}

/-! ### Volumes in `(H ∩ N) \ N` -/

section Volume

variable [TotallyDisconnectedSpace N] (hH : IsClosed (H : Set G)) {U₀ : CompactOpenSubgroup N}
  (h₀ : HasUnitProOrder A U₀.toSubgroup)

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

omit [TotallyDisconnectedSpace N] in
/-- Let `W ≤ U, U'` be compact open subgroups of `N` in a common compact open subgroup, with
`(H ∩ N) U = (H ∩ N) U'`. Then `[U : W] [H ∩ U' : H ∩ W] = [U' : W] [H ∩ U : H ∩ W]`. -/
private theorem relIndex_mul_relIndex_infTrace {W U U' U₁ : CompactOpenSubgroup N} (hWU : W ≤ U)
    (hWU' : W ≤ U') (h : U ≤ U₁) (h' : U' ≤ U₁)
    (hUU' : (H.subgroupOf N : Set N) * (U : Set N) = (H.subgroupOf N : Set N) * (U' : Set N)) :
    W.toSubgroup.relIndex U.toSubgroup *
        (W.infTrace hH).toSubgroup.relIndex (U'.infTrace hH).toSubgroup =
      W.toSubgroup.relIndex U'.toSubgroup *
        (W.infTrace hH).toSubgroup.relIndex (U.infTrace hH).toSubgroup := by
  let T (V : CompactOpenSubgroup N) := (V.infTrace hH).toSubgroup
  -- the number of cosets of `W` in `U₁ ∩ (H ∩ N) V` is `[H ∩ U₁ : H ∩ V] [V : W]`
  have hn {V : CompactOpenSubgroup N} (hWV : W ≤ V) (hV : V ≤ U₁) :
      (T V).relIndex (T U₁) * W.toSubgroup.relIndex V.toSubgroup =
        (((↑) : N → N ⧸ W.toSubgroup) ''
          (U₁ ∩ ((H.subgroupOf N : Set N) * (V : Set N)))).ncard := by
    have e : (U₁ : Set N) ∩ ((H.subgroupOf N : Set N) * (V : Set N)) =
        ((↑) : N → N ⧸ V.toSubgroup) ⁻¹' ((↑) '' ((U₁.toSubgroup ⊓ H.subgroupOf N : Subgroup N) :
          Set N)) := by
      rw [QuotientGroup.preimage_image_mk_eq_mul]
      exact (Subgroup.inf_mul_assoc _ _ _ hV).symm
    rw [V.relIndex_infTrace, inf_comm (H.subgroupOf N), e, Subgroup.ncard_image_mk_of_le ?_ hWV,
      Set.image_preimage_eq _ QuotientGroup.mk_surjective, Subgroup.ncard_image_mk_eq_relIndex]
    intro k hk w hw
    rwa [Set.mem_preimage, QuotientGroup.mk_mul_of_mem k hw]
  have ht {V : CompactOpenSubgroup N} (hWV : W ≤ V) (hV : V ≤ U₁) :
      (T W).relIndex (T V) * (T V).relIndex (T U₁) = (T W).relIndex (T U₁) :=
    Subgroup.relIndex_mul_relIndex _ _ _ (CompactOpenSubgroup.infTrace_mono hWV hH)
      (CompactOpenSubgroup.infTrace_mono hV hH)
  have h0 (V : CompactOpenSubgroup N) : (T V).relIndex (T U₁) ≠ 0 :=
    Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact (V.infTrace hH).isOpen
      (U₁.infTrace hH).isCompact
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero (h0 U) (h0 U'))) ?_
  calc _ = ((T U).relIndex (T U₁) * W.toSubgroup.relIndex U.toSubgroup) *
        ((T W).relIndex (T U') * (T U').relIndex (T U₁)) := by ring
    _ = ((T U').relIndex (T U₁) * W.toSubgroup.relIndex U'.toSubgroup) *
        ((T W).relIndex (T U) * (T U).relIndex (T U₁)) := by
      rw [hn hWU h, hUU', ← hn hWU' h', ht hWU' h', ht hWU h]
    _ = _ := by ring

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
  have key := congrArg (Nat.cast (R := A))
    (relIndex_mul_relIndex_infTrace hH hWU hWU' h h' hUU')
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

variable [TotallyDisconnectedSpace N] (hHN : H ≤ Subgroup.normalizer (N : Set G))
  (hH : IsClosed (H : Set G)) {U₀ : CompactOpenSubgroup N} (h₀ : HasUnitProOrder A U₀.toSubgroup)

/-- **The relative conjugation modulus**, for `H` normalizing `N`: the character of `H` by which
conjugation scales the volumes of `(H ∩ N) \ N`. It is the quotient of the moduli of conjugation on
`N` and on `H ∩ N`. -/
def relConjModulus : H →* Aˣ :=
  conjModulus A hHN U₀.isCompact h₀ *
    (conjModulus A ((le_inf Subgroup.le_normalizer hHN).trans
      Subgroup.inf_normalizer_le_normalizer_inf) (U₀.infTrace hH).isCompact (h₀.infTrace hH))⁻¹

/-- The relative conjugation modulus is the quotient of the moduli of conjugation on `N` and on
`H ∩ N`. -/
theorem relConjModulus_eq
    (hM : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) {U₁ : OpenSubgroup N}
    (hU₁ : IsCompact (U₁ : Set N)) (h₁ : HasUnitProOrder A U₁)
    {U₂ : OpenSubgroup (H ⊓ N : Subgroup G)} (hU₂ : IsCompact (U₂ : Set (H ⊓ N : Subgroup G)))
    (h₂ : HasUnitProOrder A U₂) :
    relConjModulus hHN hH h₀ = conjModulus A hHN hU₁ h₁ * (conjModulus A hM hU₂ h₂)⁻¹ := by
  rw [relConjModulus, conjModulus_eq _ _ _ hU₁ h₁, conjModulus_eq _ _ _ hU₂ h₂]

/-- **Conjugation by `h ∈ H` scales the volumes of `(H ∩ N) \ (H ∩ N) U`** by the relative
conjugation modulus. -/
theorem quotientVolume_normalizerConj_smul (h : H) {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup) :
    quotientVolume hH h₀ (hU.smul_compactOpenSubgroup
        (N.normalizerConj (Subgroup.inclusion hHN h))) =
      relConjModulus hHN hH h₀ h * quotientVolume hH h₀ hU := by
  have hM : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) :=
    (le_inf Subgroup.le_normalizer hHN).trans Subgroup.inf_normalizer_le_normalizer_inf
  set c := N.normalizerConj (Subgroup.inclusion hHN h)
  set d := (H ⊓ N).normalizerConj (Subgroup.inclusion hM h)
  have hU' : HasUnitProOrder A (c • U).toSubgroup := hU.smul_compactOpenSubgroup c
  let μ := normalized A U₀.toOpenSubgroup U₀.isCompact h₀
  let ν := normalized A (U₀.infTrace hH).toOpenSubgroup (U₀.infTrace hH).isCompact
    (h₀.infTrace hH)
  -- the volumes of the conjugates in `N` and in `H ∩ N`
  have hμ : μ ((c • U).toOpenSubgroup.toCompactOpens (c • U).isCompact) =
      conjModulus A hHN U₀.isCompact h₀ h *
        μ (U.toOpenSubgroup.toCompactOpens U.isCompact) := by
    rw [conjModulus_apply]
    exact apply_smul_toCompactOpens U₀.isCompact h₀ c μ U
  have hν : ν (((c • U).infTrace hH).toOpenSubgroup.toCompactOpens
      ((c • U).infTrace hH).isCompact) =
      conjModulus A hM (U₀.infTrace hH).isCompact (h₀.infTrace hH) h *
        ν ((U.infTrace hH).toOpenSubgroup.toCompactOpens (U.infTrace hH).isCompact) := by
    have e : (c • U).infTrace hH = d • U.infTrace hH :=
      CompactOpenSubgroup.infTrace_normalizerConj_smul hH
        ((Subgroup.coe_inclusion _ _).trans (Subgroup.coe_inclusion _ _).symm) U
    simp only [e, conjModulus_apply]
    exact apply_smul_toCompactOpens (U₀.infTrace hH).isCompact (h₀.infTrace hH) d ν (U.infTrace hH)
  have hrel : (relConjModulus hHN hH h₀ h : A) *
      conjModulus A hM (U₀.infTrace hH).isCompact (h₀.infTrace hH) h =
        conjModulus A hHN U₀.isCompact h₀ h := by
    rw [← Units.val_mul, relConjModulus, _root_.mul_apply, _root_.inv_apply,
      inv_mul_cancel_right]
  refine (isUnit_normalized_infTrace hH h₀ hU').mul_right_cancel ?_
  calc quotientVolume hH h₀ hU' * ν _ = _ := quotientVolume_mul_normalized_infTrace hH h₀ hU'
    _ = _ := hμ
    _ = _ := by
      rw [← hrel, ← quotientVolume_mul_normalized_infTrace hH h₀ hU, mul_mul_mul_comm]
      exact congrArg (_ * ·) hν.symm

/-- The relative conjugation modulus is trivial on the elements of `H ∩ N` that lie in a compact
open subgroup of `N`. The pro-order of that subgroup need not be invertible. -/
theorem relConjModulus_apply_eq_one {U : CompactOpenSubgroup N} {h : H} (hh : (h : G) ∈ N)
    (hhU : ⟨h, hh⟩ ∈ U) : relConjModulus hHN hH h₀ h = 1 := by
  rw [relConjModulus, _root_.mul_apply, _root_.inv_apply,
    conjModulus_apply_eq_one_of_mem _ U₀.isCompact h₀ hh hhU,
    conjModulus_apply_eq_one_of_mem _ (U₀.infTrace hH).isCompact (h₀.infTrace hH)
      (U := U.infTrace hH) ⟨h.property, hh⟩ (CompactOpenSubgroup.mem_infTrace.2 hhU),
    inv_one, mul_one]

/-- The relative conjugation modulus is trivial on `H ∩ N` if every element of `N` lies in a compact
open subgroup of `N`. -/
theorem subgroupOf_le_ker_relConjModulus (hN : ∀ n : N, ∃ U : CompactOpenSubgroup N, n ∈ U) :
    N.subgroupOf H ≤ (relConjModulus hHN hH h₀).ker := fun h hh ↦
  let ⟨_, hU⟩ := hN ⟨h, Subgroup.mem_subgroupOf.1 hh⟩
  relConjModulus_apply_eq_one hHN hH h₀ _ hU

/-- If `N ≤ H`, the space `(H ∩ N) \ N` is a point and the relative conjugation modulus is
trivial. -/
theorem relConjModulus_eq_one (hNH : N ≤ H) : relConjModulus hHN hH h₀ = 1 := by
  -- the two moduli are those of conjugation on equal subgroups
  have key (M : Subgroup G) (hM : M = N) (hHM : H ≤ Subgroup.normalizer (M : Set G))
      {V : OpenSubgroup M} (hV : IsCompact (V : Set M)) (hVA : HasUnitProOrder A V) :
      conjModulus A hHN U₀.isCompact h₀ =
        conjModulus A hHM hV hVA := by
    subst hM
    exact conjModulus_eq _ _ _ _ _
  rw [relConjModulus]
  exact mul_inv_eq_one.2 (key _ (inf_of_le_right hNH) _ _ _)

/-- The relative conjugation modulus is a smooth character. -/
theorem isSmoothCharacter_relConjModulus : IsSmoothCharacter (relConjModulus hHN hH h₀) := by
  have := U₀.nonarchimedeanGroup
  have := (IsEmbedding.inclusion (inf_le_right : H ⊓ N ≤ N)).isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have := (U₀.infTrace hH).nonarchimedeanGroup
  exact (isSmoothCharacter_conjModulus _ _ _).mul (isSmoothCharacter_conjModulus _ _ _).inv

end Conj

end TauCeti.HaarMeasureWithValues
