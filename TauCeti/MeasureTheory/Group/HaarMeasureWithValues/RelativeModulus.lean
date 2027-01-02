/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Connected
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Module
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension

/-!
# The relative modulus of a closed subgroup

Let `G` be a locally profinite group with a compact open subgroup `U₀` whose pro-order is
invertible in a commutative semiring `A`, and let `H` be a closed subgroup of `G`. The trace
`U₀ ∩ H` is a compact open subgroup of `H` whose pro-order is invertible in `A`, so both groups
have a character of right translation on their `A`-valued Haar measures. Write
`δ_G(g) = μ(g U₀ g⁻¹) / μ(U₀)` for the modular character of `G`, where `μ` is normalised on `U₀`;
it is the inverse of the character of right translation. The **relative modulus** is the character

`δ_H / δ_G : H →* Aˣ`

(`TauCeti.HaarMeasureWithValues.relativeModulus`). It is the character by which the smooth dual of
a compactly induced representation differs from the induction of the smooth dual. When `G` is
unimodular it is the modular character of `H`, and then
`δ_H(h) = [h W h⁻¹ : h W h⁻¹ ∩ W] / [W : h W h⁻¹ ∩ W]` with `W = U₀ ∩ H`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.relativeModulus`: the character `δ_H / δ_G` of `H`.

## Main results

* `TauCeti.HaarMeasureWithValues.isUnit_normalized_apply_subgroupInvTransporter`: the volume of
  `H ∩ g K g⁻¹` is a unit if the pro-order of `K` is invertible, over any semiring `A`.
* `TauCeti.HaarMeasureWithValues.relativeModulus_eq`: it does not depend on `U₀`.
* `TauCeti.HaarMeasureWithValues.relativeModulus_apply_of_mem`: it is trivial on `H ∩ U` for every
  compact open subgroup `U` of `G`.
* `TauCeti.HaarMeasureWithValues.coe_relativeModulus_apply_eq_relIndex`: the index formula when
  `G` is unimodular.
* `TauCeti.HaarMeasureWithValues.isSmoothCharacter_relativeModulus`: it is a smooth character.
* `TauCeti.HaarMeasureWithValues.relativeModulus_apply_of_modulus_conj_eq_zpow`: for unimodular
  `G`, it is `u ^ k` at `x` if conjugation by `x` has modulus `q ^ k` on `H` and `u = q` in `A`.
* `TauCeti.HaarMeasureWithValues.relativeModulus_eq_modulusChar`: for a parabolic subgroup it is the
  modulus character `δ_P`, if `G` and the Levi quotient are unimodular.
* `TauCeti.HaarMeasureWithValues.sq_modulusChar_eq_relativeModulus`: under the same
  assumptions, the character `δ_P^{1/2}` attached to a square root of `q` is a square root of it.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §1.5 and §2.4.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§3.1–3.5.
-/

public section

open Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {A G : Type*} [Group G] [TopologicalSpace G] {U₀ : OpenSubgroup G} {H : Subgroup G}

namespace HaarMeasureWithValues

/-- If the pro-order of the compact open subgroup `K` of `G` is invertible, then so is the volume of
the set of the `h ∈ H` with `h⁻¹ g ∈ g K`, that is of `H ∩ g K g⁻¹`, for the Haar measure of the
closed subgroup `H` normalised on a compact open subgroup `W` of `H` of invertible pro-order. -/
theorem isUnit_normalized_apply_subgroupInvTransporter [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] [Semiring A] {W : OpenSubgroup H} (hW : IsCompact (W : Set H))
    (hWA : HasUnitProOrder A W) (hH : IsClosed (H : Set G)) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K) (g : G) :
    IsUnit (normalized A W hW hWA
      (CompactOpens.subgroupInvTransporter hH (g • K.toCompactOpens hK) g)) := by
  rw [CompactOpens.subgroupInvTransporter_smul_toCompactOpens]
  exact (isUnit_normalized_apply_toCompactOpens_iff _ _ _ _).2 <|
    (HasUnitProOrder.smul_compactOpenSubgroup (U := ⟨K, hK⟩) hKA _).comap_subtype
      (CompactOpenSubgroup.isCompact _) H

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [CommSemiring A]
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) (hH : IsClosed (H : Set G))

variable (A) in
/-- The **relative modulus** `δ_H / δ_G` of a closed subgroup `H` of `G`, a character of `H` with
values in the units of `A`: the character of right translation of `G`, restricted to `H`, divided
by that of `H`. Here `δ_G(g) = μ(g U₀ g⁻¹) / μ(U₀)` for `μ` normalised on `U₀`, the inverse of the
character of right translation. -/
noncomputable def relativeModulus : H →* Aˣ :=
  (rightTranslationCharacter A hU₀ h).comp H.subtype *
    (rightTranslationCharacter A (OpenSubgroup.isCompact_comap_subtype hU₀ hH)
      (h.comap_subtype hU₀ H))⁻¹

/-- The relative modulus is the quotient of the two characters of right translation. This is not a
`simp` lemma: the relative modulus is the simpler side, and `simp` would continue to the volumes
that define the two characters. -/
theorem relativeModulus_apply (x : H) :
    relativeModulus A hU₀ h hH x = rightTranslationCharacter A hU₀ h x *
      (rightTranslationCharacter A (OpenSubgroup.isCompact_comap_subtype hU₀ hH)
        (h.comap_subtype hU₀ H) x)⁻¹ :=
  (rfl)

/-- The relative modulus does not depend on the compact open subgroup used to compute it. -/
theorem relativeModulus_eq {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G))
    (h₁ : HasUnitProOrder A U₁) :
    relativeModulus A hU₀ h hH = relativeModulus A hU₁ h₁ hH := by
  rw [relativeModulus, relativeModulus, rightTranslationCharacter_eq hU₀ h hU₁ h₁,
    rightTranslationCharacter_eq (OpenSubgroup.isCompact_comap_subtype hU₀ hH)
      (h.comap_subtype hU₀ H)
      (OpenSubgroup.isCompact_comap_subtype hU₁ hH) (h₁.comap_subtype hU₁ H)]

/-- The relative modulus is trivial on the elements of `H` that lie in a compact open subgroup of
`G`. -/
theorem relativeModulus_apply_of_mem {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G)) {x : H}
    (hx : (x : G) ∈ U₁) : relativeModulus A hU₀ h hH x = 1 := by
  rw [relativeModulus_apply, rightTranslationCharacter_apply_of_mem hU₀ h hU₁ hx,
    rightTranslationCharacter_apply_of_mem _ _ (OpenSubgroup.isCompact_comap_subtype hU₁ hH)
      (OpenSubgroup.mem_comap.2 hx), inv_one, mul_one]

/-- The relative modulus is a smooth character. -/
theorem isSmoothCharacter_relativeModulus : IsSmoothCharacter (relativeModulus A hU₀ h hH) :=
  ((isSmoothCharacter_rightTranslationCharacter hU₀ h).comp continuous_subtypeVal).mul
    (isSmoothCharacter_rightTranslationCharacter _ _).inv

/-- **Unimodular ambient group.** If right translations of `G` preserve its Haar measures, the
relative modulus of `H` is the modular character `δ_H`, the inverse of the character of right
translation of `H`. -/
theorem relativeModulus_eq_inv (hG : rightTranslationCharacter A hU₀ h = 1) :
    relativeModulus A hU₀ h hH =
      (rightTranslationCharacter A (OpenSubgroup.isCompact_comap_subtype hU₀ hH)
        (h.comap_subtype hU₀ H))⁻¹ :=
  MonoidHom.ext fun x ↦ by rw [relativeModulus_apply, hG, one_apply, one_mul, inv_apply]

/-- **Index formula for the relative modulus.** If `G` is unimodular and `W = U₀ ∩ H`, then
`δ_H(x) = [x W x⁻¹ : x W x⁻¹ ∩ W] * [W : x W x⁻¹ ∩ W]⁻¹`. -/
theorem coe_relativeModulus_apply_eq_relIndex (hG : rightTranslationCharacter A hU₀ h = 1)
    (x : H) :
    (relativeModulus A hU₀ h hH x : A) =
      (((U₀ : Subgroup G).subgroupOf H).relIndex
        (ConjAct.toConjAct x • (U₀ : Subgroup G).subgroupOf H) : A) *
        Ring.inverse ((ConjAct.toConjAct x • (U₀ : Subgroup G).subgroupOf H).relIndex
          ((U₀ : Subgroup G).subgroupOf H) : A) := by
  have key := coe_rightTranslationCharacter_apply_eq_relIndex (A := A)
    (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (h.comap_subtype hU₀ H) x⁻¹
  have hW : ((U₀.comap H.subtype continuous_subtypeVal : OpenSubgroup H) : Subgroup H) =
      (U₀ : Subgroup G).subgroupOf H :=
    (OpenSubgroup.toSubgroup_comap _ _ _).trans (Subgroup.comap_subtype _ _)
  rw [inv_inv, hW] at key
  rw [relativeModulus_eq_inv hU₀ h hH hG, inv_apply, ← map_inv, key]

/-- **The relative modulus in a unimodular group is the modulus of conjugation.** If the character
of right translation of `G` is trivial at the element `x` of the closed subgroup `H`, for instance
if `G` is unimodular, the inner automorphism `y ↦ x y x⁻¹` of `H` has modulus `q ^ k`, and the unit
`u` of `A` is the image of `q`, then the relative modulus of `H` is `u ^ k` at `x`. -/
theorem relativeModulus_apply_of_modulus_conj_eq_zpow [NonarchimedeanGroup H]
    [WeaklyLocallyCompactSpace H] {x : H} (hG : rightTranslationCharacter A hU₀ h x = 1) {q : ℕ}
    {u : Aˣ} (hu : (u : A) = q) {k : ℤ}
    (hk : ContinuousAut.modulus H (ContinuousAut.conj x) = (q : ℚ≥0) ^ k) :
    relativeModulus A hU₀ h hH x = u ^ k := by
  rw [relativeModulus_apply, hG, one_mul, rightTranslationCharacter_apply_eq_zpow _ _ hu hk,
    zpow_neg, inv_inv]

/-- **The relative modulus of a parabolic subgroup** is its modulus character `δ_P`. Let `P` be a
closed subgroup of `G`, and let `φ : P → M` be a continuous open homomorphism with kernel `N`, such
as the projection of a parabolic subgroup onto its Levi quotient. Suppose that the character of
right translation of `G` is trivial on `P`, and that conjugation by `φ p` has modulus `1` on `M` for
all `p ∈ P`; both hold if `G` and `M` are unimodular. Then the relative modulus of `P` sends `p` to
`q ^ k` when conjugation by `p` has modulus `q ^ k` on `N`. The unit `u` is `q`, as an element of
`Aˣ`. -/
theorem relativeModulus_eq_modulusChar {P N : Subgroup G} [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N] {M : Type*} [Group M] [TopologicalSpace M]
    [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M] (hP : IsClosed (P : Set G))
    (hG : ∀ p : P, rightTranslationCharacter A hU₀ h p = 1) (hNP : N ≤ P) {φ : P →* M}
    (hM : ∀ p : P, ContinuousAut.modulus M (ContinuousAut.conj (φ p)) = 1)
    (hφ : Continuous φ) (hφo : IsOpenMap φ) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1)
    (hPN : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hPN p) = (q : ℚ≥0) ^ k)
    {u : Aˣ} (hu : (u : A) = q) :
    relativeModulus A hU₀ h hP = N.modulusChar hPN hq hmod u := by
  have : LocallyCompactSpace G :=
    hU₀.locallyCompactSpace_of_mem_nhds_of_group (U₀.isOpen.mem_nhds (one_mem U₀))
  have : LocallyCompactSpace P := hP.locallyCompactSpace
  refine MonoidHom.ext fun p ↦ ?_
  obtain ⟨k, hk⟩ := hmod p
  -- The modulus of `P` is the product of those of `N` and of `M`, and the latter is `1`.
  have hp : ContinuousAut.modulus P (ContinuousAut.conj p) = (q : ℚ≥0) ^ k := by
    rw [← hk, Subgroup.conjModulus_apply,
      ContinuousAut.modulus_eq_mul (i := Subgroup.inclusion hNP) (f := φ)
        (IsEmbedding.inclusion hNP).isInducing hφ hφo ?_ (ContinuousAut.conj p)
        (Subgroup.normalizerConj N (Subgroup.inclusion hPN p)) (ContinuousAut.conj (φ p))
        (fun n ↦ Subtype.ext (by simp)) (by simp), hM, one_mul]
    ext n
    rw [Subgroup.inclusion_range, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact hN n
  rw [relativeModulus_apply_of_modulus_conj_eq_zpow hU₀ h hP (hG p) hu hp,
    Subgroup.modulusChar_apply_of_conjModulus_eq hPN hq hmod u hk]

/-- **The square of `δ_P^{1/2}` is the relative modulus** `δ_P / δ_G`, for a unit `r` with `r² = q`.
As in `relativeModulus_eq_modulusChar`, the unimodularity of `G` and `M` is only needed for elements
of `P` and for their images in `M`. -/
theorem sq_modulusChar_eq_relativeModulus {P N : Subgroup G} [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N] {M : Type*} [Group M] [TopologicalSpace M]
    [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M] (hP : IsClosed (P : Set G))
    (hG : ∀ p : P, rightTranslationCharacter A hU₀ h p = 1) (hNP : N ≤ P) {φ : P →* M}
    (hM : ∀ p : P, ContinuousAut.modulus M (ContinuousAut.conj (φ p)) = 1)
    (hφ : Continuous φ) (hφo : IsOpenMap φ) (hN : ∀ p : P, (p : G) ∈ N ↔ φ p = 1)
    (hPN : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hPN p) = (q : ℚ≥0) ^ k)
    {r : Aˣ} (hr : (r : A) ^ 2 = q) :
    N.modulusChar hPN hq hmod r ^ 2 = relativeModulus A hU₀ h hP :=
  (Subgroup.sq_modulusChar_of_sq_eq hPN hq hmod rfl).trans <| Eq.symm <|
    relativeModulus_eq_modulusChar hU₀ h hP hG hNP hM hφ hφo hN hPN hq hmod <| by
      rw [Units.val_pow_eq_pow_val, hr]

end HaarMeasureWithValues

end TauCeti
