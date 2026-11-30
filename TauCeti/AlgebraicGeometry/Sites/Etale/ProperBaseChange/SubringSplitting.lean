/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import TauCeti.Algebra.Group.Submonoid.Defs
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Field.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.ProperBaseChange.LineCharts
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Localization.Away.AdjoinInv
import TauCeti.RingTheory.Subring.Basic
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Splitting absolutely integrally closed subrings of an algebraically closed field

For a ring homomorphism `γ : D →+* K` into an algebraically closed field `K` and an ideal `J` of
`D`, this file develops the algebraic and spectral splitting machinery on the poset
`TauCeti.absolutelyIntegrallyClosedSubrings γ` of absolutely integrally closed subrings of `K`
containing the image of `γ`.

Given a subring `B ∈ absolutelyIntegrallyClosedSubrings γ` that is not a valuation ring of `K`,
replacing `B` by the integral closures `B₁ = integralClosure (Algebra.adjoin B.val {t}) K` and
`B₂ = integralClosure (Algebra.adjoin B.val {t⁻¹}) K` for a suitable `t ∈ K` with `t, t⁻¹ ∉ B`
produces a splitting (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting`): `B < B₁`,
`B < B₂`, `B₃ = B₁ ⊔ B₂`, and every valuation subring of `K` containing `B` contains `B₁` or `B₂`.
Consequently:

* `B₁ ⊓ B₂ = B` (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.inf_eq`);
* the overlap `B₃ = integralClosure (Algebra.adjoin B.val {t, t⁻¹}) K = B₁ ⊔ B₂` is a localization
  of either chart away from `t` or `t⁻¹`
  (`Units.isLocalization_away_integralClosure_adjoin_insert_inv`,
  `Units.isLocalization_away_inv_integralClosure_adjoin_insert_inv`), and absolutely integrally
  closed (`TauCeti.IsAbsolutelyIntegrallyClosed.integralClosure`);
* the spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`
  (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`);
* any locally constant function on `Spec (B / J B)` pulling back to `0` on both charts is `0`
  (`TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.eq_zero_of_comap_eq_zero`);
* when `D` is a pre-valuation ring and `ℓ` is a prime invertible in `D`, line-chart clopen descent
  and Kummer surjectivity give the joint existence of a splitting `B₁, B₂, B₃` and a
  Mayer–Vietoris exact sequence for
  `TauCeti.absolutelyIntegrallyClosedSubrings.locallyConstantFunctor J γ (ZMod ℓ)` across all
  branches of the splitting dichotomy
  (`TauCeti.absolutelyIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`).

## Main definitions

* `TauCeti.IsMayerVietorisExact`: exactness of `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
  `F : P ⥤ AddCommGrpCat` from a preorder.
* `TauCeti.absolutelyIntegrallyClosedSubrings`: the set of absolutely integrally closed subrings
  of `K` containing `γ.range`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.quotientFunctor`: the functor `B ↦ B / J B` on
  `absolutelyIntegrallyClosedSubrings γ`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.locallyConstantFunctor`: the functor
  `B ↦ LocallyConstant (Spec (B / J B)) Λ` on `absolutelyIntegrallyClosedSubrings γ`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting`: a splitting of `B` into strictly
  larger `B₁, B₂` generating `B₃` such that every valuation subring over `B` contains `B₁` or `B₂`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.adjoinChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.overlapChart`: the constructed reciprocal-adjunction
  charts and their absolutely integrally closed overlap.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem`: dichotomy for a
  non-valuation absolutely integrally closed subring `S ⊆ K` and an ideal `I` of `S`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`: every
  prime of `B / J B` lifts to every intermediate `B' ≤ V` for a dominating valuation subring `V`.
* `TauCeti.absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart_left`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart_right`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.inf_eq`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.IsSplitting.eq_zero_of_comap_eq_zero`,
  `TauCeti.absolutelyIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`:
  constructed splitting, spectral covering, gluing, Kummer surjectivity, and Mayer–Vietoris
  exactness.

## Provenance

Adapted from `New.Variety.absIntegrallyClosedSubrings`,
`New.Variety.absIntegrallyClosedSubrings.quotientFunctor`,
`New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`,
`New.Variety.IsMayerVietorisExact`,
`New.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`,
`New.Variety.absIntegrallyClosedSubrings.IsSplitting`, and
`New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `TauCeti.IsAbsolutelyIntegrallyClosed` and Mathlib's
`Subring.eq_iInf_of_isIntegrallyClosedIn`. See
`TauCeti/AlgebraicGeometry/Sites/Etale/ProperBaseChange/LineCharts.lean` for the line-chart,
Kummer, and Hensel sources.
-/

public section

namespace TauCeti

open CategoryTheory CommRingCat Ideal _root_.IsLocalRing IsLocalization LocalSubring Polynomial
  PrimeSpectrum _root_.Subring

/-! ### Splitting dichotomy for non-valuation AIC subrings -/

section Dichotomy

variable {K : Type*} [Field K] {S : Subring K}

/-- **Splitting dichotomy for non-valuation absolutely integrally closed subrings.** Let `S` be an
absolutely integrally closed subring of `K` that is not a valuation ring of `K`, and let `I` be an
ideal of `S`. Then there is `t ∈ K` with `t ∉ S` and `t⁻¹ ∉ S` such that either `b * (1 - t) = 1`
for some `b : S` satisfying `b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1`, or `S` is a
local ring. -/
theorem IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem
    [hS : IsAbsolutelyIntegrallyClosed S] (I : Ideal S) (hnot : ¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧
      ((∃ b : S, (b : K) * (1 - t) = 1 ∧
          (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1)) ∨
        IsLocalRing S) := by
  by_contra hnone
  -- Any `b : S` satisfying the side condition must have `b` or `1 - b` a unit.
  have hunit : ∀ b : S, (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1) →
      IsUnit b ∨ IsUnit (1 - b) := fun b hb ↦ by
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht_inv, hmul⟩ := Subring.exists_notMem_and_inv_notMem_of_not_isUnit b h.1 h.2
    exact hnone ⟨t, ht, ht_inv, Or.inl ⟨b, hmul, hb⟩⟩
  -- Solving `ρ * (ρ - 1) = r` for `r ∈ I` inside the AIC ring `S` yields `ε + r * ε ^ 2 = 1`.
  have hsolve : ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1 := fun r hr ↦ by
    nontriviality S
    let p : S[X] := X ^ 2 - X - C r
    have hp_monic : p.Monic := by dsimp only [p]; monicity!
    have hp_deg : 0 < p.natDegree := by
      have : p.natDegree = 2 := by dsimp only [p]; compute_degree!
      omega
    obtain ⟨ρ, hρ⟩ := hS.exists_root p hp_monic hp_deg
    have hprod : ρ * (ρ - 1) = r := by
      have h0 : ρ ^ 2 - ρ - r = 0 := by simpa [p, IsRoot] using hρ
      linear_combination h0
    obtain hu | hu := hunit ρ (Or.inl (by rwa [hprod]))
    · obtain ⟨ε, hε⟩ := hu.exists_right_inv
      exact ⟨ε, by linear_combination (ρ * ε - ε + 1) * hε - ε ^ 2 * hprod⟩
    · obtain ⟨ε, hε⟩ := hu.exists_right_inv
      exact ⟨ε, by linear_combination (1 - ρ * ε) * hε - ε ^ 2 * hprod⟩
  -- With `hsolve` holding, `S` is local, so any `t ∉ S` with `t⁻¹ ∉ S` witnesses the second branch.
  have hlocal : IsLocalRing S :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ hunit a (Or.inr hsolve)
  push Not at hnot
  obtain ⟨t, ht, ht_inv⟩ := hnot
  exact hnone ⟨t, ht, ht_inv, Or.inr hlocal⟩

end Dichotomy

/-! ### Mayer–Vietoris exactness for preorder functors -/

/-- Exactness of the Mayer–Vietoris sequence `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
`F : P ⥤ AddCommGrpCat` from a preorder `P` and `a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c`. -/
structure IsMayerVietorisExact {P : Type*} [Preorder P] (F : P ⥤ AddCommGrpCat) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) : Prop where
  /-- Injectivity on the left: an element vanishing in `F b₁` and `F b₂` is zero. -/
  eq_zero (f : F.obj a) (hf₁ : F.map l₁.hom f = 0) (hf₂ : F.map l₂.hom f = 0) : f = 0
  /-- Exactness in the middle: compatible elements of `F b₁` and `F b₂` come from `F a`. -/
  exists_glue (x : F.obj b₁) (y : F.obj b₂) (hxy : F.map h₁.hom x = F.map h₂.hom y) :
    ∃ f : F.obj a, F.map l₁.hom f = x ∧ F.map l₂.hom f = y
  /-- Surjectivity on the right: every element of `F c` is a difference. -/
  exists_eq_sub (z : F.obj c) :
    ∃ (x : F.obj b₁) (y : F.obj b₂), z = F.map h₁.hom x - F.map h₂.hom y

/-! ### The poset of AIC subrings over `γ : D →+* K` and splittings -/

section AbsolutelyIntegrallyClosedSubringsPoset

variable {D : Type*} [CommRing D] {K : Type*} [Field K]

/-- The set of absolutely integrally closed subrings of `K` containing the image of `γ : D →+* K`.
-/
def absolutelyIntegrallyClosedSubrings (γ : D →+* K) : Set (Subring K) :=
  {B : Subring K | γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B}

/-- Membership in `absolutelyIntegrallyClosedSubrings γ` means containing `γ.range` and being
absolutely integrally closed. -/
@[simp]
theorem mem_absolutelyIntegrallyClosedSubrings_iff {γ : D →+* K} {B : Subring K} :
    B ∈ absolutelyIntegrallyClosedSubrings γ ↔ γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B :=
  (Iff.rfl)

namespace absolutelyIntegrallyClosedSubrings

variable {γ : D →+* K}

/-- Every member of `absolutelyIntegrallyClosedSubrings γ` contains `γ.range`. -/
theorem range_le (B : absolutelyIntegrallyClosedSubrings γ) : γ.range ≤ B.val :=
  (mem_absolutelyIntegrallyClosedSubrings_iff.mp B.property).1

/-- Every member of `absolutelyIntegrallyClosedSubrings γ` is absolutely integrally closed. -/
instance isAbsolutelyIntegrallyClosed (B : absolutelyIntegrallyClosedSubrings γ) :
    IsAbsolutelyIntegrallyClosed B.val :=
  (mem_absolutelyIntegrallyClosedSubrings_iff.mp B.property).2

/-- The corestriction of `γ : D →+* K` to a member `B` of `absolutelyIntegrallyClosedSubrings γ`. -/
def toRingHom (B : absolutelyIntegrallyClosedSubrings γ) : D →+* B.val :=
  γ.codRestrict B.val fun d ↦ range_le B ⟨d, rfl⟩

/-- Applying `toRingHom B` and coercing to `K` recovers `γ`. -/
@[simp]
theorem coe_toRingHom_apply (B : absolutelyIntegrallyClosedSubrings γ) (d : D) :
    (toRingHom B d : K) = γ d :=
  (rfl)

/-- The extended ideal `J B` of an ideal `J` of `D` along `toRingHom B : D →+* B`. -/
abbrev extendedIdeal (J : Ideal D) (B : absolutelyIntegrallyClosedSubrings γ) : Ideal B.val :=
  J.map (toRingHom B)

/-- Extending `J B` along the inclusion `B ≤ B'` produces `J B'`. -/
theorem map_extendedIdeal (J : Ideal D) {B B' : absolutelyIntegrallyClosedSubrings γ}
    (hle : B ≤ B') :
    (extendedIdeal J B).map (Subring.inclusion hle) = extendedIdeal J B' :=
  J.map_map (toRingHom B) (Subring.inclusion hle)

/-- `J B` is contained in the contraction of `J B'` along `Subring.inclusion hle`. -/
theorem extendedIdeal_le_comap (J : Ideal D) {B B' : absolutelyIntegrallyClosedSubrings γ}
    (hle : B ≤ B') :
    extendedIdeal J B ≤ (extendedIdeal J B').comap (Subring.inclusion hle) := by
  rw [← map_extendedIdeal J hle]
  exact Ideal.le_comap_map

/-- Over a pre-valuation ring `D`, any element in `(J B).map ψ` is divisible by `ψ i` for some
`i ∈ J B`. -/
theorem exists_mem_extendedIdeal_dvd [PreValuationRing D] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ)
    {E : Type*} [CommRing E] (ψ : B.val →+* E) {x : E} (hx : x ∈ (extendedIdeal J B).map ψ) :
    ∃ i ∈ extendedIdeal J B, ψ i ∣ x := by
  obtain ⟨d, hd, hdx⟩ := (Ideal.mem_map_iff_exists_dvd_of_dvd_total (ψ.comp (toRingHom B))
    fun a _ b _ ↦ (ValuationRing.dvd_total a b).imp (map_dvd _) (map_dvd _)).mp
      ((J.map_map (toRingHom B) ψ).le hx)
  exact ⟨toRingHom B d, Ideal.mem_map_of_mem _ hd, hdx⟩

/-- If `ℓ : ℕ` is a unit in `D`, then it is a unit in every
`B ∈ absolutelyIntegrallyClosedSubrings γ`. -/
theorem isUnit_natCast_of_isUnit {ℓ : ℕ} (hℓ : IsUnit (ℓ : D))
    (B : absolutelyIntegrallyClosedSubrings γ) :
    IsUnit (ℓ : B.val) := by
  simpa using hℓ.map (toRingHom B)

/-- Pulling back a basic open `D(mk k)` along `Ideal.quotientMap` of an inclusion `B ≤ B'` gives
`D(mk (inclusion hle k))`. -/
theorem comap_quotientMap_preimage_basicOpen (J : Ideal D)
    {B B' : absolutelyIntegrallyClosedSubrings γ} (hle : B ≤ B')
    (k : B.val) :
    PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B') (Subring.inclusion hle)
        (extendedIdeal_le_comap J hle)) ⁻¹'
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (extendedIdeal J B) k) : Set _) =
      (PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (extendedIdeal J B') (Subring.inclusion hle k)) : Set _) := by
  ext p
  simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk]

/-- The functor `B ↦ B / J B` on `absolutelyIntegrallyClosedSubrings γ`, ordered by inclusion. -/
@[expose] def quotientFunctor (J : Ideal D) (γ : D →+* K) :
    absolutelyIntegrallyClosedSubrings γ ⥤ CommRingCat where
  obj B := CommRingCat.of (B.val ⧸ extendedIdeal J B)
  map {B B'} l := CommRingCat.ofHom
    (Ideal.quotientMap (extendedIdeal J B') (Subring.inclusion l.le)
      (extendedIdeal_le_comap J l.le))
  map_id B := by
    apply CommRingCat.hom_ext
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp [Ideal.quotientMap_mk, Subring.inclusion_rfl]
  map_comp {B B' B''} f g := by
    apply CommRingCat.hom_ext
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    have hinc : Subring.inclusion (f.le.trans g.le) x =
        Subring.inclusion g.le (Subring.inclusion f.le x) :=
      Subtype.ext (by simp [Subring.coe_inclusion])
    simp [Ideal.quotientMap_mk, hinc]

/-- On objects, `quotientFunctor J γ` sends `B` to `B / J B`. -/
@[simp]
theorem quotientFunctor_obj (J : Ideal D) (γ : D →+* K) (B : absolutelyIntegrallyClosedSubrings γ) :
    (quotientFunctor J γ).obj B = CommRingCat.of (B.val ⧸ extendedIdeal J B) :=
  rfl

/-- On morphisms, `quotientFunctor J γ` sends `B ≤ B'` to `Ideal.quotientMap`. -/
@[simp]
theorem quotientFunctor_map (J : Ideal D) (γ : D →+* K)
    {B B' : absolutelyIntegrallyClosedSubrings γ} (l : B ⟶ B') :
    (quotientFunctor J γ).map l = CommRingCat.ofHom (Ideal.quotientMap (extendedIdeal J B')
      (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)) :=
  rfl

/-- Every prime `p` of `B / J B` lifts to `Spec (B' / J B')` for every
`B' ∈ absolutelyIntegrallyClosedSubrings γ` with `B ≤ B' ≤ V`, for a suitable valuation subring
`V` of `K` containing `B`. -/
theorem exists_valuationSubring_mem_range_comap (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    ∃ V : ValuationSubring K, B.val ≤ V.toSubring ∧
      ∀ (B' : absolutelyIntegrallyClosedSubrings γ) (hle : B ≤ B'), B'.val ≤ V.toSubring →
        p ∈ Set.range (PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion hle) (extendedIdeal_le_comap J hle))) := by
  let q : PrimeSpectrum B.val := p.comap (Ideal.Quotient.mk (extendedIdeal J B))
  obtain ⟨V, hV_le⟩ := (LocalSubring.ofPrime B.val q.asIdeal).exists_le_valuationSubring
  obtain ⟨hV, _⟩ := LocalSubring.le_def.mp hV_le
  have hBV : B.val ≤ V.toSubring := (LocalSubring.le_ofPrime B.val q.asIdeal).trans hV
  have hcentre : ∀ a : B.val, (⟨a, hBV a.property⟩ : V) ∈ maximalIdeal V ↔ a ∈ q.asIdeal := fun a ↦
    (IsLocalRing.mem_maximalIdeal _).trans <|
      (not_congr (isUnit_map_iff (Subring.inclusion hV) _)).trans <|
        (IsLocalRing.mem_maximalIdeal _).symm.trans
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q.asIdeal a)
  refine ⟨V, hBV, fun B' hle hB'V ↦ ?_⟩
  have hJ : extendedIdeal J B' ≤ (maximalIdeal V).comap (Subring.inclusion hB'V) := by
    refine Ideal.map_le_of_le_comap fun d hd ↦ ?_
    have hq : toRingHom B d ∈ q.asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hd)]
      exact p.asIdeal.zero_mem
    exact (hcentre _).mpr hq
  let ψ : B'.val ⧸ extendedIdeal J B' →+* V ⧸ maximalIdeal V :=
    Ideal.Quotient.lift (extendedIdeal J B')
      ((Ideal.Quotient.mk (maximalIdeal V)).comp (Subring.inclusion hB'V))
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hx)
  let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field (maximalIdeal V)
  refine ⟨PrimeSpectrum.comap ψ ⟨⊥, (Ideal.bot_isMaximal (K := V ⧸ maximalIdeal V)).isPrime⟩, ?_⟩
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk, ψ,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact (hcentre a).trans (by rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap])

/-- A **splitting** of `B ∈ absolutelyIntegrallyClosedSubrings γ` into strictly larger
`B₁, B₂ ∈ absolutelyIntegrallyClosedSubrings γ` generating `B₃`: every valuation subring of `K`
containing `B` contains `B₁` or `B₂`. -/
structure IsSplitting (B B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ) : Prop where
  /-- `B₁` is strictly larger than `B`. -/
  lt_left : B < B₁
  /-- `B₂` is strictly larger than `B`. -/
  lt_right : B < B₂
  /-- `B₃` is generated by `B₁` and `B₂`. -/
  eq_sup : B₃.val = B₁.val ⊔ B₂.val
  /-- Every valuation subring of `K` containing `B` contains `B₁` or `B₂`. -/
  le_or_le (V : ValuationSubring K) (hV : B.val ≤ V.toSubring) :
    B₁.val ≤ V.toSubring ∨ B₂.val ≤ V.toSubring

namespace IsSplitting

variable {B B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ}

/-- The left chart `B₁` is contained in `B₃`. -/
theorem left_le (h : IsSplitting B B₁ B₂ B₃) : B₁ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_left.trans h.eq_sup.ge)

/-- The right chart `B₂` is contained in `B₃`. -/
theorem right_le (h : IsSplitting B B₁ B₂ B₃) : B₂ ≤ B₃ :=
  Subtype.coe_le_coe.mp (le_sup_right.trans h.eq_sup.ge)

/-- For a splitting `B` into `B₁` and `B₂`, the intersection `B₁ ⊓ B₂` equals `B`. -/
theorem inf_eq (h : IsSplitting B B₁ B₂ B₃) : B₁.val ⊓ B₂.val = B.val := by
  refine le_antisymm ?_ (le_inf h.lt_left.le h.lt_right.le)
  refine (le_iInf fun ⟨V, hBV⟩ ↦ ?_).trans Subring.eq_iInf_of_isIntegrallyClosedIn.ge
  exact (h.le_or_le V hBV).elim inf_le_of_left_le inf_le_of_right_le

/-- The spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`. -/
theorem mem_range_comap_or (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    p ∈ Set.range (PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₁)
        (Subring.inclusion h.lt_left.le) (extendedIdeal_le_comap J h.lt_left.le))) ∨
      p ∈ Set.range (PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₂)
        (Subring.inclusion h.lt_right.le) (extendedIdeal_le_comap J h.lt_right.le))) := by
  obtain ⟨V, hBV, hrange⟩ := exists_valuationSubring_mem_range_comap J B p
  exact (h.le_or_le V hBV).imp (hrange B₁ h.lt_left.le) (hrange B₂ h.lt_right.le)

/-- A locally constant function on `Spec (B / J B)` whose pull-backs to `Spec (B₁ / J B₁)` and
`Spec (B₂ / J B₂)` both vanish is zero. -/
theorem eq_zero_of_comap_eq_zero {Λ : Type*} [Zero Λ] (J : Ideal D) (h : IsSplitting B B₁ B₂ B₃)
    (f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ)
    (hf₁ : f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₁)
        (Subring.inclusion h.lt_left.le) (extendedIdeal_le_comap J h.lt_left.le)),
      PrimeSpectrum.continuous_comap _⟩ = 0)
    (hf₂ : f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B₂)
        (Subring.inclusion h.lt_right.le) (extendedIdeal_le_comap J h.lt_right.le)),
      PrimeSpectrum.continuous_comap _⟩ = 0) :
    f = 0 := by
  refine LocallyConstant.ext fun p ↦ ?_
  obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := h.mem_range_comap_or J p
  · exact LocallyConstant.congr_fun hf₁ p₁
  · exact LocallyConstant.congr_fun hf₂ p₂

end IsSplitting

/-- The chart `integralClosure (Algebra.adjoin B.val {s}) K` as an element of
`absolutelyIntegrallyClosedSubrings γ`. -/
def adjoinChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    absolutelyIntegrallyClosedSubrings γ :=
  ⟨(_root_.integralClosure (Algebra.adjoin B.val {s}) K).toSubring,
    (range_le B).trans fun x hx ↦
      (_root_.integralClosure (Algebra.adjoin B.val {s}) K).algebraMap_mem
        (algebraMap B.val _ ⟨x, hx⟩),
    inferInstanceAs (IsAbsolutelyIntegrallyClosed
      (_root_.integralClosure (Algebra.adjoin B.val {s}) K))⟩

/-- The underlying subring of `adjoinChart B s` is
`(_root_.integralClosure (Algebra.adjoin B.val {s}) K).toSubring`. -/
@[simp]
theorem adjoinChart_val [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) (s : K) :
    (adjoinChart B s).val = (_root_.integralClosure (Algebra.adjoin B.val {s}) K).toSubring :=
  (rfl)

/-- The overlap chart `integralClosure (Algebra.adjoin B.val {t, t⁻¹}) K` as an element of
`absolutelyIntegrallyClosedSubrings γ`, for `t ≠ 0`. -/
def overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht : t ≠ 0) :
    absolutelyIntegrallyClosedSubrings γ :=
  let u : Kˣ := Units.mk0 t ht
  ⟨(_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K).toSubring,
    (range_le B).trans fun x hx ↦
      (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K).algebraMap_mem
        (algebraMap B.val _ ⟨x, hx⟩),
    inferInstanceAs (IsAbsolutelyIntegrallyClosed
      (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K))⟩

/-- The underlying subring of `overlapChart B ht` is the integral closure of `B[t, t⁻¹]` in `K`. -/
@[simp]
theorem overlapChart_val [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) {t : K}
    (ht : t ≠ 0) :
    (overlapChart B ht).val =
      (_root_.integralClosure
        (Algebra.adjoin B.val {(Units.mk0 t ht : K), (((Units.mk0 t ht)⁻¹ : Kˣ) : K)})
        K).toSubring :=
  (rfl)

/-- The left chart `adjoinChart B t` sits inside `overlapChart B ht`. -/
theorem adjoinChart_le_overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ)
    {t : K} (ht : t ≠ 0) :
    adjoinChart B t ≤ overlapChart B ht :=
  Subring.integralClosure_adjoin_toSubring_le_iff.mpr
    ⟨fun x hx ↦ (_root_.integralClosure _ K).algebraMap_mem (algebraMap B.val _ ⟨x, hx⟩),
      (_root_.integralClosure _ K).algebraMap_mem
        (⟨Units.mk0 t ht, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
          Algebra.adjoin B.val {(Units.mk0 t ht : K), (((Units.mk0 t ht)⁻¹ : Kˣ) : K)})⟩

/-- The right chart `adjoinChart B t⁻¹` sits inside `overlapChart B ht`. -/
theorem adjoinChart_inv_le_overlapChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ)
    {t : K} (ht : t ≠ 0) :
    adjoinChart B t⁻¹ ≤ overlapChart B ht :=
  Subring.integralClosure_adjoin_toSubring_le_iff.mpr
    ⟨fun x hx ↦ (_root_.integralClosure _ K).algebraMap_mem (algebraMap B.val _ ⟨x, hx⟩),
      (_root_.integralClosure _ K).algebraMap_mem
        (⟨((Units.mk0 t ht)⁻¹ : Kˣ), Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩ :
          Algebra.adjoin B.val {(Units.mk0 t ht : K), (((Units.mk0 t ht)⁻¹ : Kˣ) : K)})⟩

/-- The overlap chart `overlapChart B ht` is the localization of `adjoinChart B t` away from any
element `t₁` with value `t`. -/
theorem isLocalization_away_overlapChart_left [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht : t ≠ 0)
    (t₁ : (adjoinChart B t).val) (ht₁ : (t₁ : K) = t) :
    letI : Algebra (adjoinChart B t).val (overlapChart B ht).val :=
      (Subring.inclusion (adjoinChart_le_overlapChart B ht)).toAlgebra
    IsLocalization.Away t₁ (overlapChart B ht).val := by
  let u : Kˣ := Units.mk0 t ht
  have h_eq : t₁ = u.integralClosureAdjoinGen B.val :=
    Subtype.ext (ht₁.trans (u.coe_integralClosureAdjoinGen (R := B.val)).symm)
  rw [h_eq]
  let : Algebra (_root_.integralClosure (Algebra.adjoin B.val {(u : K)}) K)
      (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K) :=
    (Subring.inclusion (adjoinChart_le_overlapChart B ht)).toAlgebra
  have : IsScalarTower (_root_.integralClosure (Algebra.adjoin B.val {(u : K)}) K)
      (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K) K :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact u.isLocalization_away_integralClosure_adjoin_insert_inv (R := B.val)

/-- The overlap chart `overlapChart B ht` is the localization of `adjoinChart B t⁻¹` away from any
element `t₂` with value `t⁻¹`. -/
theorem isLocalization_away_overlapChart_right [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht : t ≠ 0)
    (t₂ : (adjoinChart B t⁻¹).val) (ht₂ : (t₂ : K) = t⁻¹) :
    letI : Algebra (adjoinChart B t⁻¹).val (overlapChart B ht).val :=
      (Subring.inclusion (adjoinChart_inv_le_overlapChart B ht)).toAlgebra
    IsLocalization.Away t₂ (overlapChart B ht).val := by
  let u : Kˣ := Units.mk0 t ht
  have h_eq : t₂ = u⁻¹.integralClosureAdjoinGen B.val :=
    Subtype.ext (by simp [ht₂, u])
  rw [h_eq]
  let : Algebra (_root_.integralClosure (Algebra.adjoin B.val {((u⁻¹ : Kˣ) : K)}) K)
      (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K) :=
    (Subring.inclusion (adjoinChart_inv_le_overlapChart B ht)).toAlgebra
  have : IsScalarTower (_root_.integralClosure (Algebra.adjoin B.val {((u⁻¹ : Kˣ) : K)}) K)
      (_root_.integralClosure (Algebra.adjoin B.val {(u : K), ((u⁻¹ : Kˣ) : K)}) K) K :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact u.isLocalization_away_inv_integralClosure_adjoin_insert_inv (R := B.val)

/-- The overlap chart `overlapChart B ht` equals the join `adjoinChart B t ⊔ adjoinChart B t⁻¹`. -/
theorem overlapChart_val_eq_sup [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht : t ≠ 0) :
    (overlapChart B ht).val = (adjoinChart B t).val ⊔ (adjoinChart B t⁻¹).val := by
  let u : Kˣ := Units.mk0 t ht
  have h1 : (adjoinChart B t).val ≤ (overlapChart B ht).val := adjoinChart_le_overlapChart B ht
  have h2 : (adjoinChart B t⁻¹).val ≤ (overlapChart B ht).val :=
    adjoinChart_inv_le_overlapChart B ht
  refine le_antisymm ?_ (sup_le h1 h2)
  let : Algebra (adjoinChart B t).val (overlapChart B ht).val := (Subring.inclusion h1).toAlgebra
  have : IsScalarTower (adjoinChart B t).val (overlapChart B ht).val K :=
    IsScalarTower.of_algebraMap_eq' rfl
  let t₁ : (adjoinChart B t).val := u.integralClosureAdjoinGen B.val
  have hloc := isLocalization_away_overlapChart_left B ht t₁
    (u.coe_integralClosureAdjoinGen (R := B.val))
  intro x hx
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj t₁ (⟨x, hx⟩ : (overlapChart B ht).val)
  have hval : x * t ^ n = y := by
    have := congrArg (algebraMap (overlapChart B ht).val K) hy
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply (adjoinChart B t).val _ K,
      ← IsScalarTower.algebraMap_apply (adjoinChart B t).val _ K] at this
    -- Both `algebraMap _ K` maps are `Subtype.val` on the `integralClosure` subrings.
    change x * ((u.integralClosureAdjoinGen B.val : _) : K) ^ n = (y : K) at this
    rwa [u.coe_integralClosureAdjoinGen (R := B.val)] at this
  have hxeq : x = (y : K) * (t⁻¹) ^ n := by
    rw [← hval, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  rw [hxeq]
  exact mul_mem
    ((le_sup_left : (adjoinChart B t).val ≤ (adjoinChart B t).val ⊔ (adjoinChart B t⁻¹).val)
      y.property)
    (pow_mem ((le_sup_right : (adjoinChart B t⁻¹).val ≤
        (adjoinChart B t).val ⊔ (adjoinChart B t⁻¹).val)
      ((_root_.integralClosure _ K).algebraMap_mem
        (⟨t⁻¹, Algebra.self_mem_adjoin_singleton B.val t⁻¹⟩ : Algebra.adjoin B.val {t⁻¹}))) n)

/-- Given `B ∈ absolutelyIntegrallyClosedSubrings γ` and `t ∈ K` with `t ∉ B` and `t⁻¹ ∉ B`,
the constructed reciprocal
adjunction charts `adjoinChart B t`, `adjoinChart B t⁻¹`, and `overlapChart B` form a splitting of
`B`. -/
theorem isSplitting_adjoinChart [IsAlgClosed K] (B : absolutelyIntegrallyClosedSubrings γ) {t : K}
    (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) :
    IsSplitting B (adjoinChart B t) (adjoinChart B t⁻¹)
      (overlapChart B (TauCeti.ne_zero_of_notMem ht)) := by
  have hlt : ∀ {s : K}, s ∉ B.val → B < adjoinChart B s := fun {s} hs ↦ by
    rw [← Subtype.coe_lt_coe, lt_iff_le_not_ge]
    refine ⟨fun x hx ↦ (_root_.integralClosure _ K).algebraMap_mem (algebraMap B.val _ ⟨x, hx⟩),
      fun hle ↦ hs (hle ((_root_.integralClosure _ K).algebraMap_mem
        (⟨s, Algebra.self_mem_adjoin_singleton B.val s⟩ : Algebra.adjoin B.val {s})))⟩
  refine ⟨hlt ht, hlt ht_inv, overlapChart_val_eq_sup B (TauCeti.ne_zero_of_notMem ht),
    fun V hV ↦ ?_⟩
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  rw [adjoinChart_val, adjoinChart_val, integralClosure_adjoin_toSubring_le_iff,
    integralClosure_adjoin_toSubring_le_iff]
  exact (V.mem_or_inv_mem t).imp (And.intro hV) (And.intro hV)

/-- The functor `B ↦ LocallyConstant (Spec (B / J B)) Λ` on
`absolutelyIntegrallyClosedSubrings γ`. -/
@[expose] def locallyConstantFunctor (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ] :
    absolutelyIntegrallyClosedSubrings γ ⥤ AddCommGrpCat where
  obj B := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ)
  map {B B'} l := AddCommGrpCat.ofHom
    { toFun := fun f ↦ f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)),
        PrimeSpectrum.continuous_comap _⟩
      map_zero' := LocallyConstant.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl }
  map_id B := by
    ext f p
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.id_apply, LocallyConstant.coe_comap, Function.comp_apply, ContinuousMap.coe_mk]
    congr 1
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk, Subring.inclusion_rfl]
  map_comp {B B' B''} f g := by
    ext h p
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.comp_apply, LocallyConstant.coe_comap, Function.comp_apply,
      ContinuousMap.coe_mk]
    congr 1
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hinc : Subring.inclusion (f.le.trans g.le) a =
        Subring.inclusion g.le (Subring.inclusion f.le a) :=
      Subtype.ext (by simp [Subring.coe_inclusion])
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk, hinc]

/-- On objects, `locallyConstantFunctor J γ Λ` sends `B` to
`LocallyConstant (PrimeSpectrum (B / J B)) Λ`. -/
@[simp]
theorem locallyConstantFunctor_obj (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ]
    (B : absolutelyIntegrallyClosedSubrings γ) :
    (locallyConstantFunctor J γ Λ).obj B =
      AddCommGrpCat.of (LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ) :=
  (rfl)

/-- On morphisms, `locallyConstantFunctor J γ Λ` acts by `LocallyConstant.comap` along
`PrimeSpectrum.comap` of `Ideal.quotientMap`. -/
@[simp]
theorem locallyConstantFunctor_map_apply (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ]
    {B B' : absolutelyIntegrallyClosedSubrings γ} (l : B ⟶ B')
    (f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ) :
    (locallyConstantFunctor J γ Λ).map l f =
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)),
        PrimeSpectrum.continuous_comap _⟩ :=
  rfl

end absolutelyIntegrallyClosedSubrings

end AbsolutelyIntegrallyClosedSubringsPoset

section JointExistence

variable {D : Type*} [CommRing D] {K : Type*} [Field K] {γ : D →+* K}

/-- If `B ∈ absolutelyIntegrallyClosedSubrings γ` and `b * (1 - t) = 1` for `b : B.val` and
`t : K`, then
`adjoinChart B t` is the localization of `B.val` away from `b`. -/
private theorem isLocalization_away_adjoinChart_of_mul_one_sub [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (b : B.val) (hb : (b : K) * (1 - t) = 1)
    {hB₁ : B.val ≤ (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val} :
    @IsLocalization.Away B.val _ b (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val _
      (Subring.inclusion hB₁).toAlgebra := by
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val :=
    (Subring.inclusion hB₁).toAlgebra
  have hb_unit : IsUnit (B.val.subtype b) := isUnit_iff_exists_inv.mpr ⟨1 - t, hb⟩
  let φ : Localization.Away b →+* K := IsLocalization.Away.lift b hb_unit
  have hφ_alg : ∀ r : B.val, φ (algebraMap B.val (Localization.Away b) r) = r :=
    IsLocalization.Away.lift_eq b hb_unit
  have hφ_inv : φ (IsLocalization.Away.invSelf b) = 1 - t := by
    rw [eq_inv_of_mul_eq_one_right hb, ← hφ_alg]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one])
  have : IsAbsolutelyIntegrallyClosed (Localization.Away b) :=
    IsAbsolutelyIntegrallyClosed.of_isLocalization (Submonoid.powers b)
  have : IsAbsolutelyIntegrallyClosed φ.range :=
    IsAbsolutelyIntegrallyClosed.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hle : (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val ≤ φ.range :=
    Subring.integralClosure_adjoin_toSubring_le_iff.mpr
      ⟨fun r hr ↦ ⟨_, hφ_alg ⟨r, hr⟩⟩,
        by simpa using φ.range.sub_mem φ.range.one_mem ⟨IsLocalization.Away.invSelf b, hφ_inv⟩⟩
  refine IsLocalization.Away.mk b
    (isUnit_iff_exists_inv.mpr ⟨⟨1 - t, sub_mem (one_mem _)
      ((_root_.integralClosure _ K).algebraMap_mem
        (⟨t, Algebra.self_mem_adjoin_singleton B.val t⟩ : Algebra.adjoin B.val {t}))⟩,
      Subtype.ext hb⟩)
    (fun z ↦ ?_) (fun x y hxy ↦ ⟨0, by rw [Subring.inclusion_injective hB₁ hxy]⟩)
  obtain ⟨u, hu⟩ : ∃ u : Localization.Away b, φ u = z := hle z.property
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj b u
  refine ⟨n, r, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_pow, RingHom.algebraMap_toAlgebra, Subring.coe_inclusion]
  rw [← hu, ← hφ_alg b, ← map_pow, ← map_mul, hr, hφ_alg]

/-- Every element of `overlapChart B ht0` is integral over the subalgebra generated by `t` and
`t⁻¹` over `B`. -/
private theorem isIntegral_adjoin_pair_overlapChart [IsAlgClosed K]
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht0 : t ≠ 0)
    {hB₃ : B.val ≤ (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val}
    (t₁' t₂' : (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val) (ht₁' : (t₁' : K) = t)
    (ht₂' : (t₂' : K) = t⁻¹) (z : (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val) :
    letI : Algebra B.val (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val :=
      (Subring.inclusion hB₃).toAlgebra
    IsIntegral (Algebra.adjoin B.val
      ({t₁', t₂'} : Set (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val))
      z := by
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val :=
    (Subring.inclusion hB₃).toAlgebra
  have : IsScalarTower B.val (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val K :=
    IsScalarTower.of_algebraMap_eq' rfl
  let L : Subalgebra B.val (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val :=
    Algebra.adjoin B.val
      ({t₁', t₂'} : Set (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val)
  let ιK : (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val →ₐ[B.val] K :=
    IsScalarTower.toAlgHom B.val (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val K
  have hle : Algebra.adjoin B.val {(Units.mk0 t ht0 : K), (((Units.mk0 t ht0)⁻¹ : Kˣ) : K)} ≤
      L.map ιK := by
    refine Algebra.adjoin_le fun y hy ↦ ?_
    rcases hy with rfl | rfl
    · exact ⟨t₁', Algebra.subset_adjoin (by simp), ht₁'⟩
    · exact ⟨t₂', Algebra.subset_adjoin (by simp), ht₂'⟩
  let e : L ≃ₐ[B.val] L.map ιK := L.equivMapOfInjective ιK (Subring.subtype_injective _)
  let φ : Algebra.adjoin B.val
      {(Units.mk0 t ht0 : K), (((Units.mk0 t ht0)⁻¹ : Kˣ) : K)} →+* L :=
    e.symm.toRingHom.comp (Subalgebra.inclusion hle).toRingHom
  obtain ⟨p, hp, hpeval⟩ : IsIntegral (Algebra.adjoin B.val
      {(Units.mk0 t ht0 : K), (((Units.mk0 t ht0)⁻¹ : Kˣ) : K)}) (z : K) := z.property
  refine ⟨p.map φ, hp.map φ, Subring.subtype_injective _ ?_⟩
  rw [map_zero, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  have hcomp : (absolutelyIntegrallyClosedSubrings.overlapChart B ht0).val.subtype.comp
      ((algebraMap L _).comp φ) =
      algebraMap _ K := RingHom.ext fun y ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨y.val, hle y.property⟩)
  rw [hcomp]
  exact hpeval

/-- Gluing locally constant functions along the reciprocal-adjunction charts of a splitting via
line-chart clopen descent. -/
private theorem exists_comap_eq_and_comap_eq_of_adjoinChart [PreValuationRing D]
    (J : Ideal D) {Λ : Type*} {B B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ}
    (h_split : absolutelyIntegrallyClosedSubrings.IsSplitting B B₁ B₂ B₃)
    (t₁ : B₁.val) (t₂ : B₂.val)
    (h_loc₁ : @IsLocalization.Away B₁.val _ t₁ B₃.val _
      (Subring.inclusion h_split.left_le).toAlgebra)
    (h_loc₂ : @IsLocalization.Away B₂.val _ t₂ B₃.val _
      (Subring.inclusion h_split.right_le).toAlgebra)
    (hts : Subring.inclusion h_split.left_le t₁ * Subring.inclusion h_split.right_le t₂ = 1)
    (hD : letI : Algebra B.val B₃.val :=
        (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
      ∀ z : B₃.val, IsIntegral (Algebra.adjoin B.val
        {Subring.inclusion h_split.left_le t₁, Subring.inclusion h_split.right_le t₂}) z)
    (x : LocallyConstant
      (PrimeSpectrum (B₁.val ⧸ absolutelyIntegrallyClosedSubrings.extendedIdeal J B₁)) Λ)
    (y : LocallyConstant
      (PrimeSpectrum (B₂.val ⧸ absolutelyIntegrallyClosedSubrings.extendedIdeal J B₂)) Λ)
    (hxy :
      x.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.left_le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩ =
      y.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.right_le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩) :
    ∃ f : LocallyConstant
        (PrimeSpectrum (B.val ⧸ absolutelyIntegrallyClosedSubrings.extendedIdeal J B)) Λ,
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.lt_left.le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩ = x ∧
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion h_split.lt_right.le)
          (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J _)),
        PrimeSpectrum.continuous_comap _⟩ = y := by
  let : Algebra B.val B₁.val := (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val B₂.val := (Subring.inclusion h_split.lt_right.le).toAlgebra
  let : Algebra B.val B₃.val :=
    (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
  let : Algebra B₁.val B₃.val := (Subring.inclusion h_split.left_le).toAlgebra
  let : Algebra B₂.val B₃.val := (Subring.inclusion h_split.right_le).toAlgebra
  have : IsScalarTower B.val B₁.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.val B₂.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have h_onto (u : B₁.val) (v : B₂.val)
      (huv : algebraMap B₁.val B₃.val u = algebraMap B₂.val B₃.val v) :
      (u, v) ∈ Set.range (algebraMap B.val (B₁.val × B₂.val)) := by
    obtain ⟨a, ha₁, ha₂⟩ := Subring.exists_inclusion_eq_and_inclusion_eq
      h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le h_split.inf_eq.le
      u v huv
    exact ⟨a, Prod.ext ha₁ ha₂⟩
  obtain ⟨f, hf₁, hf₂⟩ :=
    LocallyConstant.exists_apply_eq_and_apply_eq_of_fibers (h_split.mem_range_comap_or J) x y
    fun c ↦ by
      obtain ⟨k, hk₁, hk₂⟩ := exists_eq_basicOpen_of_isClopen_of_preimage_eq
        (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) t₁ t₂ hts hD
        h_onto (absolutelyIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd J B)
        (absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_left.le)
        (absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_right.le)
        (absolutelyIntegrallyClosedSubrings.map_extendedIdeal J
          (h_split.lt_left.le.trans h_split.left_le))
        (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.left_le)
        (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.right_le)
        (x.isLocallyConstant.isClopen_fiber c) (y.isLocallyConstant.isClopen_fiber c)
        (Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
      refine ⟨(PrimeSpectrum.basicOpen
          (Ideal.Quotient.mk (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) k) :
          Set _), (PrimeSpectrum.basicOpen _).isOpen, ?_, ?_⟩
      · rw [absolutelyIntegrallyClosedSubrings.comap_quotientMap_preimage_basicOpen]
        exact hk₁
      · rw [absolutelyIntegrallyClosedSubrings.comap_quotientMap_preimage_basicOpen]
        exact hk₂
  exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩

/-- Translate the splitting dichotomy branch for `t ∉ B, t⁻¹ ∉ B` into the line-chart hypothesis
on `adjoinChart B t` and `adjoinChart B t⁻¹`. -/
private theorem lineChart_cases_of_dichotomy [IsAlgClosed K] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings γ) {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val)
    (t₁ : (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val) (ht₁ : (t₁ : K) = t)
    (t₂ : (absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹).val) (ht₂ : (t₂ : K) = t⁻¹)
    (h_case : (∃ b : B.val, (b : K) * (1 - t) = 1 ∧
        (b * (b - 1) ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B ∨
          ∀ r ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B,
            ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val) :
    let h_split := absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart B ht ht_inv
    letI : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val :=
      (Subring.inclusion h_split.lt_left.le).toAlgebra
    letI : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹).val :=
      (Subring.inclusion h_split.lt_right.le).toAlgebra
    (∃ b : B.val, algebraMap B.val _ b * (1 - t₁) = 1 ∧
        (algebraMap B.val _ b - 1) * (t₂ - 1) = 1 ∧
        IsLocalization.Away b (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val ∧
        (b * (b - 1) ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B ∨
          ∀ r ∈ absolutelyIntegrallyClosedSubrings.extendedIdeal J B,
            ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val := by
  intro h_split
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t).val :=
    (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val (absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹).val :=
    (Subring.inclusion h_split.lt_right.le).toAlgebra
  have ht0 : t ≠ 0 := TauCeti.ne_zero_of_notMem ht
  exact h_case.imp_left fun ⟨b, hb, hb_case⟩ ↦
    ⟨b, Subtype.ext (by
        simpa [RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, ht₁] using hb),
      Subtype.ext (by
        have h1 := TauCeti.one_sub_mul_one_sub_inv_eq_one ht0 hb
        simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
          RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, ht₂]
        linear_combination h1),
      isLocalization_away_adjoinChart_of_mul_one_sub B b hb, hb_case⟩

/-- **Joint existence of a splitting and Mayer–Vietoris exactness.** Over an algebraically closed
field `K`, a pre-valuation ring `D` with `γ : D →+* K`, an ideal `J` of `D`, and a prime `ℓ`
invertible in `D`, every non-valuation `B ∈ absolutelyIntegrallyClosedSubrings γ` admits a
splitting `B₁, B₂, B₃` on which `locallyConstantFunctor J γ (ZMod ℓ)` is Mayer–Vietoris exact. -/
theorem absolutelyIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact [IsAlgClosed K]
    [PreValuationRing D] (J : Ideal D) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : D))
    (B : absolutelyIntegrallyClosedSubrings γ) (hB : ¬∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    ∃ (B₁ B₂ B₃ : absolutelyIntegrallyClosedSubrings γ)
      (h_split : absolutelyIntegrallyClosedSubrings.IsSplitting B B₁ B₂ B₃),
      IsMayerVietorisExact (absolutelyIntegrallyClosedSubrings.locallyConstantFunctor J γ (ZMod ℓ))
        h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by
  obtain ⟨t, ht, ht_inv, h_case⟩ :=
    IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem (S := B.val)
      (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) hB
  have ht0 : t ≠ 0 := TauCeti.ne_zero_of_notMem ht
  let u : Kˣ := Units.mk0 t ht0
  let B₁ := absolutelyIntegrallyClosedSubrings.adjoinChart B t
  let B₂ := absolutelyIntegrallyClosedSubrings.adjoinChart B t⁻¹
  let B₃ := absolutelyIntegrallyClosedSubrings.overlapChart B ht0
  have h_split : absolutelyIntegrallyClosedSubrings.IsSplitting B B₁ B₂ B₃ :=
    absolutelyIntegrallyClosedSubrings.isSplitting_adjoinChart B ht ht_inv
  let t₁ : B₁.val := u.integralClosureAdjoinGen B.val
  let t₂ : B₂.val := u⁻¹.integralClosureAdjoinGen B.val
  have ht₁_val : (t₁ : K) = t := u.coe_integralClosureAdjoinGen (R := B.val)
  have ht₂_val : (t₂ : K) = t⁻¹ := by simp [t₂, u]
  let : Algebra B.val B₁.val := (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val B₂.val := (Subring.inclusion h_split.lt_right.le).toAlgebra
  let : Algebra B.val B₃.val :=
    (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
  let : Algebra B₁.val B₃.val := (Subring.inclusion h_split.left_le).toAlgebra
  let : Algebra B₂.val B₃.val := (Subring.inclusion h_split.right_le).toAlgebra
  have : IsScalarTower B.val B₁.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.val B₂.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have h_loc₁ : IsLocalization.Away t₁ B₃.val :=
    absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart_left B ht0 t₁ ht₁_val
  have h_loc₂ : IsLocalization.Away t₂ B₃.val :=
    absolutelyIntegrallyClosedSubrings.isLocalization_away_overlapChart_right B ht0 t₂ ht₂_val
  have hts : algebraMap B₁.val B₃.val t₁ * algebraMap B₂.val B₃.val t₂ = 1 :=
    Subtype.ext (by
      simp [RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, ht₁_val, ht₂_val,
        mul_inv_cancel₀ ht0])
  have hD : ∀ z : B₃.val,
      IsIntegral (Algebra.adjoin B.val {algebraMap B₁.val B₃.val t₁, algebraMap B₂.val B₃.val t₂})
        z :=
    fun z ↦ isIntegral_adjoin_pair_overlapChart B ht0 (algebraMap B₁.val B₃.val t₁)
      (algebraMap B₂.val B₃.val t₂) ht₁_val ht₂_val z
  refine ⟨B₁, B₂, B₃, h_split,
    fun f hf₁ hf₂ ↦ h_split.eq_zero_of_comap_eq_zero J f hf₁ hf₂,
    fun x y hxy ↦ exists_comap_eq_and_comap_eq_of_adjoinChart J h_split t₁ t₂
      h_loc₁ h_loc₂ hts hD x y hxy,
    fun z ↦ exists_eq_locallyConstant_sub_of_lineChart
      (absolutelyIntegrallyClosedSubrings.extendedIdeal J B) t₁ t₂ hts hD
      (absolutelyIntegrallyClosedSubrings.isUnit_natCast_of_isUnit hℓ B)
      (lineChart_cases_of_dichotomy J B ht ht_inv t₁ ht₁_val t₂ ht₂_val h_case)
      (absolutelyIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd J B)
      (absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_left.le)
      (absolutelyIntegrallyClosedSubrings.map_extendedIdeal J h_split.lt_right.le)
      (absolutelyIntegrallyClosedSubrings.map_extendedIdeal J
        (h_split.lt_left.le.trans h_split.left_le))
      (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.left_le)
      (absolutelyIntegrallyClosedSubrings.extendedIdeal_le_comap J h_split.right_le) z⟩

end JointExistence

end TauCeti
