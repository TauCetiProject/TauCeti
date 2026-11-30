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
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Units
import TauCeti.AlgebraicGeometry.Sites.Etale.ProperBaseChange.LineCharts
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Splitting absolutely integrally closed subrings of an algebraically closed field

For a ring homomorphism `γ : D →+* K` into an algebraically closed field `K` and an ideal `J` of
`D`, this file develops the algebraic and spectral splitting machinery on the poset
`TauCeti.aicSubrings γ` of absolutely integrally closed subrings of `K` containing the image of
`γ`.

Given a subring `B ∈ aicSubrings γ` that is not a valuation ring of `K`, replacing `B` by the
integral closures `B₁ = B.val.integralClosureAdjoin t` and `B₂ = B.val.integralClosureAdjoin t⁻¹`
of `B[t]` and `B[t⁻¹]` for a suitable `t ∈ K` with `t, t⁻¹ ∉ B` produces a splitting
(`TauCeti.aicSubrings.IsSplitting`): `B < B₁`, `B < B₂`, `B₃ = B₁ ⊔ B₂`, and every valuation
subring of `K` containing `B` contains `B₁` or `B₂`. Consequently:

* `B₁ ⊓ B₂ = B` (`TauCeti.aicSubrings.IsSplitting.inf_eq`);
* the overlap `B₃ = B₁ ⊔ B₂` is a localization of either chart away from `t` or `t⁻¹`, hence
  absolutely integrally closed (`Subring.isLocalization_away_sup_integralClosureAdjoin_left`,
  `Subring.isLocalization_away_sup_integralClosureAdjoin_right`, and
  `Subring.isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin`);
* the spectra `Spec (B₁ / J B₁)` and `Spec (B₂ / J B₂)` cover `Spec (B / J B)`
  (`TauCeti.aicSubrings.IsSplitting.mem_range_comap_or`);
* any locally constant function on `Spec (B / J B)` pulling back to `0` on both charts is `0`
  (`TauCeti.aicSubrings.IsSplitting.eq_zero_of_comap_eq_zero`);
* when `D` is a pre-valuation ring and `ℓ` is a prime invertible in `D`, line-chart clopen descent
  and Kummer surjectivity give the joint existence of a splitting `B₁, B₂, B₃` and a
  Mayer–Vietoris exact sequence for `TauCeti.aicSubrings.locallyConstantFunctor J γ (ZMod ℓ)`
  across all branches of the splitting dichotomy
  (`TauCeti.aicSubrings.exists_isSplitting_isMayerVietorisExact`).

## Main definitions

* `TauCeti.IsMayerVietorisExact`: exactness of `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
  `F : P ⥤ AddCommGrpCat` from a preorder.
* `TauCeti.aicSubrings`: the set of absolutely integrally closed subrings of `K` containing
  `γ.range`.
* `TauCeti.aicSubrings.quotientFunctor`: the functor `B ↦ B / J B` on `aicSubrings γ`.
* `TauCeti.aicSubrings.locallyConstantFunctor`: the functor
  `B ↦ LocallyConstant (Spec (B / J B)) Λ` on `aicSubrings γ`.
* `TauCeti.aicSubrings.IsSplitting`: a splitting of `B` into strictly larger `B₁, B₂` generating
  `B₃` such that every valuation subring over `B` contains `B₁` or `B₂`.
* `TauCeti.aicSubrings.adjoinChart`, `TauCeti.aicSubrings.overlapChart`: the constructed
  reciprocal-adjunction charts and their absolutely integrally closed overlap.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem`: dichotomy for a
  non-valuation absolutely integrally closed subring `S ⊆ K` and an ideal `I` of `S`.
* `TauCeti.aicSubrings.exists_valuationSubring_mem_range_comap`: every prime of `B / J B` lifts to
  every intermediate `B' ≤ V` for a dominating valuation subring `V`.
* `TauCeti.aicSubrings.isSplitting_adjoinChart`,
  `TauCeti.aicSubrings.IsSplitting.inf_eq`, `TauCeti.aicSubrings.IsSplitting.mem_range_comap_or`,
  `TauCeti.aicSubrings.IsSplitting.eq_zero_of_comap_eq_zero`,
  `TauCeti.aicSubrings.exists_isSplitting_isMayerVietorisExact`:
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
  PrimeSpectrum Subring

/-! ### Splitting dichotomy for non-valuation AIC subrings -/

section Dichotomy

variable {K : Type*} [Field K] {S : Subring K}

/-- If neither `b` nor `1 - b` is a unit of a subring `S` of a field `K`, then `t = 1 - b⁻¹`
satisfies `t ∉ S`, `t⁻¹ ∉ S`, and `b * (1 - t) = 1`. -/
theorem exists_notMem_and_inv_notMem_of_not_isUnit (b : S) (hb : ¬IsUnit b)
    (h1 : ¬IsUnit (1 - b)) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧ (b : K) * (1 - t) = 1 := by
  have hb0 : (b : K) ≠ 0 := fun h ↦ h1 (by simp [ZeroMemClass.coe_eq_zero.mp h])
  have h10 : 1 - (b : K) ≠ 0 := fun h ↦
    hb (by simp [show b = 1 from Subtype.ext (sub_eq_zero.mp h).symm])
  refine ⟨1 - (b : K)⁻¹, fun hmem ↦ hb ?_, fun hmem ↦ h1 ?_, by simp [hb0]⟩
  · exact Subring.isUnit_of_inv_mem b hb0 (by simpa using S.sub_mem S.one_mem hmem)
  · have hinv : (1 - (b : K))⁻¹ = 1 - (1 - (b : K)⁻¹)⁻¹ := by
      have h10' : (b : K) - 1 ≠ 0 := fun h ↦ h10 (by linear_combination -h)
      have hne : 1 - (b : K)⁻¹ = ((b : K) - 1) / (b : K) := by field_simp [hb0]
      rw [hne, inv_div]
      field_simp [hb0, h10, h10']
      ring
    exact Subring.isUnit_of_inv_mem (1 - b) h10
      (by push_cast; rw [hinv]; exact S.sub_mem S.one_mem hmem)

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
    obtain ⟨t, ht, ht_inv, hmul⟩ := exists_notMem_and_inv_notMem_of_not_isUnit b h.1 h.2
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

section AICSubringsPoset

variable {D : Type*} [CommRing D] {K : Type*} [Field K]

/-- The set of absolutely integrally closed subrings of `K` containing the image of `γ : D →+* K`.
-/
def aicSubrings (γ : D →+* K) : Set (Subring K) :=
  {B : Subring K | γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B}

/-- Membership in `aicSubrings γ` means containing `γ.range` and being absolutely integrally
closed. -/
@[simp]
theorem mem_aicSubrings_iff {γ : D →+* K} {B : Subring K} :
    B ∈ aicSubrings γ ↔ γ.range ≤ B ∧ IsAbsolutelyIntegrallyClosed B :=
  (Iff.rfl)

namespace aicSubrings

variable {γ : D →+* K}

/-- Every member of `aicSubrings γ` contains `γ.range`. -/
theorem range_le (B : aicSubrings γ) : γ.range ≤ B.val :=
  (mem_aicSubrings_iff.mp B.property).1

/-- Every member of `aicSubrings γ` is absolutely integrally closed. -/
instance isAbsolutelyIntegrallyClosed (B : aicSubrings γ) :
    IsAbsolutelyIntegrallyClosed B.val :=
  (mem_aicSubrings_iff.mp B.property).2

/-- The corestriction of `γ : D →+* K` to a member `B` of `aicSubrings γ`. -/
def toRingHom (B : aicSubrings γ) : D →+* B.val :=
  γ.codRestrict B.val fun d ↦ range_le B ⟨d, rfl⟩

/-- Applying `toRingHom B` and coercing to `K` recovers `γ`. -/
@[simp]
theorem coe_toRingHom_apply (B : aicSubrings γ) (d : D) : (toRingHom B d : K) = γ d :=
  (rfl)

/-- The extended ideal `J B` of an ideal `J` of `D` along `toRingHom B : D →+* B`. -/
abbrev extendedIdeal (J : Ideal D) (B : aicSubrings γ) : Ideal B.val :=
  J.map (toRingHom B)

/-- Extending `J B` along the inclusion `B ≤ B'` produces `J B'`. -/
theorem map_extendedIdeal (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B') :
    (extendedIdeal J B).map (Subring.inclusion hle) = extendedIdeal J B' :=
  J.map_map (toRingHom B) (Subring.inclusion hle)

/-- `J B` is contained in the contraction of `J B'` along `Subring.inclusion hle`. -/
theorem extendedIdeal_le_comap (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B') :
    extendedIdeal J B ≤ (extendedIdeal J B').comap (Subring.inclusion hle) := by
  rw [← map_extendedIdeal J hle]
  exact Ideal.le_comap_map

/-- Over a pre-valuation ring `D`, any element in `(J B).map ψ` is divisible by `ψ i` for some
`i ∈ J B`. -/
theorem exists_mem_extendedIdeal_dvd [PreValuationRing D] (J : Ideal D) (B : aicSubrings γ)
    {E : Type*} [CommRing E] (ψ : B.val →+* E) {x : E} (hx : x ∈ (extendedIdeal J B).map ψ) :
    ∃ i ∈ extendedIdeal J B, ψ i ∣ x := by
  obtain ⟨d, hd, hdx⟩ := (Ideal.mem_map_iff_exists_dvd_of_dvd_total (ψ.comp (toRingHom B))
    fun a _ b _ ↦ (ValuationRing.dvd_total a b).imp (map_dvd _) (map_dvd _)).mp
      ((J.map_map (toRingHom B) ψ).le hx)
  exact ⟨toRingHom B d, Ideal.mem_map_of_mem _ hd, hdx⟩

/-- If `ℓ : ℕ` is a unit in `D`, then it is a unit in every `B ∈ aicSubrings γ`. -/
theorem isUnit_natCast_of_isUnit {ℓ : ℕ} (hℓ : IsUnit (ℓ : D)) (B : aicSubrings γ) :
    IsUnit (ℓ : B.val) := by
  simpa using hℓ.map (toRingHom B)

/-- Pulling back a basic open `D(mk k)` along `Ideal.quotientMap` of an inclusion `B ≤ B'` gives
`D(mk (inclusion hle k))`. -/
theorem comap_quotientMap_preimage_basicOpen (J : Ideal D) {B B' : aicSubrings γ} (hle : B ≤ B')
    (k : B.val) :
    PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B') (Subring.inclusion hle)
        (extendedIdeal_le_comap J hle)) ⁻¹'
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (extendedIdeal J B) k) : Set _) =
      (PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (extendedIdeal J B') (Subring.inclusion hle k)) : Set _) := by
  ext p
  simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk]

/-- The functor `B ↦ B / J B` on `aicSubrings γ`, ordered by inclusion. -/
@[expose] def quotientFunctor (J : Ideal D) (γ : D →+* K) : aicSubrings γ ⥤ CommRingCat where
  obj B := CommRingCat.of (B.val ⧸ extendedIdeal J B)
  map {B B'} l := CommRingCat.ofHom
    (Ideal.quotientMap (extendedIdeal J B') (Subring.inclusion l.le)
      (extendedIdeal_le_comap J l.le))
  map_id B := by
    apply CommRingCat.hom_ext
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp [Ideal.quotientMap_mk]
    rfl
  map_comp {B B' B''} f g := by
    apply CommRingCat.hom_ext
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp [Ideal.quotientMap_mk]
    rfl

/-- On objects, `quotientFunctor J γ` sends `B` to `B / J B`. -/
@[simp]
theorem quotientFunctor_obj (J : Ideal D) (γ : D →+* K) (B : aicSubrings γ) :
    (quotientFunctor J γ).obj B = CommRingCat.of (B.val ⧸ extendedIdeal J B) :=
  rfl

/-- On morphisms, `quotientFunctor J γ` sends `B ≤ B'` to `Ideal.quotientMap`. -/
@[simp]
theorem quotientFunctor_map (J : Ideal D) (γ : D →+* K) {B B' : aicSubrings γ} (l : B ⟶ B') :
    (quotientFunctor J γ).map l = CommRingCat.ofHom (Ideal.quotientMap (extendedIdeal J B')
      (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)) :=
  rfl

/-- Every prime `p` of `B / J B` lifts to `Spec (B' / J B')` for every `B' ∈ aicSubrings γ` with
`B ≤ B' ≤ V`, for a suitable valuation subring `V` of `K` containing `B`. -/
theorem exists_valuationSubring_mem_range_comap (J : Ideal D) (B : aicSubrings γ)
    (p : PrimeSpectrum (B.val ⧸ extendedIdeal J B)) :
    ∃ V : ValuationSubring K, B.val ≤ V.toSubring ∧
      ∀ (B' : aicSubrings γ) (hle : B ≤ B'), B'.val ≤ V.toSubring →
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

/-- A **splitting** of `B ∈ aicSubrings γ` into strictly larger `B₁, B₂ ∈ aicSubrings γ` generating
`B₃`: every valuation subring of `K` containing `B` contains `B₁` or `B₂`. -/
structure IsSplitting (B B₁ B₂ B₃ : aicSubrings γ) : Prop where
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

variable {B B₁ B₂ B₃ : aicSubrings γ}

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

/-- If `t ∈ K` satisfies `t ∉ B` and `t⁻¹ ∉ B`, then any supplied `B₁, B₂, B₃ ∈ aicSubrings γ`
with `B₁ = B.val.integralClosureAdjoin t`, `B₂ = B.val.integralClosureAdjoin t⁻¹`, and
`B₃ = B₁ ⊔ B₂` form a splitting of `B`. -/
theorem isSplitting_of_integralClosureAdjoin {B B₁ B₂ B₃ : aicSubrings γ}
    {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val)
    (hB₁ : B₁.val = B.val.integralClosureAdjoin t)
    (hB₂ : B₂.val = B.val.integralClosureAdjoin t⁻¹)
    (hB₃ : B₃.val = B₁.val ⊔ B₂.val) :
    IsSplitting B B₁ B₂ B₃ := by
  have hlt : ∀ {s : K} {B' : aicSubrings γ}, s ∉ B.val → B'.val = B.val.integralClosureAdjoin s →
      B < B' := fun {s B'} hs hB' ↦ by
    rw [← Subtype.coe_lt_coe, hB', lt_iff_le_not_ge]
    exact ⟨B.val.le_integralClosureAdjoin s,
      fun hle ↦ hs (hle (B.val.mem_integralClosureAdjoin s))⟩
  refine ⟨hlt ht hB₁, hlt ht_inv hB₂, hB₃, fun V hV ↦ ?_⟩
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  rw [hB₁, hB₂, Subring.integralClosureAdjoin_le_iff, Subring.integralClosureAdjoin_le_iff]
  exact (V.mem_or_inv_mem t).imp (And.intro hV) (And.intro hV)

/-- The chart `B.val.integralClosureAdjoin s` as an element of `aicSubrings γ`. -/
def adjoinChart [IsAlgClosed K] (B : aicSubrings γ) (s : K) : aicSubrings γ :=
  ⟨B.val.integralClosureAdjoin s, (range_le B).trans (B.val.le_integralClosureAdjoin s),
    inferInstance⟩

/-- The underlying subring of `adjoinChart B s` is `B.val.integralClosureAdjoin s`. -/
@[simp]
theorem adjoinChart_val [IsAlgClosed K] (B : aicSubrings γ) (s : K) :
    (adjoinChart B s).val = B.val.integralClosureAdjoin s :=
  (rfl)

/-- The overlap chart `B.val.integralClosureAdjoin t ⊔ B.val.integralClosureAdjoin t⁻¹` as an
element of `aicSubrings γ`, for `t ≠ 0`, proved absolutely integrally closed as a localization of
either chart. -/
def overlapChart [IsAlgClosed K] (B : aicSubrings γ) {t : K} (ht : t ≠ 0) : aicSubrings γ :=
  ⟨B.val.integralClosureAdjoin t ⊔ B.val.integralClosureAdjoin t⁻¹,
    (range_le B).trans ((B.val.le_integralClosureAdjoin t).trans le_sup_left),
    B.val.isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin ht⟩

/-- The underlying subring of `overlapChart B ht` is the join of the two reciprocal charts. -/
@[simp]
theorem overlapChart_val [IsAlgClosed K] (B : aicSubrings γ) {t : K} (ht : t ≠ 0) :
    (overlapChart B ht).val = B.val.integralClosureAdjoin t ⊔ B.val.integralClosureAdjoin t⁻¹ :=
  (rfl)

/-- Given `B ∈ aicSubrings γ` and `t ∈ K` with `t ∉ B` and `t⁻¹ ∉ B`, the constructed reciprocal
adjunction charts `adjoinChart B t`, `adjoinChart B t⁻¹`, and `overlapChart B` form a splitting of
`B`. -/
theorem isSplitting_adjoinChart [IsAlgClosed K] (B : aicSubrings γ) {t : K}
    (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) :
    IsSplitting B (adjoinChart B t) (adjoinChart B t⁻¹)
      (overlapChart B (Subring.ne_zero_of_notMem ht)) :=
  isSplitting_of_integralClosureAdjoin ht ht_inv (adjoinChart_val B t) (adjoinChart_val B t⁻¹)
    (overlapChart_val B (Subring.ne_zero_of_notMem ht))

/-- The functor `B ↦ LocallyConstant (Spec (B / J B)) Λ` on `aicSubrings γ`. -/
@[expose] def locallyConstantFunctor (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ] :
    aicSubrings γ ⥤ AddCommGrpCat where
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
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk]
    rfl
  map_comp {B B' B''} f g := by
    ext h p
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.comp_apply, LocallyConstant.coe_comap, Function.comp_apply,
      ContinuousMap.coe_mk]
    congr 1
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.quotientMap_mk]
    rfl

/-- On objects, `locallyConstantFunctor J γ Λ` sends `B` to
`LocallyConstant (PrimeSpectrum (B / J B)) Λ`. -/
theorem locallyConstantFunctor_obj (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ]
    (B : aicSubrings γ) :
    (locallyConstantFunctor J γ Λ).obj B =
      AddCommGrpCat.of (LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ) :=
  rfl

/-- On morphisms, `locallyConstantFunctor J γ Λ` acts by `LocallyConstant.comap` along
`PrimeSpectrum.comap` of `Ideal.quotientMap`. -/
@[simp]
theorem locallyConstantFunctor_map_apply (J : Ideal D) (γ : D →+* K) (Λ : Type*) [AddCommGroup Λ]
    {B B' : aicSubrings γ} (l : B ⟶ B')
    (f : LocallyConstant (PrimeSpectrum (B.val ⧸ extendedIdeal J B)) Λ) :
    (locallyConstantFunctor J γ Λ).map l f =
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap (extendedIdeal J B')
          (Subring.inclusion l.le) (extendedIdeal_le_comap J l.le)),
        PrimeSpectrum.continuous_comap _⟩ :=
  rfl

end aicSubrings

end AICSubringsPoset

section JointExistence

variable {D : Type*} [CommRing D] {K : Type*} [Field K] {γ : D →+* K}

/-- Gluing locally constant functions along the reciprocal-adjunction charts of a splitting via
line-chart clopen descent. -/
private theorem exists_comap_eq_and_comap_eq_of_adjoinChart [IsAlgClosed K] [PreValuationRing D]
    (J : Ideal D) {Λ : Type*} (B : aicSubrings γ) {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val)
    (x : LocallyConstant
      (PrimeSpectrum ((aicSubrings.adjoinChart B t).val ⧸
        aicSubrings.extendedIdeal J (aicSubrings.adjoinChart B t))) Λ)
    (y : LocallyConstant
      (PrimeSpectrum ((aicSubrings.adjoinChart B t⁻¹).val ⧸
        aicSubrings.extendedIdeal J (aicSubrings.adjoinChart B t⁻¹))) Λ)
    (hxy :
      x.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion (aicSubrings.isSplitting_adjoinChart B ht ht_inv).left_le)
          (aicSubrings.extendedIdeal_le_comap J _)), PrimeSpectrum.continuous_comap _⟩ =
      y.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion (aicSubrings.isSplitting_adjoinChart B ht ht_inv).right_le)
          (aicSubrings.extendedIdeal_le_comap J _)), PrimeSpectrum.continuous_comap _⟩) :
    ∃ f : LocallyConstant (PrimeSpectrum (B.val ⧸ aicSubrings.extendedIdeal J B)) Λ,
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion (aicSubrings.isSplitting_adjoinChart B ht ht_inv).lt_left.le)
          (aicSubrings.extendedIdeal_le_comap J _)), PrimeSpectrum.continuous_comap _⟩ = x ∧
      f.comap ⟨PrimeSpectrum.comap (Ideal.quotientMap _
          (Subring.inclusion (aicSubrings.isSplitting_adjoinChart B ht ht_inv).lt_right.le)
          (aicSubrings.extendedIdeal_le_comap J _)), PrimeSpectrum.continuous_comap _⟩ = y := by
  have ht0 : t ≠ 0 := Subring.ne_zero_of_notMem ht
  let B₁ := aicSubrings.adjoinChart B t
  let B₂ := aicSubrings.adjoinChart B t⁻¹
  let B₃ := aicSubrings.overlapChart B ht0
  have h_split : aicSubrings.IsSplitting B B₁ B₂ B₃ :=
    aicSubrings.isSplitting_adjoinChart B ht ht_inv
  let t₁ : B₁.val := ⟨t, B.val.mem_integralClosureAdjoin t⟩
  let t₂ : B₂.val := ⟨t⁻¹, B.val.mem_integralClosureAdjoin t⁻¹⟩
  let : Algebra B.val B₁.val := (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val B₂.val := (Subring.inclusion h_split.lt_right.le).toAlgebra
  let : Algebra B.val B₃.val :=
    (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
  let : Algebra B₁.val B₃.val := (Subring.inclusion h_split.left_le).toAlgebra
  let : Algebra B₂.val B₃.val := (Subring.inclusion h_split.right_le).toAlgebra
  have : IsScalarTower B.val B₁.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.val B₂.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away t₁ B₃.val :=
    B.val.isLocalization_away_sup_integralClosureAdjoin_left ht0
  have : IsLocalization.Away t₂ B₃.val :=
    B.val.isLocalization_away_sup_integralClosureAdjoin_right ht0
  have h_onto (u : B₁.val) (v : B₂.val)
      (huv : algebraMap B₁.val B₃.val u = algebraMap B₂.val B₃.val v) :
      (u, v) ∈ Set.range (algebraMap B.val (B₁.val × B₂.val)) := by
    obtain ⟨a, ha₁, ha₂⟩ := Subring.exists_inclusion_eq_and_inclusion_eq_of_inf_eq
      h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le h_split.inf_eq u v huv
    exact ⟨a, Prod.ext ha₁ ha₂⟩
  obtain ⟨f, hf₁, hf₂⟩ := LocallyConstant.exists_of_fibers (h_split.mem_range_comap_or J) x y
    fun c ↦ by
      obtain ⟨k, hk₁, hk₂⟩ := exists_eq_basicOpen_of_isClopen_of_preimage_eq
        (aicSubrings.extendedIdeal J B) t₁ t₂ (Subtype.ext (mul_inv_cancel₀ ht0))
        (fun z ↦ Subring.isIntegral_adjoin_pair_of_le_sup (algebraMap B₁.val B₃.val t₁)
          (algebraMap B₂.val B₃.val t₂) le_rfl z)
        h_onto (aicSubrings.exists_mem_extendedIdeal_dvd J B)
        (aicSubrings.map_extendedIdeal J h_split.lt_left.le)
        (aicSubrings.map_extendedIdeal J h_split.lt_right.le)
        (aicSubrings.map_extendedIdeal J (h_split.lt_left.le.trans h_split.left_le))
        (aicSubrings.extendedIdeal_le_comap J h_split.left_le)
        (aicSubrings.extendedIdeal_le_comap J h_split.right_le)
        (x.isLocallyConstant.isClopen_fiber c) (y.isLocallyConstant.isClopen_fiber c)
        (Set.ext fun p ↦ (LocallyConstant.congr_fun hxy p).congr_left)
      refine ⟨(PrimeSpectrum.basicOpen (Ideal.Quotient.mk (aicSubrings.extendedIdeal J B) k) :
          Set _), (PrimeSpectrum.basicOpen _).isOpen, ?_, ?_⟩
      · rw [aicSubrings.comap_quotientMap_preimage_basicOpen]
        exact hk₁
      · rw [aicSubrings.comap_quotientMap_preimage_basicOpen]
        exact hk₂
  exact ⟨f, LocallyConstant.ext hf₁, LocallyConstant.ext hf₂⟩

/-- **Joint existence of a splitting and Mayer–Vietoris exactness.** Over an algebraically closed
field `K`, a pre-valuation ring `D` with `γ : D →+* K`, an ideal `J` of `D`, and a prime `ℓ`
invertible in `D`, every non-valuation `B ∈ aicSubrings γ` admits a splitting `B₁, B₂, B₃` on which
`locallyConstantFunctor J γ (ZMod ℓ)` is Mayer–Vietoris exact. -/
theorem aicSubrings.exists_isSplitting_isMayerVietorisExact [IsAlgClosed K] [PreValuationRing D]
    (J : Ideal D) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : D)) (B : aicSubrings γ)
    (hB : ¬∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    ∃ (B₁ B₂ B₃ : aicSubrings γ) (h_split : aicSubrings.IsSplitting B B₁ B₂ B₃),
      IsMayerVietorisExact (aicSubrings.locallyConstantFunctor J γ (ZMod ℓ))
        h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by
  -- Apply the splitting dichotomy to pick `t ∉ B` with `t⁻¹ ∉ B` and construct the three charts.
  obtain ⟨t, ht, ht_inv, h_case⟩ :=
    IsAbsolutelyIntegrallyClosed.exists_notMem_and_inv_notMem (S := B.val)
      (aicSubrings.extendedIdeal J B) hB
  have ht0 : t ≠ 0 := Subring.ne_zero_of_notMem ht
  let B₁ : aicSubrings γ := aicSubrings.adjoinChart B t
  let B₂ : aicSubrings γ := aicSubrings.adjoinChart B t⁻¹
  let B₃ : aicSubrings γ := aicSubrings.overlapChart B ht0
  have h_split : aicSubrings.IsSplitting B B₁ B₂ B₃ :=
    aicSubrings.isSplitting_adjoinChart B ht ht_inv
  let t₁ : B₁.val := ⟨t, B.val.mem_integralClosureAdjoin t⟩
  let t₂ : B₂.val := ⟨t⁻¹, B.val.mem_integralClosureAdjoin t⁻¹⟩
  let : Algebra B.val B₁.val := (Subring.inclusion h_split.lt_left.le).toAlgebra
  let : Algebra B.val B₂.val := (Subring.inclusion h_split.lt_right.le).toAlgebra
  let : Algebra B.val B₃.val :=
    (Subring.inclusion (h_split.lt_left.le.trans h_split.left_le)).toAlgebra
  let : Algebra B₁.val B₃.val := (Subring.inclusion h_split.left_le).toAlgebra
  let : Algebra B₂.val B₃.val := (Subring.inclusion h_split.right_le).toAlgebra
  have : IsScalarTower B.val B₁.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.val B₂.val B₃.val := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away t₁ B₃.val :=
    B.val.isLocalization_away_sup_integralClosureAdjoin_left ht0
  have : IsLocalization.Away t₂ B₃.val :=
    B.val.isLocalization_away_sup_integralClosureAdjoin_right ht0
  -- Translate the dichotomy branch into the line-chart hypothesis `h_cases`.
  have h_cases : (∃ b : B.val, algebraMap B.val B₁.val b * (1 - t₁) = 1 ∧
        (algebraMap B.val B₂.val b - 1) * (t₂ - 1) = 1 ∧ IsLocalization.Away b B₁.val ∧
        (b * (b - 1) ∈ aicSubrings.extendedIdeal J B ∨
          ∀ r ∈ aicSubrings.extendedIdeal J B, ∃ ε : B.val, ε + r * ε ^ 2 = 1)) ∨
      IsLocalRing B.val :=
    h_case.imp_left fun ⟨b, hb, hb_case⟩ ↦
      ⟨b, Subtype.ext hb, Subtype.ext (by
          have h1 := Subring.one_sub_mul_one_sub_inv_eq_one ht0 hb
          simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
            RingHom.algebraMap_toAlgebra, Subring.coe_inclusion, t₂]
          linear_combination h1),
        Subring.isLocalization_away_integralClosureAdjoin b hb, hb_case⟩
  -- Assemble left injectivity, middle gluing, and right Kummer surjectivity.
  refine ⟨B₁, B₂, B₃, h_split,
    fun f hf₁ hf₂ ↦ h_split.eq_zero_of_comap_eq_zero J f hf₁ hf₂,
    fun x y hxy ↦ exists_comap_eq_and_comap_eq_of_adjoinChart J B ht ht_inv x y hxy,
    fun z ↦ exists_eq_locallyConstant_sub_of_lineChart (aicSubrings.extendedIdeal J B) t₁ t₂
      (Subtype.ext (mul_inv_cancel₀ ht0))
      (fun u ↦ Subring.isIntegral_adjoin_pair_of_le_sup (algebraMap B₁.val B₃.val t₁)
        (algebraMap B₂.val B₃.val t₂) le_rfl u)
      (aicSubrings.isUnit_natCast_of_isUnit hℓ B) h_cases
      (aicSubrings.exists_mem_extendedIdeal_dvd J B)
      (aicSubrings.map_extendedIdeal J h_split.lt_left.le)
      (aicSubrings.map_extendedIdeal J h_split.lt_right.le)
      (aicSubrings.map_extendedIdeal J (h_split.lt_left.le.trans h_split.left_le))
      (aicSubrings.extendedIdeal_le_comap J h_split.left_le)
      (aicSubrings.extendedIdeal_le_comap J h_split.right_le) z⟩

end JointExistence

end TauCeti
