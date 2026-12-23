/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Germ.DiscreteValuation
public import TauCeti.Analysis.Meromorphic.OrderFiltration
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Meromorphic germs as a localization of analytic germs

Restriction to the punctured neighbourhood identifies the analytic germs with the
nonnegative order part of the meromorphic germ field. Inverting the centred
coordinate suffices to obtain the whole field. Every step of the order filtration
is a signed coordinate power times the analytic germ ring.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.analyticGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- Restrict an analytic germ to the punctured neighbourhood. -/
def toMeromorphic (a : 𝕜) : analyticGerms 𝕜 a →+* meromorphicGerms 𝕜 a where
  toFun x := ⟨(x : Germ (𝓝 a) 𝕜).compTendsto id (tendsto_id.mono_left nhdsWithin_le_nhds), by
    obtain ⟨f, hf, he⟩ := mem_analyticGerms_iff.mp x.property
    rw [← he, Germ.coe_compTendsto, coe_mem_meromorphicGerms]
    exact hf.meromorphicAt⟩
  map_zero' := Subtype.ext (Germ.const_compTendsto 0 (tendsto_id.mono_left nhdsWithin_le_nhds))
  map_one' := Subtype.ext (Germ.const_compTendsto 1 (tendsto_id.mono_left nhdsWithin_le_nhds))
  map_add' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt x
    obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt y
    apply Subtype.ext
    simp only [Subring.coe_add, coe_ofAnalyticAt, ← Germ.coe_add, Germ.coe_compTendsto]
    rfl
  map_mul' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt x
    obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt y
    apply Subtype.ext
    simp only [Subring.coe_mul, coe_ofAnalyticAt, ← Germ.coe_mul, Germ.coe_compTendsto]
    rfl

/-- Restriction uses the same representative. -/
theorem toMeromorphic_ofAnalyticAt (f : 𝕜 → 𝕜) (hf : AnalyticAt 𝕜 f a) :
    toMeromorphic a (ofAnalyticAt f hf) = meromorphicGerms.mk f hf.meromorphicAt := by
  apply Subtype.ext
  change (ofAnalyticAt f hf : Germ (𝓝 a) 𝕜).compTendsto id
    (tendsto_id.mono_left nhdsWithin_le_nhds) = _
  rw [coe_ofAnalyticAt, Germ.coe_compTendsto, meromorphicGerms.coe_mk, Function.comp_id]

/-- Continuity at the centre makes restriction injective. -/
theorem toMeromorphic_injective (a : 𝕜) : Function.Injective (toMeromorphic a) := by
  intro x y
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt x
  obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt y
  rw [toMeromorphic_ofAnalyticAt, toMeromorphic_ofAnalyticAt, meromorphicGerms.mk_eq_mk_iff,
    ofAnalyticAt_eq_ofAnalyticAt_iff, hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hg.continuousAt]
  exact id

/-- Meromorphic germs of nonnegative order are exactly the analytic germs. -/
theorem mem_range_toMeromorphic_iff (y : meromorphicGerms 𝕜 a) :
    y ∈ (toMeromorphic a).range ↔ 0 ≤ meromorphicGerms.order y := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt x
    rw [toMeromorphic_ofAnalyticAt, meromorphicGerms.order_mk]
    exact hf.meromorphicOrderAt_nonneg
  · obtain ⟨f, hf, rfl⟩ := meromorphicGerms.exists_mk y
    rw [meromorphicGerms.order_mk, hf.meromorphicOrderAt_nonneg_iff]
    rintro ⟨g, hg, he⟩
    refine ⟨ofAnalyticAt g hg, ?_⟩
    rw [toMeromorphic_ofAnalyticAt, meromorphicGerms.mk_eq_mk_iff]
    exact he.symm

/-- Restriction preserves the centred coordinate. -/
theorem toMeromorphic_coordinate (a : 𝕜) :
    toMeromorphic a (coordinate a) = meromorphicGerms.coordinate a := by
  rw [coordinate_eq_ofAnalyticAt, toMeromorphic_ofAnalyticAt, meromorphicGerms.coordinate_eq_mk]

/-- Analytic germs act on meromorphic germs by restriction. -/
instance (a : 𝕜) : Algebra (analyticGerms 𝕜 a) (meromorphicGerms 𝕜 a) :=
  (toMeromorphic a).toAlgebra

/-- Every meromorphic germ becomes analytic after multiplication by a coordinate power. -/
instance (a : 𝕜) : IsLocalization.Away (coordinate a) (meromorphicGerms 𝕜 a) := by
  refine IsLocalization.Away.mk _ ?_
    (fun y ↦ ?_) (fun x z he ↦ ⟨0, by rw [toMeromorphic_injective a he]⟩)
  · rw [RingHom.algebraMap_toAlgebra, toMeromorphic_coordinate, isUnit_iff_ne_zero]
    exact meromorphicGerms.coordinate_ne_zero a
  obtain ⟨f, hf, rfl⟩ := meromorphicGerms.exists_mk y
  obtain ⟨n, hn⟩ :=
    (show ∃ n : ℕ, AnalyticAt 𝕜 (fun z ↦ (z - a) ^ n • f z) a from hf)
  refine ⟨n, ofAnalyticAt _ hn, ?_⟩
  rw [mul_comm]
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_pow, RingHom.algebraMap_toAlgebra,
    toMeromorphic_coordinate, meromorphicGerms.coe_coordinate, meromorphicGerms.coe_mk,
    toMeromorphic_ofAnalyticAt, ← Germ.coe_pow]
  rfl

/-- The meromorphic germ field is the fraction field of the analytic germ ring. -/
instance (a : 𝕜) : IsFractionRing (analyticGerms 𝕜 a) (meromorphicGerms 𝕜 a) := by
  apply IsLocalization.of_le (Submonoid.powers (coordinate a))
  · exact Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (coordinate_ne_zero a))
  · intro x hx
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (toMeromorphic_injective a)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hx))

/-- Each filtered piece has a unique analytic coefficient after removing the indicated power. -/
theorem mem_orderGE_iff_existsUnique (y : meromorphicGerms 𝕜 a) (n : ℤ) :
    y ∈ meromorphicGerms.orderGE a n ↔
      ∃! x : analyticGerms 𝕜 a, meromorphicGerms.coordinate a ^ n * toMeromorphic a x = y := by
  have he : y ∈ meromorphicGerms.orderGE a n ↔
      meromorphicGerms.coordinate a ^ (-n) * y ∈ (toMeromorphic a).range := by
    rw [← meromorphicGerms.coordinate_zpow_mul_mem_orderGE_iff y (-n) n, neg_add_cancel,
      meromorphicGerms.mem_orderGE, mem_range_toMeromorphic_iff, WithTop.coe_zero]
  have hu := zpow_ne_zero n (meromorphicGerms.coordinate_ne_zero a)
  rw [he, zpow_neg]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, fun z hz ↦ toMeromorphic_injective a ?_⟩
    · dsimp only
      rw [hx, mul_inv_cancel_left₀ hu]
    · rw [hx, ← hz, inv_mul_cancel_left₀ hu]
  · rintro ⟨x, hx,_⟩
    exact ⟨x, by rw [← hx, inv_mul_cancel_left₀ hu]⟩

/-- Divisibility in the analytic germ ring is detected by the meromorphic order filtration. -/
theorem coordinate_pow_dvd_iff (x : analyticGerms 𝕜 a) (n : ℕ) :
    coordinate a ^ n ∣ x ↔ toMeromorphic a x ∈ meromorphicGerms.orderGE a n := by
  rw [mem_orderGE_iff_existsUnique, zpow_natCast]
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, toMeromorphic_coordinate]
    exact ⟨y, rfl, fun z hz ↦ toMeromorphic_injective a
      (mul_left_cancel₀ (pow_ne_zero _ (meromorphicGerms.coordinate_ne_zero a)) hz)⟩
  · rintro ⟨y, hy,_⟩
    refine ⟨y, toMeromorphic_injective a ?_⟩
    rw [map_mul, map_pow, toMeromorphic_coordinate, hy]

end TauCeti.analyticGerms
