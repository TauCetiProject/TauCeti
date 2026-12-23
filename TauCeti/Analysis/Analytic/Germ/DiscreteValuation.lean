/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Germ
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The discrete valuation ring of analytic germs in one variable

Over any nontrivially normed field, the coordinate centred at a point is a uniformizer
of the analytic germ ring there. Its normalized valuation is the order of vanishing.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.analyticGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- The analytic germ of the centred coordinate. -/
def coordinate (a : 𝕜) : analyticGerms 𝕜 a :=
  ofAnalyticAt (fun z ↦ z - a) (analyticAt_id.sub analyticAt_const)

/-- The centred coordinate is represented by subtraction of the centre. -/
theorem coordinate_eq_ofAnalyticAt (a : 𝕜) :
    coordinate a = ofAnalyticAt (fun z ↦ z - a) (analyticAt_id.sub analyticAt_const) := (rfl)

/-- The centred coordinate is a nonzero germ. -/
theorem coordinate_ne_zero (a : 𝕜) : coordinate a ≠ 0 := by
  rw [coordinate, Ne, ofAnalyticAt_eq_zero_iff]
  intro h
  have ht := (analyticOrderAt_eq_top (f := fun z ↦ z - a) (z₀ := a)).mpr h
  rw [analyticOrderAt_id_sub_const_self] at ht
  exact ENat.top_ne_one ht.symm

/-- A germ of finite order is associated to the corresponding power of the coordinate. -/
theorem associated_coordinate_pow {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f a)
    {n : ℕ} (hn : analyticOrderAt f a = n) :
    Associated (coordinate a ^ n) (ofAnalyticAt f hf) := by
  obtain ⟨g, hg, hne, he⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  have hu : IsUnit (ofAnalyticAt g hg) := by
    refine IsUnit.of_mul_eq_one (ofAnalyticAt _ (hg.inv hne)) ?_
    rw [← ofAnalyticAt_mul]
    refine Eq.trans (ofAnalyticAt_eq_ofAnalyticAt_iff.mpr ?_) ofAnalyticAt_one
    filter_upwards [hg.continuousAt.eventually_ne hne] with z hz
    exact mul_inv_cancel₀ hz
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  apply Subtype.ext
  simp only [coordinate, Subring.coe_mul, Subring.coe_pow, coe_ofAnalyticAt, ← Germ.coe_pow]
  exact (Germ.coe_eq (f := (fun z ↦ z - a) ^ n * g) (g := f)).mpr (he.mono fun _ hz ↦ hz.symm)

/-- The centred coordinate vanishes at the centre, so it cannot be a unit. -/
theorem coordinate_not_isUnit (a : 𝕜) : ¬IsUnit (coordinate a) := by
  rintro ⟨u, hu⟩
  have he : coordinate a * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  obtain ⟨g, hg, hg'⟩ := exists_ofAnalyticAt (↑u⁻¹ : analyticGerms 𝕜 a)
  rw [← hg', coordinate, ← ofAnalyticAt_mul] at he
  have he' : ((fun z ↦ z - a) * g) =ᶠ[𝓝 a] fun _ ↦ 1 :=
    ofAnalyticAt_eq_ofAnalyticAt_iff.mp (he.trans ofAnalyticAt_one.symm)
  simpa using he'.self_of_nhds

/-- The centred coordinate is irreducible since its order is one. -/
theorem irreducible_coordinate (a : 𝕜) : Irreducible (coordinate a) := by
  refine ⟨coordinate_not_isUnit a, fun x y he ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt x
  obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt y
  rw [coordinate, ← ofAnalyticAt_mul, ofAnalyticAt_eq_ofAnalyticAt_iff] at he
  have hh := analyticOrderAt_congr he
  rw [analyticOrderAt_id_sub_const_self, analyticOrderAt_mul hf hg] at hh
  have hu {u : 𝕜 → 𝕜} (ha : AnalyticAt 𝕜 u a) (hz : analyticOrderAt u a = 0) :
      IsUnit (ofAnalyticAt u ha) := by
    have H := associated_coordinate_pow ha (n := 0) (by simpa using hz)
    exact H.isUnit (by simp)
  by_cases hx : analyticOrderAt f a = 0
  · exact Or.inl (hu hf hx)
  by_cases hy : analyticOrderAt g a = 0
  · exact Or.inr (hu hg hy)
  have hl := add_le_add (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hx))
    (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hy))
  rw [← hh] at hl
  exact False.elim (by norm_num at hl)

/-- Analytic germs of one variable form a discrete valuation ring. -/
instance (a : 𝕜) : IsDiscreteValuationRing (analyticGerms 𝕜 a) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨_, irreducible_coordinate a, fun {x} hx ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt x
  have h : analyticOrderAt f a ≠ ⊤ := fun he ↦
    hx (ofAnalyticAt_eq_zero_iff.mpr (analyticOrderAt_eq_top.mp he))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  exact ⟨n, associated_coordinate_pow hf hn.symm⟩

/-- The normalized valuation equals the analytic order, including for the zero germ. -/
theorem addVal_ofAnalyticAt {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f a) :
    IsDiscreteValuationRing.addVal (analyticGerms 𝕜 a) (ofAnalyticAt f hf) =
      analyticOrderAt f a := by
  by_cases h : analyticOrderAt f a = ⊤
  · rw [h, IsDiscreteValuationRing.addVal_eq_top_iff, ofAnalyticAt_eq_zero_iff]
    exact analyticOrderAt_eq_top.mp h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨u, hu⟩ := associated_coordinate_pow hf hn.symm
  exact (IsDiscreteValuationRing.addVal_def _ u (irreducible_coordinate a) n
    (hu.symm.trans (mul_comm _ _))).trans hn


end TauCeti.analyticGerms
