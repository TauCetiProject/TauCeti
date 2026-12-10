/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Cluster.Seed.Word

/-!
# Cluster seeds in their generated skew field

A seed in a division ring has a canonical realization in the skew fraction ring
of its chart torus. The canonical seed has the same exchange data and its chart
maps to the original chart under the Ore lift. Each admitted mutation, and hence
every finite path, has a unique lift to this fraction model. The chart algebras
of the lifted seeds map onto the given chart algebras with the same frozen inverses.

See Berenstein–Zelevinsky, *Quantum cluster algebras*, §§4.3–4.4, for toric
frames in the skew field of a based quantum torus.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.Seed

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [IsDomain R]
  [Fintype I] [DecidableEq I] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Realize a seed with its original exchange data in the skew fraction ring of its chart
torus, using the canonical fraction chart. -/
noncomputable def toOreLocalization (s : Seed c row u D) :
    Seed c row u (OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
      (QuantumTorus R (I →₀ ℤ) u s.form)) where
  state := s.state
  isNormalized := s.isNormalized
  form := s.form
  isAlt := s.isAlt
  weights := s.weights
  compatibility := s.compatibility
  chart := BasedChart.oreLocalization u s.form

/-- The fraction realization retains the normalized exchange data. -/
@[simp]
theorem toOreLocalization_state (s : Seed c row u D) :
    s.toOreLocalization.state = s.state := (rfl)

/-- The fraction realization retains the alternating form on exponents. -/
@[simp]
theorem toOreLocalization_form (s : Seed c row u D) :
    s.toOreLocalization.form = s.form := (rfl)

/-- The fraction realization retains the compatibility weights. -/
@[simp]
theorem toOreLocalization_weights (s : Seed c row u D) :
    s.toOreLocalization.weights = s.weights := (rfl)

/-- The monomials of the fraction realization are the images of the torus monomials. -/
@[simp]
theorem val_toOreLocalization_monomial (s : Seed c row u D) (a : I →₀ ℤ) :
    (s.toOreLocalization.chart.monomial a :
      OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
        (QuantumTorus R (I →₀ ℤ) u s.form)) =
      numeratorHom (QuantumTorus.monomial u s.form a) := by
  simp [toOreLocalization]

/-- The canonical fraction realization maps back to the original seed. -/
@[simp]
theorem map_toOreLocalization (s : Seed c row u D) :
    s.toOreLocalization.map s.chart.liftOreLocalization (RingHom.injective _) = s := by
  refine Seed.ext (by simp) (by simp) fun a ↦ Units.ext ?_
  simp [Seed.map_monomial]

variable {s t : Seed c row u D} {k : K}

/-- An admitted mutation lifts to the skew fraction ring of the source torus. -/
theorem IsMutation.exists_toOreLocalization [DecidableEq K] (h : s.IsMutation k t) :
    ∃ v, v.map s.chart.liftOreLocalization (RingHom.injective _) = t ∧
      s.toOreLocalization.IsMutation k v := by
  have hm : (s.toOreLocalization.map s.chart.liftOreLocalization (RingHom.injective _)).IsMutation
      k t := by simpa only [map_toOreLocalization] using h
  exact hm.exists_of_map_of_isLocalHom

/-- A reachable seed uniquely lifts to the fraction model of the initial chart.
Its chart algebra maps onto the original chart algebra for every choice of frozen inverses. -/
theorem Reachable.existsUnique_toOreLocalization [DecidableEq K] (h : s.Reachable t) :
    ∃! v, (∀ S, (v.chartAlgebra S).map s.chart.liftOreLocalization = t.chartAlgebra S) ∧
      v.map s.chart.liftOreLocalization (RingHom.injective _) = t ∧
      s.toOreLocalization.Reachable v := by
  have hm : (s.toOreLocalization.map s.chart.liftOreLocalization
      (RingHom.injective _)).Reachable t := by
    simpa only [map_toOreLocalization] using h
  obtain ⟨v, hv, hpath⟩ :=
    (reachable_map_iff s.chart.liftOreLocalization (RingHom.injective _)).mp hm
  refine ⟨v, ⟨fun S ↦ ?_, hv, hpath⟩, fun w hw ↦ ?_⟩
  · rw [← v.chartAlgebra_map S s.chart.liftOreLocalization (RingHom.injective _), hv]
  · exact map_injective s.chart.liftOreLocalization (RingHom.injective _) (hw.2.1.trans hv.symm)

/-- The monomial of a lifted seed evaluates to the corresponding monomial of its image. -/
theorem liftOreLocalization_monomial_of_map_eq {v : Seed c row u
    (OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
      (QuantumTorus R (I →₀ ℤ) u s.form))}
    (hv : v.map s.chart.liftOreLocalization (RingHom.injective _) = t) (a : I →₀ ℤ) :
    s.chart.liftOreLocalization (v.chart.monomial a) = (t.chart.monomial a : D) := by
  simpa only [Seed.map_monomial, Units.coe_map, MonoidHom.coe_ofClass, AlgHom.coe_toRingHom] using
    congrArg (fun w : Seed c row u D ↦ (w.chart.monomial a : D)) hv

/-- Every normalized monomial of a reachable seed lies in the generated skew field
`s.chart.liftOreLocalization.range`. -/
theorem Reachable.monomial_mem_liftOreLocalization_range [DecidableEq K] {s t : Seed c row u D}
    (h : s.Reachable t) (a : I →₀ ℤ) :
    (t.chart.monomial a : D) ∈ s.chart.liftOreLocalization.range := by
  obtain ⟨v, ⟨_, hv, _⟩, _⟩ := h.existsUnique_toOreLocalization
  have hmv := liftOreLocalization_monomial_of_map_eq hv a
  exact ⟨v.chart.monomial a, hmv⟩

/-- Every cluster algebra `s.clusterAlgebra S` in a division ring `D` lies in the generated skew
field `s.chart.liftOreLocalization.range`. -/
theorem clusterAlgebra_le_liftOreLocalization_range [DecidableEq K] (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chart.liftOreLocalization.range := by
  refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j _ ↦ ?_⟩
  · exact ht.monomial_mem_liftOreLocalization_range (Finsupp.single (row k) 1)
  · exact (Reachable.refl s).monomial_mem_liftOreLocalization_range (Finsupp.single j.val 1)
  · rw [s.chart.monomial_inv s.isAlt]
    exact (Reachable.refl s).monomial_mem_liftOreLocalization_range (-Finsupp.single j.val 1)

end TauCeti.Seed
