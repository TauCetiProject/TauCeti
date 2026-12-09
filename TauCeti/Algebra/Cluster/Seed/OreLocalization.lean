/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra

import TauCeti.Algebra.Cluster.Seed.Word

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

open nonZeroDivisors OreLocalization Relation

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

variable [DecidableEq K] {s t : Seed c row u D} {k : K}

/-- An admitted mutation lifts to the skew fraction ring of the source torus. -/
theorem IsMutation.exists_toOreLocalization (h : s.IsMutation k t) :
    ∃ v, v.map s.chart.liftOreLocalization (RingHom.injective _) = t ∧
      s.toOreLocalization.IsMutation k v := by
  have hm : (s.toOreLocalization.map s.chart.liftOreLocalization (RingHom.injective _)).IsMutation
      k t := by simpa only [map_toOreLocalization] using h
  exact hm.exists_of_map_of_isLocalHom

/-- A reachable seed uniquely lifts to the fraction model of the initial chart.
Its chart algebra maps onto the original chart algebra for every choice of frozen inverses. -/
theorem existsUnique_toOreLocalization_of_reflTransGen
    (h : ReflTransGen (fun a b : Seed c row u D ↦ ∃ j, a.IsMutation j b) s t) :
    ∃! v, (∀ S, (v.chartAlgebra S).map s.chart.liftOreLocalization = t.chartAlgebra S) ∧
      v.map s.chart.liftOreLocalization (RingHom.injective _) = t ∧
      ReflTransGen (fun a b ↦ ∃ j, a.IsMutation j b) s.toOreLocalization v := by
  have hD : (fun a b : Seed c row u D ↦ ∃ j, a.IsMutation j b) = Step := by
    ext a b
    exact step_iff.symm
  have hO : (fun a b : Seed c row u (OreLocalization (QuantumTorus R (I →₀ ℤ) u s.form)⁰
      (QuantumTorus R (I →₀ ℤ) u s.form)) ↦ ∃ j, a.IsMutation j b) = Step := by
    ext a b
    exact step_iff.symm
  have hm : (s.toOreLocalization.map s.chart.liftOreLocalization
      (RingHom.injective _)).Reachable t := by
    rw [map_toOreLocalization, reachable_def, ← hD]
    exact h
  obtain ⟨v, hv, hpath⟩ :=
    (reachable_map_iff s.chart.liftOreLocalization (RingHom.injective _)).mp hm
  refine ⟨v, ⟨fun S ↦ ?_, hv, by rwa [hO, ← reachable_def]⟩, fun w hw ↦ ?_⟩
  · rw [← v.chartAlgebra_map S s.chart.liftOreLocalization (RingHom.injective _), hv]
  · exact map_injective s.chart.liftOreLocalization (RingHom.injective _) (hw.2.1.trans hv.symm)

end TauCeti.Seed
