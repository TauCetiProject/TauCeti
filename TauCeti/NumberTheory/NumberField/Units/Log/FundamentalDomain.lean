/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.NumberTheory.NumberField.Units.Log.FiniteIndex

/-!
# Lebesgue measure on the logarithmic space and fundamental domains for unit groups

Let `K` be a number field and `Γ` a subgroup of finite index in the units of `𝓞 K`. Its image
`log Γ` under the logarithmic embedding acts on `logSpace K = ℝ^{w ≠ w₀}` by translations. By
Dirichlet's unit theorem `log Γ` is a full lattice, so this action has a bounded measurable
fundamental domain, a model of the torus `logSpace K / log Γ`. Here `log Γ` is the quotient of `Γ`
by its roots of unity, which act trivially, so this is not a fundamental domain for `Γ` itself
unless `Γ` contains no root of unity except `1`. In the multiplicative coordinates
`r_w = exp(y_w)` the torus is the quotient by `Γ` of `{∏_w r_w = 1}`, with measure
`∏_{w ≠ w₀} dr_w / r_w`.

## Main results

* `Subgroup.exists_isAddFundamentalDomain_map_logEmbedding`: for a unit group `Γ` of finite
  index, translation by `log Γ` has a bounded measurable fundamental domain in the logarithmic
  space.
* `Equiv.exists_measurePreserving_logSpaceExtend_eq_snoc`: a listing
  `e : Fin (n + 1) ≃ InfinitePlace K` of the infinite places that ends with `w₀` identifies `ℝⁿ`
  with `logSpace K` as measure spaces, and the extension of `y` to `w₀` with
  `Fin.snoc y (-∑ⱼ yⱼ)`.
-/

public section

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  TauCeti TauCeti.NumberField.Units

open scoped Classical in
/-- **Fundamental domains for logarithms of units.** Let `Γ` be a subgroup of finite index in the
units of a number field. The translation action of its image `log Γ` under the logarithmic embedding
on the logarithmic space has a bounded measurable fundamental domain. -/
theorem Subgroup.exists_isAddFundamentalDomain_map_logEmbedding {K : Type*}
    [Field K] [NumberField K] (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    ∃ F : Set (logSpace K), MeasurableSet F ∧ Bornology.IsBounded F ∧
      IsAddFundamentalDomain (Γ.toAddSubgroup.map (logEmbedding K)) F volume := by
  -- The logarithms of `Γ` are the lattice `Γ.unitLogLattice`, read in the coordinates `w ≠ w₀`.
  let c := (unitLogCoordinates K).symm.toContinuousLinearEquiv
  let L : Submodule ℤ (logSpace K) := ZLattice.comap ℝ Γ.unitLogLattice c.toLinearMap
  have hL : Γ.toAddSubgroup.map (logEmbedding K) = L.toAddSubgroup := by
    ext y
    refine Iff.trans ?_ (Γ.mem_unitLogLattice (x := (unitLogCoordinates K).symm y)).symm
    simp only [LinearEquiv.eq_symm_apply, unitLogCoordinates_embedding]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨u.toMul, hu, hy⟩, fun ⟨u, hu, hy⟩ ↦ ⟨.ofMul u, hu, hy⟩⟩
  rw [hL]
  let b := Module.Free.chooseBasis ℤ L
  exact ⟨_, ZSpan.fundamentalDomain_measurableSet _, ZSpan.fundamentalDomain_isBounded _,
    ZLattice.isAddFundamentalDomain b volume⟩

open scoped Classical in
/-- Let `e` list the infinite places of `K` with the distinguished place `w₀` last. Relabelling the
coordinates by `e` identifies `ℝⁿ` with the logarithmic space, preserving Lebesgue measure, and the
extension of `y` to `w₀` by minus the sum of its coordinates becomes `Fin.snoc y (-∑ⱼ yⱼ)`. -/
theorem Equiv.exists_measurePreserving_logSpaceExtend_eq_snoc {K : Type*}
    [Field K] [NumberField K] {n : ℕ} (e : Fin (n + 1) ≃ InfinitePlace K)
    (he : e (Fin.last n) = w₀) :
    ∃ φ : (Fin n → ℝ) ≃ᵐ logSpace K, MeasurePreserving φ volume volume ∧
      ∀ y i, logSpaceExtend K (φ y) (e i) = Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i := by
  have hne (i : Fin (n + 1)) : i ≠ Fin.last n ↔ e i ≠ w₀ := by rw [← he, e.injective.ne_iff]
  let e' : Fin n ≃ {w : InfinitePlace K // w ≠ w₀} :=
    (finSuccAboveEquiv (Fin.last n)).trans (e.subtypeEquiv hne)
  have he' (j : Fin n) : (e' j).val = e j.castSucc := by
    simp [e', TauCeti.finSuccAboveEquiv_last_apply]
  have hφ (y : Fin n → ℝ) (j : Fin n) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e' y (e' j) = y j :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e' y j
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e',
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e', fun y i ↦ ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [he, logSpaceExtend_apply_w₀, Fin.snoc_last, ← e'.sum_comp]
    simp only [hφ]
  | cast j =>
    rw [Fin.snoc_castSucc, ← he', logSpaceExtend_apply_val, hφ]
