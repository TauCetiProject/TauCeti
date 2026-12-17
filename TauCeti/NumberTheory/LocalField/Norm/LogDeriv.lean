/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.CharacterWeight
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.RingTheory.Trace.NormalClosure
import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# The logarithmic derivative of the norm

For a finite extension `K / ℚ_p`, the logarithmic derivative of the norm on `Kˣ` is the
field trace. A continuous `ℚ_pˣ`-valued character therefore agrees with the `k`-th power
of the norm on an open subgroup of the units precisely when its logarithmic derivative
is `k` times the trace. This gives a criterion over the ground field without choosing a
coefficient field containing all embeddings of `K`.

The proof uses `MonoidHom.hasLogDeriv_algebraicCharacter` in a normal closure, where
the norm becomes a product of embeddings, and `MonoidHom.logDeriv_eq_logDeriv_iff`
to compare continuous characters near `1`.
-/

public section

open Filter Topology TauCeti IntermediateField NormedSpace

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]

variable (p K) in
/-- The field trace is the logarithmic derivative of the norm on `Kˣ`. -/
theorem MonoidHom.hasLogDeriv_normUnits :
    (Algebra.normUnits ℚ_[p] : Kˣ →* ℚ_[p]ˣ).HasLogDeriv (Algebra.trace ℚ_[p] K) := by
  classical
  let E := normalClosure ℚ_[p] K (AlgebraicClosure ℚ_[p])
  let : Algebra ℚ_[p] E := inferInstance
  have : Module.Finite ℚ_[p] E :=
    normalClosure.is_finiteDimensional ℚ_[p] K (AlgebraicClosure ℚ_[p])
  let : ValuativeRel E := algebraicExtensionValuativeRel ℚ_[p] E
  let : TopologicalSpace E := algebraicExtensionNormedFieldTopology ℚ_[p] E
  have : IsNonarchimedeanLocalField E := finiteExtension_isNonarchimedeanLocalField ℚ_[p] E
  have : ValuativeExtension ℚ_[p] E := algebraicExtension_valuativeExtension ℚ_[p] E
  let e := normalClosure.algHomEquiv ℚ_[p] K (AlgebraicClosure ℚ_[p])
  have hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K :=
    (Fintype.card_congr e).trans (AlgHom.card _ _ _)
  have ht := normalClosure.algebraMap_trace_eq_sum ℚ_[p] K (AlgebraicClosure ℚ_[p])
  have he := (MonoidHom.hasLogDeriv_algebraicCharacter
    (fun _ : K →ₐ[ℚ_[p]] E ↦ (1 : ℤ))).eventually_log_eq
  refine ⟨continuous_normUnits ℚ_[p] K, ?_⟩
  filter_upwards [he, unitFiltration_mem_nhds_one 1] with u hu hu'
  apply (algebraMap ℚ_[p] E).injective
  have hlog := (Algebra.ofId ℚ_[p] E).map_log_of_mem_unitFiltration_one
    (normUnits_mem_unitFiltration_one (K := ℚ_[p]) hu')
  have hN : (algebraicCharacter ℚ_[p] K E (fun _ ↦ (1 : ℤ)) u : E) =
      algebraMap ℚ_[p] E (Algebra.normUnits ℚ_[p] u : ℚ_[p]) :=
    congrArg (fun f : Kˣ →* Eˣ ↦ (f u : E)) (algebraicCharacter_one hE)
  rw [ht]
  simp only [hN, Int.cast_one, one_smul, LinearMap.sum_apply, AlgHom.toLinearMap_apply] at hu
  exact hlog.trans hu

variable (p K) in
/-- The logarithmic derivative of the norm on units is the field trace. -/
@[simp]
theorem MonoidHom.logDeriv_normUnits :
    (Algebra.normUnits ℚ_[p] : Kˣ →* ℚ_[p]ˣ).logDeriv p = Algebra.trace ℚ_[p] K :=
  (MonoidHom.hasLogDeriv_normUnits p K).logDeriv_eq

/-- A continuous character on `Kˣ` has logarithmic derivative `k` times the trace exactly when
it agrees with the `k`-th power of the norm on an open subgroup of the units. -/
theorem ContinuousMonoidHom.logDeriv_eq_zsmul_trace_iff (δ : Kˣ →ₜ* ℚ_[p]ˣ) (k : ℤ) :
    δ.toMonoidHom.logDeriv p = k • Algebra.trace ℚ_[p] K ↔
      ∃ U : OpenSubgroup (unitFiltration K 0),
        ∀ u ∈ U, δ u.val = Algebra.normUnits ℚ_[p] u.val ^ k := by
  have hn := (MonoidHom.hasLogDeriv_normUnits p K).zpow k
  rw [← hn.logDeriv_eq, MonoidHom.logDeriv_eq_logDeriv_iff δ.continuous hn.continuous]
  have hb := NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup (unitFiltration K 0)
  rw [← map_nhds_subtypeVal_eq_nhds (unitFiltration K 0).one_mem
    (unitFiltration_mem_nhds_one 0), Filter.eventually_map]
  -- The subtype point given by the neighbourhood map is the identity of the unit subgroup.
  simp only [MonoidHom.zpow_apply]
  change (∀ᶠ u in 𝓝 (1 : unitFiltration K 0), δ u.val = Algebra.normUnits ℚ_[p] u.val ^ k) ↔ _
  rw [hb.eventually_iff]
  simp only [true_and]
  -- The basis states subgroup membership with an implicit element.
  exact exists_congr fun _ ↦ ⟨fun h _ hu ↦ h hu, fun h u hu ↦ h u hu⟩
