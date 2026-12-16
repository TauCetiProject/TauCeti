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
import TauCeti.RingTheory.Norm.Embeddings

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
  have ht (x : K) :
      algebraMap ℚ_[p] E (Algebra.trace ℚ_[p] K x) = ∑ σ : K →ₐ[ℚ_[p]] E, σ x := by
    apply E.val.injective
    -- Display the inclusion as an algebra homomorphism so that it commutes with scalars.
    change E.val (algebraMap ℚ_[p] E (Algebra.trace ℚ_[p] K x)) =
      E.val (∑ σ : K →ₐ[ℚ_[p]] E, σ x)
    rw [AlgHom.commutes, trace_eq_sum_embeddings, map_sum]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have he := (MonoidHom.hasLogDeriv_algebraicCharacter
    (fun _ : K →ₐ[ℚ_[p]] E ↦ (1 : ℤ))).eventually_log_eq
  refine ⟨continuous_normUnits ℚ_[p] K, ?_⟩
  filter_upwards [he, unitFiltration_mem_nhds_one 1] with u hu hu'
  apply (algebraMap ℚ_[p] E).injective
  have hlog := (Algebra.ofId ℚ_[p] E).map_log_of_mem_unitFiltration_one
    (normUnits_mem_unitFiltration_one (K := ℚ_[p]) hu')
  have hN : (algebraicCharacter ℚ_[p] K E (fun _ ↦ (1 : ℤ)) u : E) =
      algebraMap ℚ_[p] E (Algebra.normUnits ℚ_[p] u : ℚ_[p]) := by
    rw [coe_algebraicCharacter_apply, TauCeti.Algebra.coe_normUnits,
      Algebra.algebraMap_norm_eq_prod_algHom_of_card_eq hE]
    simp only [zpow_one]
  rw [ht]
  simp only [hN, Int.cast_one, one_smul, LinearMap.sum_apply, AlgHom.toLinearMap_apply] at hu
  exact hlog.trans hu

/-- A continuous character on `Kˣ` has logarithmic derivative `k` times the trace exactly when
it agrees with the `k`-th power of the norm on an open subgroup of the units. -/
theorem ContinuousMonoidHom.logDeriv_eq_zsmul_trace_iff (δ : Kˣ →ₜ* ℚ_[p]ˣ) (k : ℤ) :
    δ.toMonoidHom.logDeriv p = k • Algebra.trace ℚ_[p] K ↔
      ∃ U : OpenSubgroup (unitFiltration K 0),
        ∀ u ∈ U, δ u.val = Algebra.normUnits ℚ_[p] u.val ^ k := by
  have hn := (MonoidHom.hasLogDeriv_normUnits p K).zpow k
  rw [← hn.logDeriv_eq, MonoidHom.logDeriv_eq_logDeriv_iff δ.continuous hn.continuous]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := (hasBasis_nhds_one_unitFiltration (K := K)).mem_iff.mp h
    let U := (unitFiltration K i).comap (unitFiltration K 0).subtype
    have ho : IsOpen (U : Set (unitFiltration K 0)) :=
      (isOpen_unitFiltration i).preimage continuous_subtypeVal
    exact ⟨⟨U, ho⟩, fun _ hu ↦ hi hu⟩
  · rintro ⟨U, hU⟩
    have ho : IsOpen (Subtype.val '' (U : Set (unitFiltration K 0))) :=
      (isOpen_unitFiltration 0).isOpenMap_subtypeVal _ U.isOpen
    have h1 : (1 : Kˣ) ∈ Subtype.val '' (U : Set (unitFiltration K 0)) := ⟨1, U.one_mem, rfl⟩
    filter_upwards [ho.mem_nhds h1] with u hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact hU x hx
