/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Local `Lᵖ` bounds on `Δ \ G` of polynomial growth

Let `G` be a unimodular locally compact group with a height `H`, and `Δ` a closed subgroup with a
right Haar measure `ν`. A function `u` in `Lᵖ(Δ \ G)` pulls back to a function on `G` which is in
`Lᵖ` on every compact set `S`, and on a translate `g S`. How large its `Lᵖ` norm on `g S` can be
depends on how often `g S` covers its image in `Δ \ G`, that is, on the volume of the set of
`δ ∈ Δ` for which `δ g S` meets `g S`. These are `δ ∈ Δ ∩ g K g⁻¹` with `K = S S⁻¹`. This file
shows that if the volume of `Δ ∩ g K g⁻¹` is bounded by a power of `H g`, then so is the norm of the
pullback on `g S` (`TauCeti.GroupHeight.exists_forall_eLpNorm_comp_mk_mul_le`).

The hypothesis on the volume holds if some negative power of `H` is integrable on `Δ`
(`TauCeti.GroupHeight.HasIntegrableInvPow.exists_forall_measure_conj_mem_le`), and for certain
products `Δ = Γ A` with a central subgroup `A`
(`TauCeti.GroupHeight.exists_forall_measure_conj_mem_le_of_eq_sup`).

## Main results

* `TauCeti.GroupHeight.exists_forall_eLpNorm_comp_mk_mul_le`: the `Lᵖ` norm over a compact set of a
  left translate by `g⁻¹` of the pullback of `u` is at most a power of `H g` times the `Lᵖ` norm
  of `u`.

## References

* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995), I.2.
-/

public section

open MeasureTheory Measure MulAction Set
open scoped ENNReal NNReal Pointwise

namespace TauCeti.GroupHeight

variable {G : Type*} [Group G] [TopologicalSpace G] {H : GroupHeight G}

/-- **Local `Lᵖ` bounds on `Δ \ G` of polynomial growth.** Let `μ` be a Haar measure on `G` that is
also right invariant, `ν` a right Haar measure on the closed subgroup `Δ`, and `ρ` a nonzero right
invariant measure on `Δ \ G`, finite on compact sets. Suppose that for every compact set `K` the
volume of `Δ ∩ g K g⁻¹` is bounded by a power of the height of `g`. Then, for a compact set `S`, the
`Lᵖ` norm of `x ↦ u (g x)` over `S` is at most the `Lᵖ` norm of `u` times a power of the height of
`g`, which does not depend on `u`. -/
theorem exists_forall_eLpNorm_comp_mk_mul_le [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Δ : Subgroup G)
    [IsClosed (Δ : Set G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure Δ) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (ρ : Measure (orbitRel.Quotient Δ G)) [IsFiniteMeasureOnCompacts ρ] [NeZero ρ]
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Δ G) ρ]
    (hν : ∀ K : Set G, IsCompact K → ∃ (C : ℝ) (N : ℕ), ∀ g : G,
      ν {δ : Δ | g⁻¹ * δ * g ∈ K} ≤ ENNReal.ofReal (C * H g ^ N))
    (p : ℝ≥0∞) {S : Set G} (hS : IsCompact S) (E : Type*) [TopologicalSpace E]
    [ContinuousENorm E] :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (u : orbitRel.Quotient Δ G → E) (g : G),
      eLpNorm (fun x ↦ u (Quotient.mk (orbitRel Δ G) (g * x))) p (μ.restrict S) ≤
        ENNReal.ofReal (C * H g ^ N) * eLpNorm u p ρ := by
  obtain ⟨a, ha⟩ := Δ.exists_forall_map_mk_restrict_le_smul μ ρ ν
  obtain ⟨C, N, hC⟩ := hν (S * S⁻¹) (hS.mul hS.inv)
  set r : ℝ := (1 / p).toReal
  refine ⟨max (a * C) 1 ^ ⌈r⌉₊, N * ⌈r⌉₊, by positivity, fun u g ↦ ?_⟩
  have hgS : IsCompact ((g * ·) '' S) := hS.image (continuous_const_mul g)
  have hle : a * ν {h : Δ | ((h • ·) '' ((g * ·) '' S) ∩ (g * ·) '' S).Nonempty} ≤
      ENNReal.ofReal (max (a * C) 1 * H g ^ N) := by
    calc a * ν {h : Δ | ((h • ·) '' ((g * ·) '' S) ∩ (g * ·) '' S).Nonempty}
        ≤ a * ν {δ : Δ | g⁻¹ * δ * g ∈ S * S⁻¹} := by
          refine mul_le_mul_right (measure_mono ?_) _
          rintro δ ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, t, ht, hst⟩
          refine ⟨t, ht, s⁻¹, Set.inv_mem_inv.2 hs, ?_⟩
          simp only [Subgroup.smul_def, smul_eq_mul] at hst
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, ← hst, inv_mul_cancel_left]
      _ ≤ a * ENNReal.ofReal (C * H g ^ N) := by gcongr; exact hC g
      _ ≤ _ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul a.coe_nonneg, ← mul_assoc]
          have := pow_nonneg (H.nonneg g) N
          gcongr
          exact le_max_left _ _
  have h1 : 1 ≤ max (a * C) 1 * H g ^ N :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (H.one_le g))
  calc eLpNorm (fun x ↦ u (Quotient.mk (orbitRel Δ G) (g * x))) p (μ.restrict S)
      ≤ eLpNorm (fun x ↦ u (Quotient.mk (orbitRel Δ G) x)) p (μ.restrict ((g * ·) '' S)) :=
        (measurePreserving_mul_left μ g).eLpNorm_comp_restrict_le_of_mapsTo hgS.measurableSet
          (mapsTo_image _ _) (fun x ↦ u (Quotient.mk (orbitRel Δ G) x)) p
    _ ≤ ENNReal.ofReal (max (a * C) 1 * H g ^ N) ^ r * eLpNorm u p ρ :=
        (eLpNorm_comp_le_of_map_le_smul measurable_quotient_mk''.aemeasurable
          (ha _ hgS.measurableSet) p).trans <| by gcongr
    _ ≤ ENNReal.ofReal (max (a * C) 1 * H g ^ N) ^ (⌈r⌉₊ : ℝ) * eLpNorm u p ρ := by
        gcongr
        · exact ENNReal.one_le_ofReal.2 h1
        · exact Nat.le_ceil r
    _ = _ := by
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← pow_mul]

end TauCeti.GroupHeight
