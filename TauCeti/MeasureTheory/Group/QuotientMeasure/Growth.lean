/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Topology.Algebra.GroupAction.CommutingAction

/-!
# Local `Lᵖ` bounds on `Δ \ G` of polynomial growth

Let `G` be a unimodular locally compact group with a height `H`, and `Δ` a closed subgroup with a
right Haar measure `ν`. A function `u` in `Lᵖ(Δ \ G)` pulls back to a function on `G` which is in
`Lᵖ` on every compact set `S`, and on a translate `g S`. How large its `Lᵖ` norm on `g S` can be
depends on how often `g S` covers its image in `Δ \ G`, that is, on the volume of the set of
`δ ∈ Δ` for which `δ g S` meets `g S`. These are `δ ∈ Δ ∩ g K g⁻¹` with `K = S S⁻¹`. This file
shows that if the volume of `Δ ∩ g K g⁻¹` is bounded by a power of `H g`, then so is the norm of the
pullback on `g S` (`TauCeti.GroupHeight.exists_forall_eLpNorm_comp_mk_mul_le`).

The hypothesis on the volume holds in two cases.

* Some negative power of `H` is integrable on `Δ`, for instance `Δ` is discrete and the number of
  its elements of height at most `T` is bounded by a power of `T`.
* `Δ = Γ A`, where `Γ` is as in the first case with counting measure, `A` is central, and some
  continuous homomorphism which is trivial on `Γ` restricts to a proper map on `A`.

In the application to automorphic forms `G` is the group of adelic points of a reductive group over
a number field, `Γ` the group of rational points, `A` the identity component of the group of real
points of the largest central torus which is split over `ℚ`, and the homomorphism is given by the
idele norms of the rational characters.

## Main results

* `TauCeti.GroupHeight.HasIntegrableInvPow.exists_forall_measure_conj_mem_le`,
  `TauCeti.GroupHeight.exists_forall_measure_conj_mem_le_of_eq_sup`: the volume of `Δ ∩ g K g⁻¹`
  grows at most polynomially in `H g`, in the two cases.
* `MeasureTheory.MemLp.isLocallyFiniteMeasure_of_unbounded`: a right invariant measure on `Δ \ G`
  for which some unbounded continuous function is in `Lᵖ`, with `p ≠ 0`, is locally finite.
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

/-! ### The volume of `Δ ∩ g K g⁻¹` -/

/-- If a negative power of the height is integrable on a subgroup `Δ`, then the volume of
`Δ ∩ g K g⁻¹`, for a compact set `K`, is bounded by a power of the height of `g`. -/
theorem HasIntegrableInvPow.exists_forall_measure_conj_mem_le {Δ : Subgroup G}
    [MeasurableSpace Δ] [OpensMeasurableSpace Δ] {ν : Measure Δ}
    (hν : (H.comp Δ.subtype Δ.continuous_subtype).HasIntegrableInvPow ν) {K : Set G}
    (hK : IsCompact K) :
    ∃ (C : ℝ) (N : ℕ), ∀ g : G, ν {δ : Δ | g⁻¹ * δ * g ∈ K} ≤ ENNReal.ofReal (C * H g ^ N) := by
  obtain ⟨s, c, hc, h⟩ := hasIntegrableInvPow_iff_exists_measure_le.1 hν
  replace h (T : ℝ) (hT : 1 ≤ T) : ν {δ : Δ | H δ ≤ T} ≤ ENNReal.ofReal (T ^ s) * c := by
    simpa using h T hT
  obtain ⟨B, N, -, hconj⟩ := H.exists_forall_mem_conj_le hK
  refine ⟨max B 1 ^ ⌈s⌉₊ * c.toReal, N * ⌈s⌉₊, fun g ↦ ?_⟩
  have hT : 1 ≤ max B 1 * H g ^ N :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (H.one_le g))
  calc ν {δ : Δ | g⁻¹ * δ * g ∈ K}
      ≤ ν {δ : Δ | H δ ≤ max B 1 * H g ^ N} := by
        refine measure_mono fun δ (hδ : g⁻¹ * δ * g ∈ K) ↦ ?_
        have := hconj _ hδ g
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
        refine this.trans ?_
        gcongr
        · exact pow_nonneg (H.nonneg g) N
        · exact le_max_left _ _
    _ ≤ ENNReal.ofReal ((max B 1 * H g ^ N) ^ s) * c := h _ hT
    _ ≤ ENNReal.ofReal ((max B 1 * H g ^ N) ^ ⌈s⌉₊) * ENNReal.ofReal c.toReal := by
        rw [ENNReal.ofReal_toReal hc, ← Real.rpow_natCast (max B 1 * H g ^ N) ⌈s⌉₊]
        gcongr ENNReal.ofReal ?_ * _
        exact Real.rpow_le_rpow_of_exponent_le hT (Nat.le_ceil s)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul, mul_right_comm]

/-- **The volume of `Δ ∩ g K g⁻¹` for `Δ = Γ A`.** Let `Γ` be a subgroup for which a negative power
of the height is summable, and `A` a central subgroup. Suppose that a continuous homomorphism `π`
which is trivial on `Γ` restricts to a proper map on `A`. Then the volume of `Δ ∩ g K g⁻¹`, for a
compact set `K` and a right Haar measure on `Δ`, is bounded by a power of the height of `g`. -/
theorem exists_forall_measure_conj_mem_le_of_eq_sup [IsTopologicalGroup G] [T2Space G]
    {Δ Γ A : Subgroup G} (hΔ : Δ = Γ ⊔ A) (hΔc : IsClosed (Δ : Set G)) (hA : A ≤ Subgroup.center G)
    {M : Type*} [Group M] [TopologicalSpace M] {π : G →* M} (hπ : Continuous π) (hΓπ : Γ ≤ π.ker)
    (hAπ : IsProperMap fun a : A ↦ π a) [MeasurableSpace Γ] [BorelSpace Γ]
    (hΓ : (H.comp Γ.subtype Γ.continuous_subtype).HasIntegrableInvPow (count : Measure Γ))
    [MeasurableSpace Δ] [BorelSpace Δ] {ν : Measure Δ} [ν.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts ν] {K : Set G} (hK : IsCompact K) :
    ∃ (C : ℝ) (N : ℕ), ∀ g : G, ν {δ : Δ | g⁻¹ * δ * g ∈ K} ≤ ENNReal.ofReal (C * H g ^ N) := by
  -- If `g⁻¹ γ a g ∈ K`, then `π a ∈ π K`, so that `a` lies in a compact set `B`, and hence
  -- `g⁻¹ γ g ∈ K B⁻¹`. For a given `γ` the possible `γ a` have volume at most `ν B`.
  let B : Set G := Subtype.val '' ((fun a : A ↦ π a) ⁻¹' (π '' K))
  have hB : IsCompact B :=
    (hAπ.isCompact_preimage (hK.image hπ)).image continuous_subtypeVal
  have hνB : ν (Subtype.val ⁻¹' B) < ∞ :=
    (hΔc.isClosedEmbedding_subtypeVal.isCompact_preimage hB).measure_lt_top
  obtain ⟨C, N, h⟩ := hΓ.exists_forall_measure_conj_mem_le (hK.mul hB.inv)
  refine ⟨C * (ν (Subtype.val ⁻¹' B)).toReal, N, fun g ↦ ?_⟩
  set F : Set Γ := {γ | g⁻¹ * γ * g ∈ K * B⁻¹}
  have hF : F.Finite := count_apply_lt_top.1 ((h g).trans_lt ENNReal.ofReal_lt_top)
  have hΓΔ (γ : Γ) : (γ : G) ∈ Δ := hΔ ▸ (le_sup_left : Γ ≤ Γ ⊔ A) γ.property
  have hsub : {δ : Δ | g⁻¹ * δ * g ∈ K} ⊆
      ⋃ γ ∈ hF.toFinset, (· * (⟨γ, hΓΔ γ⟩ : Δ)⁻¹) ⁻¹' (Subtype.val ⁻¹' B) := by
    intro δ (hδ : g⁻¹ * δ * g ∈ K)
    have : A.Normal := Subgroup.normal_of_le_center hA
    have hδΔ : (δ : G) ∈ Γ ⊔ A := hΔ.le δ.property
    obtain ⟨γ, hγ, a, ha, hγa⟩ := Subgroup.mem_sup_of_normal_right.1 hδΔ
    have hcomm (x : G) : x * a = a * x := Subgroup.mem_center_iff.1 (hA ha) x
    have hδa : g⁻¹ * δ * g = g⁻¹ * γ * g * a := by
      rw [← hγa, hcomm γ, hcomm (g⁻¹ * γ * g)]
      simp only [← mul_assoc, hcomm g⁻¹]
    have haB : a ∈ B := ⟨⟨a, ha⟩, ⟨_, hδ, by
      simp [hδa, show π γ = 1 from hΓπ hγ]⟩, rfl⟩
    refine mem_iUnion₂.2 ⟨⟨γ, hγ⟩, hF.mem_toFinset.2
      ⟨_, hδ, _, Set.inv_mem_inv.2 haB, by simp [hδa]⟩, ?_⟩
    simpa [← hγa, hcomm γ] using haB
  calc ν {δ : Δ | g⁻¹ * δ * g ∈ K}
      ≤ ∑ γ ∈ hF.toFinset, ν ((· * (⟨γ, hΓΔ γ⟩ : Δ)⁻¹) ⁻¹' (Subtype.val ⁻¹' B)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = count F * ν (Subtype.val ⁻¹' B) := by
        simp only [measure_preimage_mul_right, Finset.sum_const, nsmul_eq_mul,
          count_apply_finite F hF]
    _ ≤ ENNReal.ofReal (C * H g ^ N) * ENNReal.ofReal (ν (Subtype.val ⁻¹' B)).toReal := by
        rw [ENNReal.ofReal_toReal hνB.ne]
        gcongr
        exact h g
    _ = _ := by rw [← ENNReal.ofReal_mul' ENNReal.toReal_nonneg, mul_right_comm]

/-! ### Functions on `Δ \ G` -/

/-- Let `ρ` be a right invariant measure on `Δ \ G`. If there is an unbounded continuous function in
`Lᵖ(Δ \ G)` for some `p ≠ 0`, then `ρ` is locally finite. -/
theorem _root_.MeasureTheory.MemLp.isLocallyFiniteMeasure_of_unbounded [IsTopologicalGroup G]
    {Δ : Subgroup G} [MeasurableSpace G] {ρ : Measure (orbitRel.Quotient Δ G)}
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Δ G) ρ] {E : Type*} [NormedAddCommGroup E]
    {u : orbitRel.Quotient Δ G → E} {p : ℝ≥0∞} (hup : MemLp u p ρ) (hp : p ≠ 0)
    (hu : Continuous u) (hub : ∀ B : ℝ, ∃ q, B < ‖u q‖) : IsLocallyFiniteMeasure ρ := by
  have : IsPretransitive Gᵐᵒᵖ (orbitRel.Quotient Δ G) := ⟨fun q q' ↦ by
    induction q using Quotient.inductionOn with | _ x
    induction q' using Quotient.inductionOn with | _ y
    exact ⟨.op (x⁻¹ * y), by simp [orbitRel.Quotient.smul_mk]⟩⟩
  -- Some set `{B < ‖u‖}` has finite measure. It is open and nonempty.
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ρ {q | B < ‖u q‖} ≠ ∞ := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · have hsup : eLpNormEssSup u ρ ≠ ∞ := by
        simpa only [eLpNorm_exponent_top hup.aestronglyMeasurable] using hup.eLpNorm_ne_top
      refine ⟨(eLpNormEssSup u ρ).toReal, ?_⟩
      have h0 : ρ {q | (eLpNormEssSup u ρ).toReal < ‖u q‖} = 0 := by
        refine measure_mono_null (fun q hq ↦ ?_) (ae_iff.1 (ae_le_eLpNormEssSup (f := u) (μ := ρ)))
        rw [mem_ofPred_eq, not_le, ← ofReal_norm]
        exact (ENNReal.lt_ofReal_iff_toReal_lt hsup).2 hq
      simp [h0]
    · refine ⟨1, ((measure_mono fun q hq ↦ ?_).trans_lt
        (hup.meas_ge_lt_top (ε := 1) hp hp' one_ne_zero)).ne⟩
      exact (show (1 : ℝ) < ‖u q‖ from hq).le
  obtain ⟨q, hq⟩ := hub B
  exact isLocallyFiniteMeasure_of_smulInvariant Gᵐᵒᵖ (isOpen_lt continuous_const hu.norm) ⟨q, hq⟩ hB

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
    (p : ℝ≥0∞) {S : Set G} (hS : IsCompact S) (E : Type*) [NormedAddCommGroup E] :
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
