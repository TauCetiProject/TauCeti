/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Function.EquivariantL2.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup

/-!
# Comparison of `L²(H \ X, ω; ρ)` with `L²` spaces of measures

Let a group `H` act on a measurable space `X`, let `ω` be a unitary character of `H` and `ρ` a
measure on the orbit space `H \ X`. This file compares the inner product space `L²(H \ X, ω; ρ)` of
square integrable functions that transform under `ω` with ordinary `L²` spaces.

* If `ρ` is the image of a measure `m` on `X`, then sending the class of a function to its class
  modulo `m`-null sets is an isometric embedding into `L²(X, m)`. In particular the space is
  separable if `m` is and the functions have values in a separable space.
* For the trivial character the space is `L²(H \ X, ρ)`.
* Multiplying `ρ` by a constant `c` multiplies the inner product and the squared norm by `c`. If
  `c ≠ 0`, it does not change the functions in the space.

## Main definitions

* `TauCeti.EquivariantL2.toLp`: the isometric embedding into `L²(X, m)`.
* `TauCeti.EquivariantL2.equivLp`: the unitary equivalence with `L²(H \ X, ρ)` for the trivial
  character.

## Main results

* `TauCeti.EquivariantL2.separableSpace`: separability, for separable `m` and `E`.
* `TauCeti.isEquivariantL2_smul_measure_iff`,
  `TauCeti.EquivariantL2.norm_sq_toEquivariantL2_smul_measure`: rescaling the measure.
* `TauCeti.IsEquivariantL2.locallyIntegrable`: for a closed subgroup `H` of a second countable
  locally compact Hausdorff group `X` and a nonzero right invariant measure `ρ` that is finite on
  compact sets, functions in the space are locally integrable for every Haar measure on `X`.
-/

public noncomputable section

open MeasureTheory MulAction Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {𝕜 H X E : Type*} [RCLike 𝕜] [Group H] [MulAction H X] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {ω : H →* unitary 𝕜}
  {ρ : Measure (orbitRel.Quotient H X)} {f g : X → E}

namespace EquivariantL2

/-! ### Comparison with `L²` of a measure on `X` -/

section ToLp

variable {m : Measure X} (hm : MeasurePreserving (Quotient.mk (orbitRel H X)) m ρ)

include hm in
/-- A function in the space is square integrable for every measure on `X` with image `ρ`. -/
theorem _root_.TauCeti.IsEquivariantL2.memLp (hf : IsEquivariantL2 ω ρ f) : MemLp f 2 m := by
  refine (memLp_norm_iff hf.stronglyMeasurable.aestronglyMeasurable).1 ?_
  simpa only [Function.comp_def, hf.norm_apply_out_mk] using
    hf.memLp_norm.comp_measurePreserving hm

/-- Let `m` be a measure on `X` whose image in `H \ X` is `ρ`, for instance the measure
`ν.cutoffMeasure μ` when `ρ = ν.quotientMeasure μ`. This is the
isometric embedding of `L²(H \ X, ω; ρ)` into `L²(X, m)` that sends the class of a function to its
class modulo `m`-null sets. -/
def toLp : EquivariantL2 ω ρ E →ₗᵢ[𝕜] Lp E 2 m :=
  liftIsometry (fun _ hf ↦ (hf.memLp hm).toLp) (fun _ _ _ _ ↦ MemLp.toLp_add _ _)
    (fun _ _ _ ↦ MemLp.toLp_const_smul _ _) fun f hf ↦ by
      rw [norm_toEquivariantL2, Lp.norm_toLp, Lp.norm_toLp,
        ← eLpNorm_comp_measurePreserving hf.memLp_norm.aestronglyMeasurable hm]
      simp only [Function.comp_def, hf.norm_apply_out_mk]
      rw [eLpNorm_norm _ hf.stronglyMeasurable.aestronglyMeasurable]

@[simp]
theorem toLp_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) :
    toLp hm hf.toEquivariantL2 = (hf.memLp hm).toLp :=
  liftIsometry_toEquivariantL2 _ _ _ _ hf

include hm in
/-- The space is separable if `ρ` is the image of a separable measure on `X` and the values lie in
a separable space. -/
theorem separableSpace [IsSeparable m] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (EquivariantL2 ω ρ E) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have := (toLp (𝕜 := 𝕜) (ω := ω) (E := E) hm).isometry.isEmbedding.secondCountableTopology
  infer_instance

end ToLp

/-! ### The trivial character -/

section Trivial

/-- A strongly measurable square integrable function on the orbit space, composed with the
projection, is an invariant function in the space for the trivial character. -/
theorem _root_.MeasureTheory.StronglyMeasurable.isEquivariantL2_comp_mk
    {v : orbitRel.Quotient H X → E}
    (hv : StronglyMeasurable v) (hv2 : MemLp v 2 ρ) :
    IsEquivariantL2 (1 : H →* unitary 𝕜) ρ fun x ↦ v (Quotient.mk _ x) where
  stronglyMeasurable := hv.comp_measurable measurable_quotient_mk''
  map_smul h x := by
    rw [one_apply, OneMemClass.coe_one, one_smul]
    exact congrArg v (Quotient.sound (mem_orbit x h))
  memLp_norm := by simpa only [Quotient.out_eq] using hv2.norm

/-- A function in the space for the trivial character is a square integrable function on the orbit
space. -/
theorem _root_.TauCeti.IsEquivariantL2.memLp_out (hf : IsEquivariantL2 (1 : H →* unitary 𝕜) ρ f) :
    MemLp (fun q : orbitRel.Quotient H X ↦ f q.out) 2 ρ :=
  (memLp_norm_iff (hf.stronglyMeasurable.comp_out_of_smul_invariant fun h x ↦ by
    simpa using hf.map_smul h x).aestronglyMeasurable).1 hf.memLp_norm

variable (ρ) in
/-- **The trivial character**: `L²(H \ X, 1; ρ)` is the space `L²(H \ X, ρ; E)`. -/
def equivLp : EquivariantL2 (1 : H →* unitary 𝕜) ρ E ≃ₗᵢ[𝕜] Lp E 2 ρ :=
  .ofSurjective (liftIsometry (fun _ hf ↦ hf.memLp_out.toLp) (fun _ _ _ _ ↦ MemLp.toLp_add _ _)
    (fun _ _ _ ↦ MemLp.toLp_const_smul _ _) fun f hf ↦ by
      rw [norm_toEquivariantL2, Lp.norm_toLp, Lp.norm_toLp,
        eLpNorm_norm _ hf.memLp_out.aestronglyMeasurable]) fun v ↦ by
    have hv := (Lp.memLp v)
    refine ⟨((Lp.stronglyMeasurable v).isEquivariantL2_comp_mk hv).toEquivariantL2, ?_⟩
    simp only [liftIsometry_toEquivariantL2, Quotient.out_eq,
      Lp.toLp_coeFn]

@[simp]
theorem equivLp_toEquivariantL2 (hf : IsEquivariantL2 (1 : H →* unitary 𝕜) ρ f) :
    equivLp (𝕜 := 𝕜) (E := E) ρ hf.toEquivariantL2 = hf.memLp_out.toLp :=
  liftIsometry_toEquivariantL2 _ _ _ _ hf

@[simp]
theorem equivLp_symm_toLp {v : orbitRel.Quotient H X → E} (hv : StronglyMeasurable v)
    (hv2 : MemLp v 2 ρ) :
    (equivLp (𝕜 := 𝕜) (E := E) ρ).symm hv2.toLp =
      (hv.isEquivariantL2_comp_mk hv2).toEquivariantL2 := by
  rw [LinearIsometryEquiv.symm_apply_eq, equivLp_toEquivariantL2]
  simp only [Quotient.out_eq]

end Trivial

/-! ### Rescaling the measure -/

section Scaling

/-- A function that is square integrable for `ρ` is so for `c • ρ`. -/
theorem _root_.TauCeti.IsEquivariantL2.smul_measure (hf : IsEquivariantL2 ω ρ f) (c : ℝ≥0) :
    IsEquivariantL2 ω (c • ρ) f where
  stronglyMeasurable := hf.stronglyMeasurable
  map_smul := hf.map_smul
  memLp_norm := hf.memLp_norm.smul_measure ENNReal.coe_ne_top

/-- For `c ≠ 0`, the spaces for `ρ` and for `c • ρ` consist of the same functions. -/
theorem _root_.TauCeti.isEquivariantL2_smul_measure_iff {c : ℝ≥0} (hc : c ≠ 0) :
    IsEquivariantL2 ω (c • ρ) f ↔ IsEquivariantL2 ω ρ f :=
  ⟨fun h ↦ by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul_measure c⁻¹,
    fun h ↦ h.smul_measure c⟩

/-- **Rescaling the measure** by `c` multiplies the inner product by `c`. -/
theorem inner_toEquivariantL2_smul_measure (hf : IsEquivariantL2 ω ρ f)
    (hg : IsEquivariantL2 ω ρ g) (c : ℝ≥0) :
    ⟪(hf.smul_measure c).toEquivariantL2, (hg.smul_measure c).toEquivariantL2⟫_𝕜 =
      c • ⟪hf.toEquivariantL2, hg.toEquivariantL2⟫_𝕜 := by
  rw [inner_toEquivariantL2, inner_toEquivariantL2, integral_smul_nnreal_measure]

/-- **Rescaling the measure** by `c` multiplies the squared norm by `c`. -/
theorem norm_sq_toEquivariantL2_smul_measure (hf : IsEquivariantL2 ω ρ f) (c : ℝ≥0) :
    ‖(hf.smul_measure c).toEquivariantL2‖ ^ 2 = c * ‖hf.toEquivariantL2‖ ^ 2 := by
  rw [norm_sq_toEquivariantL2, norm_sq_toEquivariantL2, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]

end Scaling

/-! ### Closed subgroups -/

/-- **Local integrability.** Let `H` be a closed subgroup of a second countable locally compact
Hausdorff group `G`, and let `ρ` be a nonzero right invariant measure on `H \ G` that is finite on
compact sets. A function that is square integrable modulo `H` with character `ω` is locally
integrable for every Haar measure on `G`. -/
theorem _root_.TauCeti.IsEquivariantL2.locallyIntegrable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H G)} [IsFiniteMeasureOnCompacts ρ]
    [NeZero ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] {f : G → E}
    (hf : IsEquivariantL2 ω ρ f) (μ : Measure G) [μ.IsHaarMeasure] : LocallyIntegrable f μ := by
  have : LocallyCompactSpace (orbitRel.Quotient H G) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have h := H.locallyIntegrable_comp_mk μ (hf.memLp_norm.locallyIntegrable one_le_two)
  simp only [hf.norm_apply_out_mk] at h
  exact h.mono hf.stronglyMeasurable.aestronglyMeasurable (.of_forall fun _ ↦ by simp)

end EquivariantL2

end TauCeti
