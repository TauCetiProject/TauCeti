/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Function.EquivariantL2.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup

/-!
# Maps out of `L²(H \ X, ω; ρ)` and bounds by its norm

Let a group `H` act on a measurable space `X`, let `ω` be a unitary character of `H` and `ρ` a
measure on the orbit space `H \ X`. This file compares the inner product space `L²(H \ X, ω; ρ)` of
square integrable functions that transform under `ω` with ordinary `L²` spaces, with the spaces for
other characters and measures, and with `L¹` over compact sets.

* If `ρ` is the image of a measure `m` on `X`, then sending the class of a function to its class
  modulo `m`-null sets is an isometric embedding into `L²(X, m)`. In particular the space is
  separable if `m` is and the functions have values in a separable space.
* For the trivial character the space is `L²(H \ X, ρ)`.
* Multiplication by a measurable function `a` with unitary values and
  `a (k • x) * ω k = ω' k * a x` is a unitary equivalence between the spaces for `ω` and `ω'`.
* Multiplying `ρ` by a constant `c` multiplies the inner product and the squared norm by `c`. If
  `c ≠ 0`, it does not change the functions in the space.
* Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G`, acting on
  `X = G`, and let `ρ` be nonzero, right invariant and finite on compact sets. Then the norm bounds
  the integral of `‖f‖` over compact subsets of `G`, so the functions in the space are locally
  integrable.

## Main definitions

* `TauCeti.EquivariantL2.toLp`: the isometric embedding into `L²(X, m)`.
* `TauCeti.EquivariantL2.equivLp`: the unitary equivalence with `L²(H \ X, ρ)` for the trivial
  character.
* `TauCeti.EquivariantL2.unitarySMul`: multiplication by a function with unitary values, as a
  unitary equivalence between the spaces for two characters.

## Main results

* `TauCeti.EquivariantL2.separableSpace`: separability, for separable `m` and `E`.
* `TauCeti.isEquivariantL2_smul_measure_iff`,
  `TauCeti.EquivariantL2.norm_sq_toEquivariantL2_smul_measure`: rescaling the measure.
* `TauCeti.EquivariantL2.exists_setLIntegral_eNorm_le`: for a closed subgroup `H` of a group `G` and
  a nonzero right invariant measure `ρ` that is finite on compact sets, the norm bounds the integral
  of `‖f‖` over a compact subset of `G`.
* `TauCeti.IsEquivariantL2.locallyIntegrable`: under the same conditions the functions in the space
  are locally integrable.
-/

public noncomputable section

open MeasureTheory MulAction Filter Topology Set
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

/-! ### Multiplication by a unitary function -/

section Multiplier

variable {ω' : H →* unitary 𝕜} {a : X → unitary 𝕜} (ha : Measurable fun x ↦ (a x : 𝕜))
  (h : ∀ k x, a (k • x) * ω k = ω' k * a x)

include ha h in
/-- Multiplication by a measurable function `a` with unitary values that satisfies
`a (k • x) * ω k = ω' k * a x` turns functions with character `ω` into functions with character
`ω'`, and keeps them square integrable. -/
theorem _root_.TauCeti.IsEquivariantL2.unitary_smul (hf : IsEquivariantL2 ω ρ f) :
    IsEquivariantL2 ω' ρ fun x ↦ (a x : 𝕜) • f x where
  stronglyMeasurable := ha.stronglyMeasurable.smul hf.stronglyMeasurable
  map_smul k x := by rw [hf.map_smul, smul_smul, smul_smul, ← Submonoid.coe_mul, h,
    Submonoid.coe_mul]
  memLp_norm := by simpa only [norm_smul, CStarRing.norm_coe_unitary, one_mul] using hf.memLp_norm

include ha in
/-- The pointwise inverse of a measurable function with unitary values is measurable. -/
theorem measurable_coe_inv : Measurable fun x ↦ ((a⁻¹) x : 𝕜) := by
  simpa only [Pi.inv_apply, Pi.inv_def, Unitary.coe_inv] using ha.inv

omit [MeasurableSpace X] in
include h in
/-- If multiplication by `a` turns the character `ω` into `ω'`, then multiplication by the pointwise
inverse of `a` turns `ω'` into `ω`. -/
theorem inv_smul_mul (k : H) (x : X) : (a⁻¹) (k • x) * ω' k = ω k * (a⁻¹) x := by
  rw [Pi.inv_apply, Pi.inv_apply, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]

/-- **Multiplication by a unitary function.** Let `a` be a measurable function on `X` with unitary
values and `a (k • x) * ω k = ω' k * a x` for `k` in `H`. Then `f ↦ a • f` is a unitary equivalence
from `L²(H \ X, ω; ρ)` to `L²(H \ X, ω'; ρ)`. -/
def unitarySMul : EquivariantL2 ω ρ E ≃ₗᵢ[𝕜] EquivariantL2 ω' ρ E :=
  .ofSurjective (liftIsometry (fun _ hf ↦ (hf.unitary_smul ha h).toEquivariantL2)
    (fun f g hf hg ↦ by
      rw [← IsEquivariantL2.toEquivariantL2_add]
      simp only [Pi.add_apply, smul_add, Pi.add_def])
    (fun c f hf ↦ by
      rw [← IsEquivariantL2.toEquivariantL2_const_smul]
      simp only [Pi.smul_apply, Pi.smul_def, smul_comm c])
    fun f hf ↦ by
      rw [norm_toEquivariantL2, norm_toEquivariantL2]
      simp only [norm_smul, CStarRing.norm_coe_unitary, one_mul]) fun u ↦ by
    induction u using induction_on with | h g hg => ?_
    refine ⟨(hg.unitary_smul (measurable_coe_inv ha) (inv_smul_mul h)).toEquivariantL2, ?_⟩
    simp [smul_smul, ← Submonoid.coe_mul]

/-- Multiplication by the unitary function `a` sends the class of `f` to the class of `a • f`. -/
@[simp]
theorem unitarySMul_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) :
    unitarySMul ha h hf.toEquivariantL2 = (hf.unitary_smul ha h).toEquivariantL2 :=
  liftIsometry_toEquivariantL2 _ _ _ _ hf

/-- The inverse of multiplication by the unitary function `a` is multiplication by `a⁻¹`. -/
theorem unitarySMul_symm :
    (unitarySMul (ρ := ρ) (E := E) ha h).symm =
      unitarySMul (measurable_coe_inv ha) (inv_smul_mul h) := by
  ext u
  induction u using induction_on with | h g hg => ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  simp [smul_smul, ← Submonoid.coe_mul]

end Multiplier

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

/-! ### Closed subgroups of a group -/

section Subgroup

/-- **Functions in `L²(H \ G, ω; ρ)` are bounded in `L¹` over compact sets.** Let `H` be a closed
subgroup of a second countable locally compact Hausdorff group `G`, and let `ρ` be a nonzero right
invariant measure on `H \ G` that is finite on compact sets. The integral of `‖f‖` over a compact
subset of `G`, for a Haar measure on `G`, is at most a constant multiple of the norm of the class of
`f`. -/
theorem exists_setLIntegral_eNorm_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    (ω : H →* unitary 𝕜) (ρ : Measure (orbitRel.Quotient H G)) [IsFiniteMeasureOnCompacts ρ]
    [NeZero ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] (μ : Measure G)
    [μ.IsHaarMeasure] {K : Set G} (hK : IsCompact K) :
    ∃ c : ℝ≥0, ∀ {f : G → E} (hf : IsEquivariantL2 ω ρ f),
      ∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ c * ‖hf.toEquivariantL2‖ₑ := by
  obtain ⟨c, hc⟩ := exists_eLpNorm_restrict_le_mul_eLpNorm_restrict (E := ℝ) (μ := μ)
    hK.measure_lt_top.ne Subset.rfl one_le_two
  obtain ⟨c', hc'⟩ := H.exists_eLpNorm_comp_mk_mul_le (E := ℝ) μ ρ 2 isCompact_singleton hK
  refine ⟨c * c', fun {f} hf ↦ ?_⟩
  have h := hc' (fun q ↦ ‖f q.out‖) 1 rfl
  simp only [one_mul, hf.norm_apply_out_mk] at h
  calc ∫⁻ x in K, ‖f x‖ₑ ∂μ = eLpNorm (fun x ↦ ‖f x‖) 1 (μ.restrict K) := by
        simp [eLpNorm_one_eq_lintegral_eNorm hf.stronglyMeasurable.norm.aestronglyMeasurable]
    _ ≤ c * (c' * ‖hf.toEquivariantL2‖ₑ) := by
        rw [eNorm_toEquivariantL2]
        exact (hc _).trans (by gcongr)
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

/-- Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G`, and let
`ρ` be a nonzero right invariant measure on `H \ G` that is finite on compact sets. The functions in
`L²(H \ G, ω; ρ)` are locally integrable for every Haar measure on `G`. -/
theorem _root_.TauCeti.IsEquivariantL2.locallyIntegrable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H G)} [IsFiniteMeasureOnCompacts ρ]
    [NeZero ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] {f : G → E}
    (hf : IsEquivariantL2 ω ρ f) (μ : Measure G) [μ.IsHaarMeasure] : LocallyIntegrable f μ := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ⟨hf.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  obtain ⟨c, hc⟩ := exists_setLIntegral_eNorm_le (E := E) ω ρ μ hK
  exact (hc hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

end Subgroup

end EquivariantL2

end TauCeti
