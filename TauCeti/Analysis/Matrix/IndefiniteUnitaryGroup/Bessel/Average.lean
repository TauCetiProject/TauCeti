/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Projection
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Average
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Bessel averages of kernels are Bessel functions

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` over `ℂ`, let `S` be its Bessel
subgroup and `p : S → U(κ)` the projection (`TauCeti.besselSProj`). A unitary representation `π` of
`U(κ)` on `E` extends to the representation `s ↦ ψ(σ(s)) • π(p(s))` of `S`
(`TauCeti.besselSRepresentation`), which is `ψ ∘ σ` on the unipotent Bessel group `U` and `π` on
the image of `U(κ)`. If `N ≠ 0`, then `S = U ι(U(κ))`, and these two
properties determine the representation.

For a kernel `c : G → ℂ`, a vector `v ∈ E`, a base point `x ∈ G` and a right-invariant measure `ν`
on `S`, the Bessel average (`TauCeti.besselAverage`)

`W(y) = ∫ c(x⁻¹ s y) • π(s)⁻¹ v dν(s)`

is a Bessel function of type `π` as soon as the integrals `∫ ‖c(x⁻¹ s y)‖ dν(s)` are bounded
uniformly in `y` (`TauCeti.isBesselFunction_besselAverage`). Convergence of these integrals is not
proved here.

## References

* Adapted from `New.DiscreteSeries.besselIntegrand` and `New.DiscreteSeries.besselAverage` in
  `grh/src/New/Spanning/Bessel/Average.lean` and
  `New.DiscreteSeries.isBesselFunction_besselAverage` in
  `grh/src/New/Spanning/Bessel/LargeFunction.lean` of [lsernau/grh-lean][short-proof] (revision
  `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the kernel is a discrete series
  coefficient with a large gap, whose decay gives the uniform bound, `N = 1`, and the integral is
  over the group of pairs `(s, p(s))`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The unitary representation `s ↦ ψ(σ(s)) • π(p(s))` of the Bessel subgroup `S`, for a unitary
representation `π` of `U(κ)`, where `p : S → U(κ)` is the projection. -/
noncomputable def besselSRepresentation
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) :
    besselS ϱ (middleGram (κ := κ) N) →* (E ≃ₗᵢ[ℂ] E) where
  toFun s := (⟨besselAddChar (besselSimpleRootSum s.val),
    RCLike.mem_unitary_iff_norm_eq_one.2 (norm_besselAddChar _)⟩ : unitary ℂ) •
      π (besselSProj ϱ κ N s)
  map_one' := by ext; simp
  map_mul' s t := by
    ext v
    simp only [Subgroup.coe_mul, besselSimpleRootSum_mul s.property t.property,
      AddChar.map_add_eq_mul, map_mul, LinearIsometryEquiv.smul_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, map_smul, mul_smul]
    exact smul_comm _ _ _

/-- The representation of the Bessel subgroup sends `s` to `ψ(σ(s)) • π(p(s))`. -/
theorem besselSRepresentation_apply
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) (s : besselS ϱ (middleGram (κ := κ) N)) (v : E) :
    besselSRepresentation π s v = besselAddChar (besselSimpleRootSum s.val) •
      π (besselSProj ϱ κ N s) v :=
  (rfl)

/-- On the unipotent Bessel group, the representation of the Bessel subgroup is the character
`ψ ∘ σ`. -/
theorem besselSRepresentation_of_mem_besselU
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) {s : besselS ϱ (middleGram (κ := κ) N)}
    (hs : s.val ∈ besselU ϱ (middleGram N)) (v : E) :
    besselSRepresentation π s v = besselAddChar (besselSimpleRootSum s.val) • v := by
  rw [besselSRepresentation_apply, besselSProj_eq_one_of_mem_besselU hs, map_one,
    LinearIsometryEquiv.coe_one, id]

/-- On `ι(U(κ))`, the representation of the Bessel subgroup is `π`. -/
@[simp]
theorem besselSRepresentation_splitInclusion
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)) (h : unitaryGroup κ ℂ) (v : E) :
    besselSRepresentation π ⟨splitInclusion ϱ N h, splitInclusion_mem_besselS N h⟩ v =
      π h v := by
  rw [besselSRepresentation_apply, besselSProj_splitInclusion,
    besselSimpleRootSum_eq_zero_of_mem_besselH (splitInclusion_mem_floorFixingSubgroup N h),
    AddChar.map_zero_eq_one, one_smul]

/-- The matrix entries are continuous functions on the Bessel subgroup. -/
private theorem continuous_besselS_apply (i j : BesselIndex ϱ κ) :
    Continuous fun s : besselS ϱ (middleGram (κ := κ) N) ↦
      ((s.val : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j :=
  (Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).matrix_elem i j

/-- The representation of the Bessel subgroup is strongly continuous when `π` is. -/
theorem continuous_besselSRepresentation
    {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)} {v : E} (hπ : Continuous fun h ↦ π h v) :
    Continuous fun s : besselS ϱ (middleGram (κ := κ) N) ↦ besselSRepresentation π s v := by
  simp only [besselSRepresentation_apply, besselAddChar_apply, besselSimpleRootSum_def]
  have hsum := continuous_finsetSum Finset.univ fun (a : Fin ϱ) _ ↦
    continuous_besselS_apply (κ := κ) (N := N) (besselFrame a.castSucc) (besselFrame a.succ)
  exact (Complex.continuous_exp.comp (hsum.sub (Complex.continuous_conj.comp hsum))).smul
    (hπ.comp continuous_besselSProj)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

/-- **The Bessel average of a kernel is a Bessel function.** If `∫ ‖c(x⁻¹ s y)‖ dν(s)` is bounded
uniformly in `y`, for a right-invariant measure `ν` on the Bessel subgroup, then the average
`y ↦ ∫ c(x⁻¹ s y) • π(s)⁻¹ v dν(s)` is a Bessel function of type `π`. Integrability is not
assumed: an integral that does not converge is `0` by convention. The hypothesis `hv` follows from
`continuous_besselSRepresentation` when `π` is strongly continuous at `v`. -/
theorem isBesselFunction_besselAverage
    [MeasurableMul₂ (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {ν : Measure (besselS ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsMulRightInvariant]
    {c : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ} (hc : Measurable c) {v : E}
    (hv : AEStronglyMeasurable (fun s ↦ besselSRepresentation π s⁻¹ v) ν)
    {x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} {C : ℝ}
    (hC : ∀ y, ∫ s, ‖c (x⁻¹ * s.val * y)‖ ∂ν ≤ C) :
    IsBesselFunction ϱ N π (besselAverage ν (besselS ϱ (middleGram (κ := κ) N)).subtype
      (besselSRepresentation π) c v x) where
  stronglyMeasurable := stronglyMeasurable_besselAverage x measurable_subtypeVal hc hv
  exists_norm_le := ⟨C * ‖v‖, fun y ↦ (norm_besselAverage_le _ _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg v))⟩
  apply_mul_of_mem_besselU n hn y := by
    have hnS := besselU_le_partialUnitriangularSubgroup (ϱ + 1) hn
    exact (besselAverage_mul ν _ _ c v x y ⟨n, hnS⟩).trans
      (besselSRepresentation_of_mem_besselU π hn _)
  apply_splitInclusion_mul h y :=
    (besselAverage_mul ν _ _ c v x y ⟨_, splitInclusion_mem_besselS N h⟩).trans
      (besselSRepresentation_splitInclusion π h _)

end TauCeti
