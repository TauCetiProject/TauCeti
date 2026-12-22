/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Commutativity of the fixed-point index

Let `E₁` and `E₂` be finite-dimensional real normed spaces, `U ⊆ E₁` and `V ⊆ E₂` open sets, and
`φ : E₁ → E₂`, `ψ : E₂ → E₁` maps continuous on `U` and on `V`. The composite `ψ ∘ φ`
restricts to a map from the open set `U ∩ φ⁻¹(V)` to `E₁` and `φ ∘ ψ` to a map from the open set
`V ∩ ψ⁻¹(U)` to `E₂`, and this file proves that they have the same fixed-point index
(`ContinuousMap.fixedPointIndex_comp_comm`):

`i(ψ ∘ φ) = i(φ ∘ ψ)`.

Neither composite is assumed to map its domain into itself, and the two spaces may have different
dimensions. The maps `φ` and `ψ` are inverse bijections between the two fixed sets, so one is
compact exactly when the other is; when they are not compact both indices vanish.

This is the commutativity property of the classical fixed-point index. Applied with `φ = h ∘ f`
and `ψ = h⁻¹` for a homeomorphism `h` of open sets and a continuous map `f` whose fixed points
all lie in the domain of `h`, it gives `i(h ∘ f ∘ h⁻¹) = i(f)`
(`ContinuousMap.fixedPointIndex_eq_of_openPartialHomeomorph`): the fixed-point index is invariant
under topological changes of coordinates, whether or not they preserve orientation, and not only
under smooth ones. The same holds for the local fixed-point index at a fixed point `x` of `f` and
a homeomorphism `h` defined near `x`, conjugating `f` to `g` near `x`: the local index of `g` at
`h x` is that of `f` at `x` (`ContinuousMap.localFixedPointIndex_eq_of_openPartialHomeomorph`).
At an isolated fixed point, both local indices are the indices of the restrictions of `f` and `g`
to small neighbourhoods matched by `h` whose only fixed points are `x` and `h x`; at a fixed point
which is not isolated both vanish. This shows that the local fixed-point index of a self-map of a
manifold, computed in charts, does not depend on the chart, even when the charts are merely
topological, such as the piecewise linear charts of a triangulation
(`TauCeti.chartLocalFixedPointIndex_eq_localFixedPointIndex`).

For differentiable maps, the proof perturbs `ψ` to `ψ + v` for a small vector `v`. Let
`C ⊆ V ∩ ψ⁻¹(U)` be a compact neighbourhood of the fixed points of `φ ∘ ψ`. For `v` small, the
homotopies `ψ ∘ φ + t v` and `φ ∘ (ψ + t v)`, `t ∈ [0, 1]`, have no fixed points over the boundary
of `C`, so their fixed sets are compact and the indices do not change
(`ContinuousMap.fixedPointIndex_eq_of_homotopy`). By Sard's theorem
(`TauCeti.dense_setOf_forall_surjective_fderiv`) `v` can be chosen to be a regular value of
`z ↦ z - ψ (φ z)`; then every fixed point of `ψ ∘ φ + v` is nondegenerate. The fixed points of
the two perturbed composites correspond under `φ` and `ψ + v`, and at corresponding points the
derivatives are `B A` and `A B` for `A = dφ` and `B = dψ`, which have
`det (1 - B A) = det (1 - A B)` (`ContinuousLinearMap.det_one_sub_comp_comm`). Sard's theorem
enters through `TauCeti.exists_norm_lt_forall_det_one_sub_ne_zero`. So both indices are the same
sum of signs (`ContinuousMap.fixedPointIndex_eq_sum_sign_det`).

For continuous maps, the same homotopies with `t v` replaced by `t (ψ' - ψ)` show that `ψ` may be
replaced by a smooth map `ψ'` uniformly close to it on `C`, obtained by extending `ψ` from `C`
(Tietze's theorem, `ContinuousMap.exists_restrict_eq`) and smoothing the extension
(`Continuous.exists_contDiff_approx`), without changing either index. Exchanging the roles of the
two maps, `φ` is replaced by a smooth map as well, and the differentiable case applies.

## Main results

* `ContinuousMap.fixedPointIndex_comp_comm`: the fixed-point indices of `ψ ∘ φ` and `φ ∘ ψ` on
  their natural domains agree.
* `ContinuousMap.fixedPointIndex_eq_of_openPartialHomeomorph`: the fixed-point index is
  invariant under conjugation by a homeomorphism of open sets.
* `ContinuousMap.localFixedPointIndex_eq_of_openPartialHomeomorph`: the local fixed-point index is
  invariant under conjugation, near the fixed point, by a homeomorphism of open sets.
* `ContinuousMap.localFixedPointIndex_eq_of_hasStrictFDerivAt`: in particular, under conjugation by
  a map with invertible strict derivative at the fixed point.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 (the commutativity
  property of the fixed-point index).
* A. Dold, *Fixed point index and fixed point theorem for Euclidean neighborhood retracts*,
  Topology 4 (1965), 1–8.
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter IV
  (the commutativity property, and the index of continuous maps through approximation).
-/

public section

noncomputable section

open Function Metric Module Set Topology TopologicalSpace

namespace ContinuousMap

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {φ : E₁ → E₂} {ψ : E₂ → E₁} {U U' : Opens E₁} {V V' : Opens E₂}

/-! ### The fixed points of the two composites -/

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- A fixed point `w` of `φ ∘ ψ` in `V ∩ ψ⁻¹(U)` gives the point `ψ w` of `U ∩ φ⁻¹(V)`. With the
roles of `φ` and `ψ` exchanged, a fixed point `z` of `ψ ∘ φ` in `U ∩ φ⁻¹(V)` gives the point
`φ z` of `V ∩ ψ⁻¹(U)`. -/
private theorem apply_mem_of_apply_apply_eq (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) {w : E₂} (hw : w ∈ V') (hfix : φ (ψ w) = w) :
    ψ w ∈ U' :=
  hU'.superset ⟨(hV'.subset hw).2, by rw [mem_preimage, hfix]; exact (hV'.subset hw).1⟩

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- The fixed points of `φ ∘ ψ` on `V ∩ ψ⁻¹(U)` are the images under `φ` of the fixed points of
`ψ ∘ φ` on `U ∩ φ⁻¹(V)`. -/
private theorem image_val_setOf_apply_eq (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) {k : C(U', E₁)}
    (hk : ∀ z : U', k z = ψ (φ z)) {l : C(V', E₂)} (hl : ∀ w : V', l w = φ (ψ w)) :
    Subtype.val '' {w | l w = w} = φ '' (Subtype.val '' {z | k z = z}) := by
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, hl] at hw
    refine ⟨ψ w, ⟨⟨ψ w, apply_mem_of_apply_apply_eq hU' hV' w.property hw⟩, ?_, rfl⟩, hw⟩
    rw [mem_ofPred_eq, hk, hw]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, hk] at hz
    refine ⟨⟨φ z, apply_mem_of_apply_apply_eq hV' hU' z.property hz⟩, ?_, rfl⟩
    rw [mem_ofPred_eq, hl, hz]

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- If `ψ ∘ φ` has a compact fixed set on `U ∩ φ⁻¹(V)`, so does `φ ∘ ψ` on `V ∩ ψ⁻¹(U)`. -/
private theorem isCompact_setOf_apply_eq (hφ : ContinuousOn φ U)
    (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) {k : C(U', E₁)}
    (hk : ∀ z : U', k z = ψ (φ z)) {l : C(V', E₂)} (hl : ∀ w : V', l w = φ (ψ w))
    (h : IsCompact {z | k z = z}) : IsCompact {w | l w = w} := by
  rw [Subtype.isCompact_iff, image_val_setOf_apply_eq hU' hV' hk hl]
  refine (Subtype.isCompact_iff.1 h).image_of_continuousOn (hφ.mono ?_)
  rintro _ ⟨z, -, rfl⟩
  exact (hU'.subset z.property).1

/-! ### Nondegenerate fixed points -/

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- The derivative of `ψ ∘ φ` at a point `z ∈ U` with `φ z ∈ V` is `dψ (φ z) ∘ dφ z`. -/
private theorem hasFDerivAt_comp_of_mem (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) {z : E₁} (hz : z ∈ U) (hφz : φ z ∈ V) :
    HasFDerivAt (fun x ↦ ψ (φ x)) ((fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) z :=
  (hψ.differentiableAt (V.isOpen.mem_nhds hφz)).hasFDerivAt.comp z
    (hφ.differentiableAt (U.isOpen.mem_nhds hz)).hasFDerivAt

omit [FiniteDimensional ℝ E₂] in
/-- If `ψ ∘ φ` has a compact set of nondegenerate fixed points on `U' = U ∩ φ⁻¹(V)`, this set is
finite and the fixed-point index is the sum over it of the signs of `det (1 - dψ dφ)`. -/
private theorem exists_finite_fixedPointIndex_eq_sum (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (hK : IsCompact {z | k z = z})
    (hdet : ∀ z : U', k z = z → (1 - (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)).det ≠ 0) :
    ∃ hfin : {z | k z = z}.Finite, k.fixedPointIndex = ∑ z ∈ hfin.toFinset,
      (SignType.sign (1 - (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)).det : ℤ) := by
  have hd (z : U') (_ : k z = z) :
      HasFDerivAt (fun x ↦ ψ (φ x)) ((fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) z :=
    hasFDerivAt_comp_of_mem hφ hψ (hU'.subset z.property).1 (hU'.subset z.property).2
  have hfin := k.finite_setOf_apply_eq hK (fun z ↦ (hk z).symm)
    (f' := fun x ↦ (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x)) hd hdet
  exact ⟨hfin, k.fixedPointIndex_eq_sum_sign_det hfin (fun z ↦ (hk z).symm)
    (f' := fun x ↦ (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x)) hd hdet⟩

/-- Commutativity of the fixed-point index when `ψ ∘ φ` has a compact set of nondegenerate fixed
points: both indices are then the same finite sum of signs. -/
private theorem fixedPointIndex_comp_comm_of_det_ne_zero (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    (hK : IsCompact {z | k z = z})
    (hdet : ∀ z : U', k z = z → (1 - (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)).det ≠ 0) :
    k.fixedPointIndex = l.fixedPointIndex := by
  -- A fixed point `w` of `l` comes from the fixed point `ψ w` of `k`, where `φ (ψ w) = w`.
  have hψU' (w : V') (hw : l w = w) : ψ w ∈ U' :=
    apply_mem_of_apply_apply_eq hU' hV' w.property (by rw [← hl, hw])
  have hdet' (w : V') (hw : l w = w) :
      (1 - (fderiv ℝ φ (ψ w)).comp (fderiv ℝ ψ w)).det ≠ 0 := by
    have h := hdet ⟨ψ w, hψU' w hw⟩ (by rw [hk, ← hl, hw])
    rw [show φ (ψ w) = w by rw [← hl, hw]] at h
    rwa [ContinuousLinearMap.det_one_sub_comp_comm] at h
  obtain ⟨hfin, hkS⟩ := exists_finite_fixedPointIndex_eq_sum hφ hψ hU' k hk hK hdet
  obtain ⟨hfin', hlS⟩ := exists_finite_fixedPointIndex_eq_sum hψ hφ hV' l hl
    (isCompact_setOf_apply_eq hφ.continuousOn hU' hV' hk hl hK) hdet'
  rw [hkS, hlS]
  -- The fixed points of `k` and `l` correspond under `φ` and `ψ`.
  have hφV' (z : U') (hz : k z = z) : φ z ∈ V' :=
    apply_mem_of_apply_apply_eq hV' hU' z.property (by rw [← hk, hz])
  refine Finset.sum_bij' (fun z hz ↦ ⟨φ z, hφV' z (hfin.mem_toFinset.1 hz)⟩)
    (fun w hw ↦ ⟨ψ w, hψU' w (hfin'.mem_toFinset.1 hw)⟩) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
    (fun z hz ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
  · rw [hfin'.mem_toFinset, mem_ofPred_eq]
    exact (hl _).trans (congrArg φ ((hk z).symm.trans (hfin.mem_toFinset.1 hz)))
  · rw [hfin.mem_toFinset, mem_ofPred_eq]
    exact (hk _).trans (congrArg ψ ((hl w).symm.trans (hfin'.mem_toFinset.1 hw)))
  · exact Subtype.ext ((hk z).symm.trans (hfin.mem_toFinset.1 hz))
  · exact Subtype.ext ((hl w).symm.trans (hfin'.mem_toFinset.1 hw))
  · have hz' : ψ (φ z) = z := by rw [← hk, hfin.mem_toFinset.1 hz]
    dsimp only
    rw [hz', ContinuousLinearMap.det_one_sub_comp_comm]

/-! ### Perturbation -/

omit [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- Choice of the size of the perturbation. Let `C` be a compact set with `C ⊆ V` and
`ψ(C) ⊆ U`, such that the fixed points of `φ ∘ ψ` in `C` lie in its interior. For vectors `u`
smaller than some `η > 0`, the translates `ψ w + u`, `w ∈ C`, stay in `U`, and the fixed points
in `C` of `φ ∘ (ψ + u)` still lie in the interior of `C`. -/
private theorem exists_pos_forall_norm_lt (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ V)
    {C : Set E₂} (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U)
    (hfix : ∀ w ∈ C, φ (ψ w) = w → w ∈ interior C) :
    ∃ η > 0, ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η →
      ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C) := by
  have hT : IsCompact (ψ '' C) := hC.image_of_continuousOn (hψ.mono fun w hw ↦ (hCV w hw).1)
  obtain ⟨ε, hε, hεU⟩ := hT.exists_cthickening_subset_open U.isOpen
    (image_subset_iff.2 fun w hw ↦ (hCV w hw).2)
  -- The displacement `w ↦ ‖w - φ (ψ w)‖` is bounded below by some `δ > 0` on `C \ interior C`,
  -- which contains no fixed point of `φ ∘ ψ`.
  have hcont : ContinuousOn (fun w ↦ ‖w - φ (ψ w)‖) (C \ interior C) :=
    (continuousOn_id.sub (hφ.comp (hψ.mono fun w (hw : w ∈ C \ interior C) ↦ (hCV w hw.1).1)
      fun w (hw : w ∈ C \ interior C) ↦ (hCV w hw.1).2)).norm
  obtain ⟨δ, hδ, hδC⟩ := (hC.diff isOpen_interior).exists_forall_le' hcont
    (a := 0) fun w hw ↦ norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hw.2 (hfix w hw.1 h.symm))
  obtain ⟨η, hη, hηφ⟩ := Metric.uniformContinuousOn_iff.1
    (hT.cthickening.uniformContinuousOn_of_continuous (hφ.mono hεU)) δ hδ
  refine ⟨min η ε, lt_min hη hε, fun w hw u hu ↦ ?_⟩
  have hdist : dist (ψ w + u) (ψ w) = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hmem : ψ w + u ∈ cthickening ε (ψ '' C) :=
    mem_cthickening_of_dist_le _ (ψ w) ε _ (mem_image_of_mem ψ hw)
      (hdist ▸ hu.le.trans (min_le_right _ _))
  refine ⟨hεU hmem, fun hfw ↦ by_contra fun hint ↦ ?_⟩
  have h := hηφ _ hmem _ (self_subset_cthickening _ (mem_image_of_mem ψ hw))
    (hdist ▸ hu.trans_le (min_le_left _ _))
  rw [hfw, dist_eq_norm] at h
  exact (hδC w ⟨hw, hint⟩).not_gt h

omit [FiniteDimensional ℝ E₁] in
/-- Multiples `t v` with `t ∈ [0, 1]` of a vector `v` of norm less than `η` have norm less
than `η`. -/
private theorem norm_smul_lt {η : ℝ} {v : E₁} (hv : ‖v‖ < η) (t : unitInterval) :
    ‖(t : ℝ) • v‖ < η := by
  rw [norm_smul, Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) t.property.2).trans_lt hv

omit [FiniteDimensional ℝ E₁] in
/-- If `g` and `ρ` are continuous on `s`, then `(t, x) ↦ g x + t ρ x` is continuous on
`[0, 1] × s`. -/
private theorem continuousOn_add_smul {X : Type*} [TopologicalSpace X] {g ρ : X → E₁}
    {s : Set X} (hg : ContinuousOn g s) (hρ : ContinuousOn ρ s) :
    ContinuousOn (fun p : unitInterval × X ↦ g p.2 + (p.1 : ℝ) • ρ p.2) (univ ×ˢ s) :=
  (hg.comp continuousOn_snd mapsTo_snd_prod).add
    ((continuous_subtypeVal.comp continuous_fst).continuousOn.smul
      (hρ.comp continuousOn_snd mapsTo_snd_prod))

omit [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- For a compact set `C` as in `exists_pos_forall_norm_lt` and a continuous `ρ` smaller on `C`
than the `η` chosen there, the homotopy `(t, w) ↦ φ (ψ w + t ρ w)` is continuous on
`[0, 1] × C`. -/
private theorem continuousOn_comp_add_smul (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ V)
    {C : Set E₂} (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U) {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) :
    ContinuousOn (fun p : unitInterval × E₂ ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2)) (univ ×ˢ C) :=
  hφ.comp (continuousOn_add_smul (hψ.mono fun w hw ↦ (hCV w hw).1) hρ)
    fun p hp ↦ (hηC p.2 hp.2 _ (norm_smul_lt (hρη p.2 hp.2) p.1)).1

omit [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- The fixed points of the homotopy `φ ∘ (ψ + t ρ)`, `t ∈ [0, 1]`, over a compact set `C` as in
`exists_pos_forall_norm_lt`, for a continuous `ρ` smaller on `C` than the `η` chosen there: they
form a compact set, and they lie over the interior of `C`. -/
private theorem isCompact_setOf_comp_add_smul_eq {C : Set E₂} (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U) {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) :
    IsCompact {p : unitInterval × E₂ | p.2 ∈ C ∧ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2} ∧
      ∀ p : unitInterval × E₂, p.2 ∈ C → φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2 →
        p.2 ∈ interior C := by
  refine ⟨?_, fun p hp h ↦ (hηC p.2 hp _ (norm_smul_lt (hρη p.2 hp) p.1)).2 h⟩
  have hclosed := ((continuousOn_comp_add_smul hφ hψ hCV hηC hρ hρη).sub
    continuousOn_snd).preimage_isClosed_of_isClosed (isClosed_univ.prod hC.isClosed)
    (isClosed_singleton (x := (0 : E₂)))
  have heq : {p : unitInterval × E₂ | p.2 ∈ C ∧ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2} =
      univ ×ˢ C ∩ (fun p : unitInterval × E₂ ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) - p.2) ⁻¹' {0} := by
    ext p
    simp [sub_eq_zero]
  rw [heq]
  exact (isCompact_univ.prod hC).of_isClosed_subset hclosed inter_subset_left

omit [FiniteDimensional ℝ E₁] in
/-- The homotopy `φ ∘ (ψ + t ρ)`, `t ∈ [0, 1]`, on the interior `W₂` of a compact set `C` as in
`exists_pos_forall_norm_lt`, for a continuous `ρ` smaller on `C` than the `η` chosen there:
`φ ∘ ψ` and `φ ∘ (ψ + ρ)` have the same fixed-point index on `W₂`, and the fixed set of
`φ ∘ (ψ + ρ)` is compact. -/
private theorem exists_fixedPointIndex_eq_comp_add (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) {C : Set E₂} (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U)
    {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) {W₂ : Opens E₂}
    (hW₂ : (W₂ : Set E₂) = interior C) (l : C(W₂, E₂)) (hl : ∀ w : W₂, l w = φ (ψ w)) :
    ∃ lv : C(W₂, E₂), (∀ w : W₂, lv w = φ (ψ w + ρ w)) ∧
      l.fixedPointIndex = lv.fixedPointIndex ∧ IsCompact {w | lv w = w} := by
  obtain ⟨hF, hFC⟩ := isCompact_setOf_comp_add_smul_eq hφ hψ hC hCV hηC hρ hρη
  have hWC (w : W₂) : (w : E₂) ∈ C := interior_subset (hW₂ ▸ w.property)
  have hcont : Continuous fun p : unitInterval × W₂ ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) :=
    (continuousOn_comp_add_smul hφ hψ hCV hηC hρ hρη).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨trivial, hWC p.2⟩
  let lv : C(W₂, E₂) :=
    ⟨fun w ↦ φ (ψ w + ρ w), (hcont.comp (Continuous.prodMk_right 1)).congr fun w ↦ by simp⟩
  have hlv (w : W₂) : lv w = φ (ψ w + ρ w) := rfl
  let H : l.Homotopy lv :=
    { toFun := fun p ↦ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2)
      continuous_toFun := hcont
      map_zero_left := fun w ↦ by simp [hl]
      map_one_left := fun w ↦ by simp [hlv] }
  have hHp (p : unitInterval × W₂) : H p = φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) := rfl
  -- The fixed set of `H`, read in `[0, 1] × E₂`, is the compact set of
  -- `isCompact_setOf_comp_add_smul_eq`.
  have hH : IsCompact {p : unitInterval × W₂ | H p = p.2} :=
    H.isCompact_setOf_apply_eq_of_isCompact hF (fun p hp ↦ hW₂ ▸ hFC p hp.1 hp.2)
      fun t w ↦ by rw [hHp, mem_ofPred_eq, and_iff_right (hWC w)]
  exact ⟨lv, hlv, fixedPointIndex_eq_of_homotopy H hH, H.isCompact_setOf_apply_one_eq hH⟩

omit [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- The homotopy `ψ ∘ φ + t ρ ∘ φ`, `t ∈ [0, 1]`, on `W₁ = U ∩ φ⁻¹(W₂)`, where `W₂` is the
interior of a compact set `C` as in `exists_pos_forall_norm_lt`, for a continuous `ρ` smaller on
`C` than the `η` chosen there: `ψ ∘ φ` and `(ψ + ρ) ∘ φ` have the same fixed-point index on `W₁`,
and the fixed set of `(ψ + ρ) ∘ φ` is compact. Its fixed points are the images under `ψ + t ρ` of
those of `φ ∘ (ψ + t ρ)`. -/
private theorem exists_fixedPointIndex_eq_add_comp (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) {C : Set E₂} (hC : IsCompact C) (hCV : ∀ w ∈ C, w ∈ V ∧ ψ w ∈ U)
    {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) {W₂ : Opens E₂}
    (hW₂ : (W₂ : Set E₂) = interior C) {W₁ : Opens E₁}
    (hW₁ : (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂) (k : C(W₁, E₁))
    (hk : ∀ z : W₁, k z = ψ (φ z)) :
    ∃ kv : C(W₁, E₁), (∀ z : W₁, kv z = ψ (φ z) + ρ (φ z)) ∧
      k.fixedPointIndex = kv.fixedPointIndex ∧ IsCompact {z | kv z = z} := by
  obtain ⟨hF, hFC⟩ := isCompact_setOf_comp_add_smul_eq hφ hψ hC hCV hηC hρ hρη
  have hW₁m (z : E₁) (hz : z ∈ (W₁ : Set E₁)) : z ∈ U ∧ φ z ∈ C :=
    ⟨(hW₁.subset hz).1, interior_subset (hW₂ ▸ (hW₁.subset hz).2)⟩
  have hφW₁ : ContinuousOn φ W₁ := hφ.mono fun z hz ↦ (hW₁m z hz).1
  have hcont : Continuous fun p : unitInterval × W₁ ↦ ψ (φ p.2) + (p.1 : ℝ) • ρ (φ p.2) :=
    (continuousOn_add_smul (hψ.comp hφW₁ fun z hz ↦ (hCV _ (hW₁m z hz).2).1)
      (hρ.comp hφW₁ fun z hz ↦ (hW₁m z hz).2)).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨trivial, p.2.property⟩
  let kv : C(W₁, E₁) := ⟨fun z ↦ ψ (φ z) + ρ (φ z),
    (hcont.comp (Continuous.prodMk_right 1)).congr fun z ↦ by simp⟩
  have hkv (z : W₁) : kv z = ψ (φ z) + ρ (φ z) := rfl
  let H : k.Homotopy kv :=
    { toFun := fun p ↦ ψ (φ p.2) + (p.1 : ℝ) • ρ (φ p.2)
      continuous_toFun := hcont
      map_zero_left := fun z ↦ by simp [hk]
      map_one_left := fun z ↦ by simp [hkv] }
  have hHp (p : unitInterval × W₁) : H p = ψ (φ p.2) + (p.1 : ℝ) • ρ (φ p.2) := rfl
  -- The fixed set of `H`, read in `[0, 1] × E₁`, is the image of that of `φ ∘ (ψ + t ρ)` under
  -- `(t, w) ↦ (t, ψ w + t ρ w)`.
  have hG : IsCompact ((fun p : unitInterval × E₂ ↦ (p.1, ψ p.2 + (p.1 : ℝ) • ρ p.2)) ''
      {p : unitInterval × E₂ | p.2 ∈ C ∧ φ (ψ p.2 + (p.1 : ℝ) • ρ p.2) = p.2}) :=
    hF.image_of_continuousOn (continuous_fst.continuousOn.prodMk
      ((continuousOn_add_smul (hψ.mono fun w hw ↦ (hCV w hw).1) hρ).mono
        fun _ hp ↦ ⟨trivial, hp.1⟩))
  have hH : IsCompact {p : unitInterval × W₁ | H p = p.2} := by
    refine H.isCompact_setOf_apply_eq_of_isCompact hG ?_ fun t z ↦ ⟨fun hp ↦ ?_, ?_⟩
    · rintro _ ⟨⟨t, w⟩, ⟨hwC, hp⟩, rfl⟩
      have hw : φ (ψ w + (t : ℝ) • ρ w) ∈ (W₂ : Set E₂) := by
        rw [hp, hW₂]
        exact hFC (t, w) hwC hp
      rw [hW₁]
      exact ⟨(hηC w hwC _ (norm_smul_lt (hρη w hwC) t)).1, hw⟩
    · rw [hHp] at hp
      refine ⟨(t, φ z), ⟨(hW₁m z z.property).2, by rw [hp]⟩, Prod.ext rfl hp⟩
    · rintro ⟨⟨t', w⟩, ⟨-, hp⟩, he⟩
      obtain ⟨rfl, hz⟩ := Prod.mk.inj he
      rw [hHp, ← hz, hp]
  exact ⟨kv, hkv, fixedPointIndex_eq_of_homotopy H hH, H.isCompact_setOf_apply_one_eq hH⟩

/-- **Perturbing `ψ`.** Let `C ⊆ V ∩ ψ⁻¹(U)` be a compact set containing the fixed points of
`φ ∘ ψ` in its interior `W₂`, and `η` a size of perturbations as in `exists_pos_forall_norm_lt`.
For a continuous `ρ` smaller than `η` on `C`, the composites `(ψ + ρ) ∘ φ`, on
`W₁ = U ∩ φ⁻¹(W₂)`, and `φ ∘ (ψ + ρ)`, on `W₂`, have compact fixed sets and the fixed-point
indices of `ψ ∘ φ` and of `φ ∘ ψ`. -/
private theorem exists_fixedPointIndex_eq_fixedPointIndex_add (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    {C : Set E₂} (hC : IsCompact C) (hCV' : C ⊆ V')
    (hKC : Subtype.val '' {w | l w = w} ⊆ interior C) {η : ℝ}
    (hηC : ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η → ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C))
    {ρ : E₂ → E₁} (hρ : ContinuousOn ρ C) (hρη : ∀ w ∈ C, ‖ρ w‖ < η) {W₂ : Opens E₂}
    (hW₂ : (W₂ : Set E₂) = interior C) {W₁ : Opens E₁}
    (hW₁ : (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂) :
    ∃ (kv : C(W₁, E₁)) (lv : C(W₂, E₂)), (∀ z : W₁, kv z = ψ (φ z) + ρ (φ z)) ∧
      (∀ w : W₂, lv w = φ (ψ w + ρ w)) ∧ k.fixedPointIndex = kv.fixedPointIndex ∧
      l.fixedPointIndex = lv.fixedPointIndex ∧ IsCompact {z | kv z = z} ∧
      IsCompact {w | lv w = w} := by
  have hCV (w : E₂) (hw : w ∈ C) : w ∈ V ∧ ψ w ∈ U := hV'.subset (hCV' hw)
  -- The open sets `W₂ ⊆ V'` and `W₁ ⊆ U'` contain the fixed points.
  have hW₂C (w : W₂) : (w : E₂) ∈ C := interior_subset (hW₂ ▸ w.property)
  have hW₁m (z : W₁) : (z : E₁) ∈ U ∧ φ z ∈ W₂ := hW₁.subset z.property
  have hW₂V' : W₂ ≤ V' := fun w hw ↦ hCV' (hW₂C ⟨w, hw⟩)
  have hW₁U' : W₁ ≤ U' := fun z hz ↦
    hU'.superset ⟨(hW₁m ⟨z, hz⟩).1, (hCV _ (hW₂C ⟨_, (hW₁m ⟨z, hz⟩).2⟩)).1⟩
  have hkW (z : U') (hz : k z = z) : (z : E₁) ∈ W₁ := by
    rw [← SetLike.mem_coe, hW₁, hW₂]
    refine ⟨(hU'.subset z.property).1, hKC ?_⟩
    rw [image_val_setOf_apply_eq hU' hV' hk hl]
    exact mem_image_of_mem φ ⟨z, hz, rfl⟩
  have hlW (w : V') (hw : l w = w) : (w : E₂) ∈ W₂ := by
    rw [← SetLike.mem_coe, hW₂]
    exact hKC ⟨w, hw, rfl⟩
  obtain ⟨kv, hkv, hkeq, hKv⟩ := exists_fixedPointIndex_eq_add_comp hφ hψ hC hCV hηC hρ hρη hW₂
    hW₁ (k.comp (inclusion hW₁U')) (fun z ↦ hk _)
  obtain ⟨lv, hlv, hleq, hLv⟩ := exists_fixedPointIndex_eq_comp_add hφ hψ hC hCV hηC hρ hρη hW₂
    (l.comp (inclusion hW₂V')) (fun w ↦ hl _)
  rw [← k.fixedPointIndex_comp_inclusion hW₁U' hkW, ← l.fixedPointIndex_comp_inclusion hW₂V' hlW]
  exact ⟨kv, lv, hkv, hlv, hkeq, hleq, hKv, hLv⟩

/-- A compact neighbourhood `C ⊆ V ∩ ψ⁻¹(U)` of the compact fixed set of `φ ∘ ψ`, a size `η`
of perturbations of `ψ` as in `exists_pos_forall_norm_lt` for it, and the open sets
`W₂ = interior C` and `W₁ = U ∩ φ⁻¹(W₂)` on which the perturbed composites are considered. -/
private theorem exists_isCompact_pos_forall_norm_lt (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (l : C(V', E₂))
    (hl : ∀ w : V', l w = φ (ψ w)) (hK : IsCompact {w | l w = w}) :
    ∃ C : Set E₂, IsCompact C ∧ C ⊆ V' ∧ Subtype.val '' {w | l w = w} ⊆ interior C ∧
      (∃ η > 0, ∀ w ∈ C, ∀ u : E₁, ‖u‖ < η →
        ψ w + u ∈ U ∧ (φ (ψ w + u) = w → w ∈ interior C)) ∧
      ∃ (W₂ : Opens E₂) (W₁ : Opens E₁), (W₂ : Set E₂) = interior C ∧
        (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂ := by
  obtain ⟨C, hC, hKC, hCV'⟩ := exists_compact_between (Subtype.isCompact_iff.1 hK) V'.isOpen
    (image_subset_iff.2 fun w _ ↦ w.property)
  let W₂ : Opens E₂ := ⟨interior C, isOpen_interior⟩
  exact ⟨C, hC, hCV', hKC, exists_pos_forall_norm_lt hφ hψ hC (fun w hw ↦ hV'.subset (hCV' hw))
    (fun w hw h ↦ hKC ⟨⟨w, hCV' hw⟩, (hl _).trans h, rfl⟩), W₂,
    ⟨_, hφ.isOpen_inter_preimage U.isOpen W₂.isOpen⟩, Opens.coe_mk, Opens.coe_mk⟩

/-- Commutativity of the fixed-point index for differentiable maps, given a compact
neighbourhood `C ⊆ V ∩ ψ⁻¹(U)` of the fixed points of `φ ∘ ψ` and a size `η` of perturbations of
`ψ` as in `exists_pos_forall_norm_lt`: a translate `ψ + v` by a small regular value `v` has
nondegenerate fixed points. -/
private theorem fixedPointIndex_comp_comm_of_differentiableOn (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    (hK : IsCompact {w | l w = w}) : k.fixedPointIndex = l.fixedPointIndex := by
  obtain ⟨C, hC, hCV', hKC, ⟨η, hη, hηC⟩, W₂, W₁, hW₂, hW₁⟩ :=
    exists_isCompact_pos_forall_norm_lt hφ.continuousOn hψ.continuousOn hV' l hl hK
  have hCV (w : E₂) (hw : w ∈ C) : w ∈ V ∧ ψ w ∈ U := hV'.subset (hCV' hw)
  have hW₂C (w : W₂) : (w : E₂) ∈ C := interior_subset (hW₂ ▸ w.property)
  have hW₁m (z : W₁) : (z : E₁) ∈ U ∧ φ z ∈ W₂ := hW₁.subset z.property
  -- A regular value `v` of `z ↦ z - ψ (φ z)` on `W₁`, of norm less than `η`.
  obtain ⟨v, hv, hreg⟩ := TauCeti.exists_norm_lt_forall_det_one_sub_ne_zero (s := W₁)
    (g' := fun z ↦ (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) (fun z hz ↦
      hasFDerivAt_comp_of_mem hφ hψ (hW₁m ⟨z, hz⟩).1 (hCV _ (hW₂C ⟨_, (hW₁m ⟨z, hz⟩).2⟩)).1) hη
  obtain ⟨kv, lv, hkv, hlv, hkeq, hleq, hKv, -⟩ :=
    exists_fixedPointIndex_eq_fixedPointIndex_add hφ.continuousOn hψ.continuousOn hU' hV' k hk l
      hl hC hCV' hKC hηC (ρ := fun _ ↦ v) continuousOn_const (fun _ _ ↦ hv) hW₂ hW₁
  rw [hkeq, hleq]
  -- The perturbed composites have nondegenerate fixed points.
  refine fixedPointIndex_comp_comm_of_det_ne_zero (ψ := fun w ↦ ψ w + v) hφ
    ((hψ.mono fun w hw ↦ (hCV _ (hW₂C ⟨w, hw⟩)).1).add_const v) hW₁ ?_ kv hkv lv hlv hKv
    fun z hz ↦ ?_
  · ext w
    exact ⟨fun hw ↦ ⟨hw, (hηC _ (hW₂C ⟨w, hw⟩) v hv).1⟩, And.left⟩
  · rw [fderiv_add_const]
    exact hreg z z.property (sub_eq_iff_eq_add'.2 ((hkv z).symm.trans hz).symm)

/-! ### Continuous maps -/

/-- **Smoothing `ψ`.** If `φ ∘ ψ` has a compact fixed set on `V' = V ∩ ψ⁻¹(U)`, there are an
everywhere differentiable `ψ'`, an open set `W₂` with `ψ'(W₂) ⊆ U`, and `W₁ = U ∩ φ⁻¹(W₂)`, such
that `ψ' ∘ φ` on `W₁` and `φ ∘ ψ'` on `W₂` have the fixed-point indices of `ψ ∘ φ` and of `φ ∘ ψ`,
and `φ ∘ ψ'` has a compact fixed set on `W₂`. -/
private theorem exists_differentiable_fixedPointIndex_eq (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ V) (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w))
    (hK : IsCompact {w | l w = w}) :
    ∃ (ψ' : E₂ → E₁) (W₂ : Opens E₂) (W₁ : Opens E₁), Differentiable ℝ ψ' ∧
      (W₂ : Set E₂) ⊆ ψ' ⁻¹' U ∧ (W₁ : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' W₂ ∧
      ∃ (k' : C(W₁, E₁)) (l' : C(W₂, E₂)), (∀ z : W₁, k' z = ψ' (φ z)) ∧
        (∀ w : W₂, l' w = φ (ψ' w)) ∧ k.fixedPointIndex = k'.fixedPointIndex ∧
        l.fixedPointIndex = l'.fixedPointIndex ∧ IsCompact {w | l' w = w} := by
  obtain ⟨C, hC, hCV', hKC, ⟨η, hη, hηC⟩, W₂, W₁, hW₂, hW₁⟩ :=
    exists_isCompact_pos_forall_norm_lt hφ hψ hV' l hl hK
  have hψC : ContinuousOn ψ C := hψ.mono fun w hw ↦ (hV'.subset (hCV' hw)).1
  -- A smooth `ψ'` within `η` of `ψ` on `C`: extend `ψ` from `C` by Tietze and smooth it.
  have : TietzeExtension E₁ := TietzeExtension.of_tvs ℝ
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq hC.isClosed ⟨C.domRestrict ψ, hψC.domRestrict⟩
  obtain ⟨ψ', hψ', hψ'Ψ, -⟩ := Ψ.continuous.exists_contDiff_approx 1 continuous_const
    fun _ ↦ hη
  have hΨC (w : E₂) (hw : w ∈ C) : Ψ w = ψ w := by
    simpa using DFunLike.congr_fun hΨ ⟨w, hw⟩
  -- The perturbation is `ρ = ψ' - ψ`.
  have hψρ (w : E₂) : ψ w + (ψ' w - ψ w) = ψ' w := add_sub_cancel _ _
  have hρη (w : E₂) (hw : w ∈ C) : ‖ψ' w - ψ w‖ < η := by
    rw [← hΨC w hw, ← dist_eq_norm]
    exact hψ'Ψ w
  obtain ⟨kv, lv, hkv, hlv, hkeq, hleq, -, hLv⟩ :=
    exists_fixedPointIndex_eq_fixedPointIndex_add hφ hψ hU' hV' k hk l hl hC hCV' hKC hηC
      (ρ := fun w ↦ ψ' w - ψ w) (hψ'.continuous.continuousOn.sub hψC) hρη hW₂ hW₁
  refine ⟨ψ', W₂, W₁, hψ'.differentiable one_ne_zero, fun w hw ↦ ?_, hW₁, kv, lv,
    fun z ↦ (hkv z).trans (hψρ _), fun w ↦ (hlv w).trans (by rw [hψρ]), hkeq, hleq, hLv⟩
  have hwC : w ∈ C := interior_subset (hW₂ ▸ hw)
  rw [mem_preimage, ← hψρ]
  exact (hηC w hwC _ (hρη w hwC)).1

/-- **Commutativity of the fixed-point index.** Let `φ : E₁ → E₂` and `ψ : E₂ → E₁` be
continuous on open sets `U ⊆ E₁` and `V ⊆ E₂`. The composite `ψ ∘ φ` restricts to a map
`k : U' → E₁` on `U' = U ∩ φ⁻¹(V)` and `φ ∘ ψ` to a map `l : V' → E₂` on `V' = V ∩ ψ⁻¹(U)`
(neither need map its domain into itself), and they have the same fixed-point index:
`i(ψ ∘ φ) = i(φ ∘ ψ)`. -/
theorem fixedPointIndex_comp_comm (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ V)
    (hU' : (U' : Set E₁) = (U : Set E₁) ∩ φ ⁻¹' V)
    (hV' : (V' : Set E₂) = (V : Set E₂) ∩ ψ ⁻¹' U) (k : C(U', E₁))
    (hk : ∀ z : U', k z = ψ (φ z)) (l : C(V', E₂)) (hl : ∀ w : V', l w = φ (ψ w)) :
    k.fixedPointIndex = l.fixedPointIndex := by
  by_cases hK : IsCompact {w | l w = w}
  swap
  · have hK' : ¬IsCompact {z | k z = z} := fun h ↦
      hK (isCompact_setOf_apply_eq hφ hU' hV' hk hl h)
    rw [k.fixedPointIndex_of_not_isCompact hK', l.fixedPointIndex_of_not_isCompact hK]
  -- Replace `ψ` by a differentiable `ψ'` on smaller open sets `W₂ ⊆ V` and `W₁ ⊆ U`.
  obtain ⟨ψ', W₂, W₁, hψ', hW₂U, hW₁, k', l', hk', hl', hkk', hll', hK'⟩ :=
    exists_differentiable_fixedPointIndex_eq hφ hψ hU' hV' k hk l hl hK
  have hW₂ : (W₂ : Set E₂) = (W₂ : Set E₂) ∩ ψ' ⁻¹' U := (inter_eq_left.2 hW₂U).symm
  -- Exchanging the roles of the two maps, replace `φ` by a differentiable `φ'` as well.
  obtain ⟨φ', W₁', W₂', hφ', hW₁'W₂, hW₂', l'', k'', hl'', hk'', hll'', hkk'', hK''⟩ :=
    exists_differentiable_fixedPointIndex_eq hψ'.continuous.continuousOn hφ hW₂ hW₁ l' hl' k' hk'
      (isCompact_setOf_apply_eq hψ'.continuous.continuousOn hW₂ hW₁ hl' hk' hK')
  have hW₁' : (W₁' : Set E₁) = (W₁' : Set E₁) ∩ φ' ⁻¹' W₂ := (inter_eq_left.2 hW₁'W₂).symm
  -- Both maps are now differentiable.
  rw [hkk', hll', hkk'', hll'']
  exact fixedPointIndex_comp_comm_of_differentiableOn hφ'.differentiableOn hψ'.differentiableOn
    hW₁' hW₂' k'' hk'' l'' hl''
    (isCompact_setOf_apply_eq hφ'.continuous.continuousOn hW₁' hW₂' hk'' hl'' hK'')

/-- **The fixed-point index is invariant under topological changes of coordinates.** Let `e` be a
homeomorphism from an open set `e.source ⊆ E₁` onto an open set `e.target ⊆ E₂`, and `f : U → E₁`
a continuous map of an open set `U ⊆ E₁`, the restriction of `F : E₁ → E₁`, all of whose fixed
points lie in `e.source`. The conjugate `e ∘ F ∘ e⁻¹` is defined on the open set
`V = e.target ∩ e⁻¹(U ∩ F⁻¹(e.source))`, and its restriction `g` to `V` has the fixed-point index
of `f`. Neither `e` nor `f` needs to be differentiable, and `e` need not preserve orientation. -/
theorem fixedPointIndex_eq_of_openPartialHomeomorph {f : C(U, E₁)} {F : E₁ → E₁}
    (hf : ∀ z : U, f z = F z) {e : OpenPartialHomeomorph E₁ E₂}
    (hfix : ∀ z : U, f z = z → (z : E₁) ∈ e.source)
    (hV : (V : Set E₂) = e.target ∩ e.symm ⁻¹' ((U : Set E₁) ∩ F ⁻¹' e.source)) {g : C(V, E₂)}
    (hg : ∀ w : V, g w = e (F (e.symm w))) : g.fixedPointIndex = f.fixedPointIndex := by
  have hF : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hf)
  -- `f` restricted to `U₁ = U ∩ F⁻¹(e.source)` is `e⁻¹ ∘ (e ∘ F)`, and `g` is `(e ∘ F) ∘ e⁻¹`.
  obtain ⟨U₁, hU₁⟩ : ∃ W : Opens E₁, (W : Set E₁) = (U : Set E₁) ∩ F ⁻¹' e.source :=
    ⟨⟨_, hF.isOpen_inter_preimage U.isOpen e.open_source⟩, rfl⟩
  have hU₁U : U₁ ≤ U := fun z hz ↦ (hU₁.subset hz).1
  have hU₁' : (U₁ : Set E₁) = (U₁ : Set E₁) ∩ (fun z ↦ e (F z)) ⁻¹' e.target :=
    (inter_eq_left.2 fun z hz ↦ e.map_source (hU₁.subset hz).2).symm
  rw [← f.fixedPointIndex_comp_inclusion hU₁U fun z hz ↦ hU₁.superset
    ⟨z.property, by rw [mem_preimage, ← hf, hz]; exact hfix z hz⟩]
  refine (fixedPointIndex_comp_comm (φ := fun z ↦ e (F z)) (V := ⟨e.target, e.open_target⟩)
    (e.continuousOn.comp (hF.mono fun z hz ↦ (hU₁.subset hz).1) fun z hz ↦ (hU₁.subset hz).2)
    e.continuousOn_symm hU₁' (hV.trans (by simp [hU₁])) _ (fun z ↦ ?_) g hg).symm
  -- The inclusion `U₁ → U` does not move points of `E₁`.
  rw [comp_apply, hf]
  exact (e.left_inv (hU₁.subset z.property).2).symm


/-! ### The local index under topological changes of coordinates -/

omit [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
/-- **The fixed points of a conjugate.** If `F` maps a set `W ⊆ e.source` into `e.source` and its
only fixed point in `W` is `x`, then the only fixed point of the conjugate `e ∘ F ∘ e⁻¹` on an open
set `V' ⊆ e(W)` is `e x`. -/
private theorem setOf_apply_eq_eq_singleton_of_openPartialHomeomorph
    {e : OpenPartialHomeomorph E₁ E₂} {W : Set E₁} {F : E₁ → E₁} {x : E₁}
    (hW : ∀ y ∈ W, y ∈ e.source ∧ F y ∈ e.source ∧ (F y = y → y = x)) (hxW : x ∈ W)
    (hFx : F x = x) (hV' : (V' : Set E₂) ⊆ e.target ∩ e.symm ⁻¹' W) {g : C(V', E₂)}
    (hg : ∀ w : V', g w = e (F (e.symm w))) (hxV' : e x ∈ V') :
    {w : V' | g w = w} = {⟨e x, hxV'⟩} := by
  ext w
  have hwt := hV' w.property
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨hys, hfys, hiso⟩ := hW _ hwt.2
    have hFy : F (e.symm w) = e.symm w :=
      e.injOn hfys hys (by rw [← hg, e.right_inv hwt.1]; exact hw)
    exact Subtype.ext (by rw [← e.right_inv hwt.1, hiso hFy])
  · rintro rfl
    rw [mem_ofPred_eq, hg, e.left_inv (hW x hxW).1, hFx]

/-- **The local index under a topological change of coordinates, at an isolated fixed point.**
Suppose that, near the fixed point `x` of `f`, the points `y` lie in `U` and in `e.source`, `e y`
lies in `V`, `f y` lies in `e.source`, `e` conjugates `f` to `g`, and `x` is the only fixed point
of `f`. Then `g` has the local index of `f` at `e x`. -/
private theorem localFixedPointIndex_eq_of_openPartialHomeomorph_of_eventually {f : C(U, E₁)}
    {g : C(V, E₂)} {x : U} (hx : f x = x) {e : OpenPartialHomeomorph E₁ E₂} (hxV : e x ∈ V)
    (h : ∀ᶠ y in 𝓝 (x : E₁), ∃ hyU : y ∈ U, y ∈ e.source ∧ f ⟨y, hyU⟩ ∈ e.source ∧
      ∃ hyV : e y ∈ V, g ⟨e y, hyV⟩ = e (f ⟨y, hyU⟩) ∧ (f ⟨y, hyU⟩ = y → y = x)) :
    g.localFixedPointIndex ⟨e x, hxV⟩ = f.localFixedPointIndex x := by
  obtain ⟨t, ht, hto, hxt⟩ := _root_.eventually_nhds_iff.1 h
  -- `W` is an open neighbourhood of `x` on which all the conditions hold, and `F` extends `f`.
  set W : Opens E₁ := ⟨t, hto⟩
  have hWU : W ≤ U := fun y hy ↦ (ht y hy).1
  set fW : C(W, E₁) := f.comp (inclusion hWU)
  have hfW (z : W) : fW z = f ⟨z, hWU z.property⟩ := rfl
  classical
  let F : E₁ → E₁ := fun y ↦ if hy : y ∈ U then f ⟨y, hy⟩ else y
  have hF (z : W) : fW z = F z := by simp [F, hfW, hWU z.property]
  have hWF (y : E₁) (hy : y ∈ t) : y ∈ e.source ∧ F y ∈ e.source ∧ (F y = y → y = x) := by
    obtain ⟨hyU, hys, hfys, -, -, hiso⟩ := ht y hy
    simpa only [F, hyU, ↓reduceDIte] using ⟨hys, hfys, hiso⟩
  -- On `W`, the only fixed point of `f` is `x`.
  have hfixW : {z : W | fW z = z} = {⟨x, hxt⟩} := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, hiso⟩ := ht z z.property
      exact Subtype.ext (hiso hz)
    rintro rfl
    exact hx
  -- The conjugate of `f` lives on `V₂ = e(W)`, which lies in `V`.
  set V₂ : Opens E₂ := ⟨e.target ∩ e.symm ⁻¹' t, e.isOpen_inter_preimage_symm hto⟩
  have hsymm (w : V₂) : e.symm w ∈ W := w.property.2
  have hV₂V : V₂ ≤ V := fun w hw ↦ by
    obtain ⟨_, _, _, hyV, _⟩ := ht _ hw.2
    simpa [e.right_inv hw.1] using hyV
  set g₂ : C(V₂, E₂) := g.comp (inclusion hV₂V)
  have hg₂ (w : V₂) : g₂ w = e (F (e.symm w)) := by
    obtain ⟨hyU, -, -, hyV, hyconj, -⟩ := ht _ (hsymm w)
    rw [← hF ⟨_, hsymm w⟩, hfW, ← hyconj]
    exact congrArg g (Subtype.ext (e.right_inv w.property.1).symm)
  have hxV₂ : e x ∈ V₂ := ⟨e.map_source (hWF x hxt).1, by simpa [e.left_inv (hWF x hxt).1]⟩
  have hFx : F x = x := by simpa only [F, x.property, ↓reduceDIte] using hx
  -- The indices of `f` on `W` and of its conjugate on `V₂` agree.
  have hW := fixedPointIndex_eq_of_openPartialHomeomorph (f := fW) hF
    (fun z _ ↦ (hWF z z.property).1) (V := V₂) (g := g₂) ?_ hg₂
  · have hfixV₂ :=
      setOf_apply_eq_eq_singleton_of_openPartialHomeomorph hWF hxt hFx subset_rfl hg₂ hxV₂
    rwa [fW.fixedPointIndex_eq_localFixedPointIndex hfixW,
      g₂.fixedPointIndex_eq_localFixedPointIndex hfixV₂, localFixedPointIndex_comp_inclusion,
      localFixedPointIndex_comp_inclusion] at hW
  · ext w
    simp only [Opens.coe_mk, mem_inter_iff, mem_preimage, SetLike.mem_coe, V₂]
    exact ⟨fun hw ↦ ⟨hw.1, hw.2, (hWF _ hw.2).2.1⟩, fun hw ↦ ⟨hw.1, hw.2.1⟩⟩

/-- **The local fixed-point index is invariant under topological changes of coordinates.** Let
`f : U → E₁` and `g : V → E₂` be continuous maps of open sets and `x` a fixed point of `f`. If a
homeomorphism `e` from an open set `e.source ∋ x` of `E₁` onto an open set of `E₂` conjugates `f`
to `g` near `x`, that is `g (e z) = e (f z)` for `z` near `x`, then the local fixed-point index of
`g` at `e x` is that of `f` at `x`. Neither `e` nor `f` needs to be differentiable, and `e` need
not preserve orientation. -/
theorem localFixedPointIndex_eq_of_openPartialHomeomorph {f : C(U, E₁)} {g : C(V, E₂)} {x : U}
    (hx : f x = x) {e : OpenPartialHomeomorph E₁ E₂} (hxe : (x : E₁) ∈ e.source) (hxV : e x ∈ V)
    (hconj : ∀ᶠ z : U in 𝓝 x, ∀ hz : e z ∈ V, g ⟨e z, hz⟩ = e (f z)) :
    g.localFixedPointIndex ⟨e x, hxV⟩ = f.localFixedPointIndex x := by
  -- The conditions of the isolated case, except the isolation, hold near `x`.
  have hfx : ∀ᶠ z : U in 𝓝 x, f z ∈ e.source :=
    f.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [hx]))
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hconj hfx
  have hbase : ∀ᶠ y in 𝓝 (x : E₁), ∀ hyU : y ∈ U, y ∈ e.source ∧ f ⟨y, hyU⟩ ∈ e.source ∧
      ∃ hyV : e y ∈ V, g ⟨e y, hyV⟩ = e (f ⟨y, hyU⟩) := by
    filter_upwards [e.open_source.mem_nhds hxe, (e.continuousAt hxe).preimage_mem_nhds
      (V.isOpen.mem_nhds hxV), hconj, hfx] with y hys hyV hyc hyf hyU
    exact ⟨hys, hyf ⟨y, hyU⟩ rfl, hyV, hyc ⟨y, hyU⟩ rfl hyV⟩
  have hU : ∀ᶠ y in 𝓝 (x : E₁), y ∈ U := U.isOpen.mem_nhds x.property
  -- If `x` is an isolated fixed point of `f`, the isolated case applies.
  have key (hiso : ∀ᶠ y in 𝓝 (x : E₁), ∀ hyU : y ∈ U, f ⟨y, hyU⟩ = y → y = x) :
      g.localFixedPointIndex ⟨e x, hxV⟩ = f.localFixedPointIndex x := by
    refine localFixedPointIndex_eq_of_openPartialHomeomorph_of_eventually hx hxV ?_
    filter_upwards [hU, hbase, hiso] with y hyU hy hyiso
    obtain ⟨hys, hfys, hyV, hyc⟩ := hy hyU
    exact ⟨hyU, hys, hfys, hyV, hyc, hyiso hyU⟩
  by_cases hf : ∀ᶠ z in 𝓝[≠] x, f z ≠ z
  · -- `x` is an isolated fixed point of `f`.
    refine key ?_
    rw [eventually_nhdsWithin_iff, nhds_subtype_eq_comap, Filter.eventually_comap] at hf
    filter_upwards [hf] with y hy hyU hfy
    by_contra hne
    exact hy ⟨y, hyU⟩ rfl (fun h ↦ hne (congrArg Subtype.val h)) hfy
  by_cases hg : ∀ᶠ w in 𝓝[≠] (⟨e x, hxV⟩ : V), g w ≠ w
  · -- `e x` is an isolated fixed point of `g`, so `x` is one of `f`.
    refine key ?_
    rw [eventually_nhdsWithin_iff, nhds_subtype_eq_comap, Filter.eventually_comap] at hg
    filter_upwards [(e.continuousAt hxe).eventually hg, hbase] with y hy hyb hyU hfy
    obtain ⟨hys, -, hyV, hyc⟩ := hyb hyU
    have hfix : g ⟨e y, hyV⟩ = e y := by rw [hyc, hfy]
    by_contra hne
    refine hy ⟨e y, hyV⟩ rfl (fun h ↦ hne (e.injOn hys hxe ?_)) hfix
    exact congrArg Subtype.val h
  -- Otherwise neither fixed point is isolated, and both indices vanish.
  rw [Filter.not_eventually] at hf hg
  rw [g.localFixedPointIndex_of_frequently_eq (hg.mono fun _ h ↦ not_not.1 h),
    f.localFixedPointIndex_of_frequently_eq (hf.mono fun _ h ↦ not_not.1 h)]


/-- **The local fixed-point index is invariant under smooth changes of coordinates.** If a map
`h : E₁ → E₂` with invertible strict derivative at a fixed point `x` of `f` conjugates `f` to `g`
near `x`, that is `g (h z) = h (f z)` for `z` near `x`, then the local fixed-point index of `g` at
`h x` is that of `f` at `x`. This holds whether or not `h` preserves orientation. -/
theorem localFixedPointIndex_eq_of_hasStrictFDerivAt {f : C(U, E₁)} {g : C(V, E₂)} {x : U}
    (hx : f x = x) {h : E₁ → E₂} {A : E₁ ≃L[ℝ] E₂} (hh : HasStrictFDerivAt h (A : E₁ →L[ℝ] E₂) x)
    (hxV : h x ∈ V) (hconj : ∀ᶠ z : U in 𝓝 x, ∀ hz : h z ∈ V, g ⟨h z, hz⟩ = h (f z)) :
    g.localFixedPointIndex ⟨h x, hxV⟩ = f.localFixedPointIndex x := by
  -- By the inverse function theorem, `h` is a homeomorphism near `x`.
  obtain ⟨e, hxe, rfl⟩ : ∃ e : OpenPartialHomeomorph E₁ E₂, (x : E₁) ∈ e.source ∧ ⇑e = h :=
    ⟨_, hh.mem_toOpenPartialHomeomorph_source, hh.toOpenPartialHomeomorph_coe⟩
  exact localFixedPointIndex_eq_of_openPartialHomeomorph hx hxe hxV hconj

end ContinuousMap
