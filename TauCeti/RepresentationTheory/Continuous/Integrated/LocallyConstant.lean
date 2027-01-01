/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Involution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.ContinuousMap
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Locally constant functions acting on a Banach representation

Let `π` be a strongly continuous representation of a topological group `G` on a Banach space `V`
and `m` a measure on `G` that is finite on compact sets. A locally constant function `f` with
compact support acts on `V` by `π(f) v = ∫ g, f g • π g v ∂m`. The representation need not be
smooth, that is, the stabilizers of vectors need not be open; if it is, then `π(f)` is the operator
`TauCeti.HaarMeasureWithValues.integratedAction` of the Hecke algebra for `G` Hausdorff and `m` left
invariant, by `TauCeti.HaarMeasureWithValues.integratedAction_ofMeasureRCLike_apply`.

If `m` is left invariant and `J` is a compact open subgroup of nonzero volume, then the normalized
indicator `e_J = m(J)⁻¹ 1_J` acts by a projection of `V` onto the space `V^J` of `J`-fixed vectors.
If `G` is locally profinite and `m` is a Haar measure, then `π(e_J) v` is arbitrarily close to a
given vector `v` for some `J`. Hence, for `G` locally profinite, the vectors fixed by some compact
open subgroup are dense.

## Main definitions

* `ContRepresentation.locallyConstantIntegratedOperator π hπ m`: the integrated operator
  `f ↦ π(f)`, a linear map from `C_c^∞(G, 𝕜)` to the bounded operators on `V`.

## Main results

* `ContRepresentation.locallyConstantIntegratedOperator_convolution`: `π(f ⋆ f') = π(f) ∘ π(f')`
  for `G` Hausdorff and `m` left invariant.
* `ContRepresentation.isProj_locallyConstantIntegratedOperator_normalizedIndicator`: `π(e_J)` is a
  projection onto `V^J`, for `m` left invariant and `m(J)` nonzero.
* `ContRepresentation.IsUnitary.adjoint_locallyConstantIntegratedOperator`: `π(f)† = π(f^*)` for
  unitary `π` and inversion-invariant `m`.
* `ContRepresentation.IsUnitary.locallyConstantIntegratedOperator_normalizedIndicator`:
  for unitary `π` and left-invariant `m`, the projection `π(e_J)` is orthogonal.
* `ContRepresentation.exists_norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_lt`:
  for `G` locally profinite and `m` a Haar measure, `π(e_J) v` is as close to `v` as we like for
  some `J`.
* `ContRepresentation.locallyConstantIntegratedOperator_apply_mem_invariants`: for `m` left
  invariant, `π(f)` takes values in `V^K` if `f` is left invariant under a subgroup `K`.
* `ContRepresentation.locallyConstantIntegratedOperator_normalizedIndicator_comp`,
  `ContRepresentation.locallyConstantIntegratedOperator_comp_normalizedIndicator`:
  for `m` left invariant and `m(J)` nonzero, `π(e_J) ∘ π(f) = π(f)` if `f` is left invariant under
  `J`, and `π(f) ∘ π(e_J) = π(f)` if `f` is right invariant under `J` and `G` is Hausdorff.
* `ContRepresentation.exists_locallyConstantIntegratedOperator_apply_ne_zero`: for `G` locally
  profinite and `m` a Haar measure, no nonzero vector is annihilated by every `π(f)`. So some
  `π(f)` is nonzero if `V ≠ 0`
  (`exists_mem_range_toCompactlySupportedContinuousMap_integratedOperatorCc_ne_zero`).
* `ContRepresentation.dense_setOf_exists_isCompact_mem_invariants_restrict`: the vectors fixed by
  some compact open subgroup are dense if `G` is locally profinite.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
-/

public section

noncomputable section

open LocallyConstant MeasureTheory Set TauCeti Topology

namespace ContRepresentation

section Basic

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [CompleteSpace V] (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (m : Measure G) [IsFiniteMeasureOnCompacts m]

/-- The **integrated operator** of a strongly continuous representation on a Banach space for
locally constant functions with compact support: `π(f) v = ∫ g, f g • π g v ∂m`. -/
def locallyConstantIntegratedOperator : compactlySupported 𝕜 G 𝕜 →ₗ[𝕜] V →L[𝕜] V :=
  integratedOperatorCc π hπ m ∘ₗ compactlySupported.toCompactlySupportedContinuousMap 𝕜 G 𝕜

/-- The integrated operator of a locally constant function is that of the underlying compactly
supported continuous function. -/
theorem locallyConstantIntegratedOperator_eq_integratedOperatorCc
    (f : compactlySupported 𝕜 G 𝕜) :
    locallyConstantIntegratedOperator π hπ m f =
      integratedOperatorCc π hπ m
        (compactlySupported.toCompactlySupportedContinuousMap 𝕜 G 𝕜 f) :=
  (rfl)

/-- The integrated operator is integration of the orbit against the function. -/
theorem locallyConstantIntegratedOperator_apply (f : compactlySupported 𝕜 G 𝕜) (v : V) :
    locallyConstantIntegratedOperator π hπ m f v =
      ∫ g, (f : LocallyConstant G 𝕜) g • π g v ∂m := by
  simp [locallyConstantIntegratedOperator_eq_integratedOperatorCc, integratedOperatorCc_apply]

/-- `‖π(f)‖ ≤ C * ∫ ‖f‖ dm` when `‖π g‖ ≤ C` on a set containing the support of `f`. -/
theorem norm_locallyConstantIntegratedOperator_le (f : compactlySupported 𝕜 G 𝕜) {K : Set G}
    (hK : tsupport (f : LocallyConstant G 𝕜) ⊆ K) {C : ℝ}
    (hC : ∀ g ∈ K, ‖(π g : V →L[𝕜] V)‖ ≤ C) :
    ‖locallyConstantIntegratedOperator π hπ m f‖ ≤
      C * ∫ g, ‖(f : LocallyConstant G 𝕜) g‖ ∂m := by
  simpa [locallyConstantIntegratedOperator_eq_integratedOperatorCc] using
    norm_integratedOperatorCc_le π hπ m
      (compactlySupported.toCompactlySupportedContinuousMap 𝕜 G 𝕜 f) (by simpa using hK) hC

end Basic

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedSpace ℝ V] [CompleteSpace V] (π : ContRepresentation 𝕜 G V)
  (hπ : ∀ v, Continuous fun g ↦ π g v) (m : Measure G) [IsFiniteMeasureOnCompacts m]
  [m.IsMulLeftInvariant]

/-- **Convolution acts by composition**: `π(f ⋆ f') = π(f) ∘ π(f')`. -/
theorem locallyConstantIntegratedOperator_convolution [T2Space G]
    (f f' : compactlySupported 𝕜 G 𝕜) :
    locallyConstantIntegratedOperator π hπ m
        ((HaarMeasureWithValues.ofMeasureRCLike 𝕜 m).convolution f f') =
      locallyConstantIntegratedOperator π hπ m f ∘L
        locallyConstantIntegratedOperator π hπ m f' := by
  simp only [locallyConstantIntegratedOperator_eq_integratedOperatorCc]
  exact integratedOperatorCc_eq_comp_of_mconvolution π hπ m fun g ↦ by
    simp [HaarMeasureWithValues.convolution_ofMeasureRCLike_apply, mconvolution_def]

variable {J : OpenSubgroup G} {hJ : IsCompact (J : Set G)}
  (h : IsUnit (HaarMeasureWithValues.ofMeasureRCLike 𝕜 m (J.toCompactOpens hJ)))

/-- The normalized indicator of `J` acts by averaging over `J`: `π(e_J) v = ⨍ g in J, π g v ∂m`. -/
theorem locallyConstantIntegratedOperator_normalizedIndicator_apply (v : V) :
    locallyConstantIntegratedOperator π hπ m
        (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported v =
      ⨍ g in J, π g v ∂m := by
  have hind (g : G) : (J : Set G).indicator (fun _ ↦ (↑h.unit⁻¹ : 𝕜)) g • π g v =
      (J : Set G).indicator (fun g ↦ (↑h.unit⁻¹ : 𝕜) • π g v) g := by
    by_cases hg : g ∈ (J : Set G) <;> simp [hg]
  have hunit : (↑h.unit⁻¹ : 𝕜) = ((m.real J)⁻¹ : ℝ) := by simp
  simp only [locallyConstantIntegratedOperator_apply, HeckeAlgebra.normalizedIndicator_apply, hind]
  rw [integral_indicator J.isOpen.measurableSet, integral_smul, setAverage_eq, hunit,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- For a left invariant measure, if `f` is left invariant under a subgroup `K`, then `π(f)` takes
values in the `K`-fixed vectors. -/
theorem locallyConstantIntegratedOperator_apply_mem_invariants {K : Subgroup G}
    {f : compactlySupported 𝕜 G 𝕜}
    (hf : ∀ u ∈ K, ∀ x, (f : LocallyConstant G 𝕜) (u * x) = (f : LocallyConstant G 𝕜) x) (v : V) :
    locallyConstantIntegratedOperator π hπ m f v ∈ (π.restrict K.subtype).invariants := by
  simp only [mem_invariants_restrict, locallyConstantIntegratedOperator_eq_integratedOperatorCc]
  exact fun u hu ↦ apply_integratedOperatorCc_eq_self π hπ m (measurePreserving_mul_left m u)
    (fun g ↦ by simpa using hf u hu g) v

/-- **The normalized indicator of `J` acts by a projection onto the `J`-fixed vectors.** -/
theorem isProj_locallyConstantIntegratedOperator_normalizedIndicator :
    LinearMap.IsProj (π.restrict (J : Subgroup G).subtype).invariants
      (locallyConstantIntegratedOperator π hπ m
        (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported) where
  map_mem := locallyConstantIntegratedOperator_apply_mem_invariants π hπ m fun _ hu g ↦
    HeckeAlgebra.normalizedIndicator_apply_mul_left h hu g
  map_id v hv := by
    rw [mem_invariants_restrict] at hv
    rw [locallyConstantIntegratedOperator_normalizedIndicator_apply,
      setAverage_congr_fun J.isOpen.measurableSet (.of_forall hv)]
    exact setAverage_const (J.coe_toCompactOpens hJ ▸
      HaarMeasureWithValues.measure_ne_zero_of_isUnit_ofMeasureRCLike h) hJ.measure_lt_top.ne v

/-- For a left invariant measure with `m(J)` nonzero, if `f` is left invariant under `J`, then
`π(e_J) ∘ π(f) = π(f)`. -/
theorem locallyConstantIntegratedOperator_normalizedIndicator_comp
    {f : compactlySupported 𝕜 G 𝕜}
    (hf : ∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (u * x) = (f : LocallyConstant G 𝕜) x) :
    locallyConstantIntegratedOperator π hπ m
        (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported ∘L
      locallyConstantIntegratedOperator π hπ m f = locallyConstantIntegratedOperator π hπ m f := by
  ext v
  exact (isProj_locallyConstantIntegratedOperator_normalizedIndicator π hπ m h).map_id _
    (locallyConstantIntegratedOperator_apply_mem_invariants π hπ m hf v)

/-- For a left invariant measure with `m(J)` nonzero, if `f` is right invariant under `J`, then
`π(f) ∘ π(e_J) = π(f)`. -/
theorem locallyConstantIntegratedOperator_comp_normalizedIndicator [T2Space G]
    {f : compactlySupported 𝕜 G 𝕜}
    (hf : ∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (x * u) = (f : LocallyConstant G 𝕜) x) :
    locallyConstantIntegratedOperator π hπ m f ∘L locallyConstantIntegratedOperator π hπ m
        (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported =
      locallyConstantIntegratedOperator π hπ m f := by
  rw [← locallyConstantIntegratedOperator_convolution]
  congr 1
  simpa using congr(HeckeAlgebra.toCompactlySupported
    $((HeckeAlgebra.mul_normalizedIndicator_eq_iff h (.ofCompactlySupported f)).2
      (by simpa using hf)))

/-- If `J` moves `v` by at most `ε`, then so does the projection `π(e_J)`. -/
theorem norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_le {v : V} {ε : ℝ}
    (hε : ∀ g ∈ J, ‖π g v - v‖ ≤ ε) :
    ‖locallyConstantIntegratedOperator π hπ m
      (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported v - v‖ ≤ ε := by
  rw [locallyConstantIntegratedOperator_normalizedIndicator_apply, ← mem_closedBall_iff_norm]
  exact (convex_closedBall v ε).set_average_mem Metric.isClosed_closedBall
    (J.coe_toCompactOpens hJ ▸
      HaarMeasureWithValues.measure_ne_zero_of_isUnit_ofMeasureRCLike h) hJ.measure_lt_top.ne
    (ae_restrict_of_forall_mem J.isOpen.measurableSet fun g hg ↦
      mem_closedBall_iff_norm.2 (hε g hg))
    ((hπ v).continuousOn.integrableOn_compact' hJ J.isOpen.measurableSet)

end Group

section Nonarchimedean

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [CompleteSpace V] (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- **Approximation by the projections.** For a Haar measure on a locally profinite group and a
vector `v`, `π(e_J) v` is arbitrarily close to `v` for some compact open subgroup `J`. -/
theorem exists_norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_lt
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] (v : V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)),
      ‖locallyConstantIntegratedOperator π hπ m (HeckeAlgebra.normalizedIndicator _ J hJ
        (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 m J hJ)).toCompactlySupported v
          - v‖ < ε := by
  obtain ⟨J', hJ'⟩ := NonarchimedeanGroup.is_nonarchimedean _ <|
    (hπ v).continuousAt.preimage_mem_nhds (x := 1)
      (by simpa using Metric.closedBall_mem_nhds v (half_pos hε))
  obtain ⟨J, hJ, hJJ'⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup J'
  exact ⟨J, hJ, (norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_le π hπ m _
    fun g hg ↦ mem_closedBall_iff_norm.1 (hJ' (hJJ' hg))).trans_lt (half_lt_self hε)⟩

/-- **Nondegeneracy.** For a Haar measure on a locally profinite group, no nonzero vector is
annihilated by every `π(f)` with `f` locally constant. -/
theorem exists_locallyConstantIntegratedOperator_apply_ne_zero [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] {v : V} (hv : v ≠ 0) :
    ∃ f : compactlySupported 𝕜 G 𝕜, locallyConstantIntegratedOperator π hπ m f v ≠ 0 := by
  obtain ⟨J, hJ, h⟩ := exists_norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_lt π hπ
    m v (norm_pos_iff.2 hv)
  by_contra! h0
  simp [h0] at h

/-- For a Haar measure on a locally profinite group and `V ≠ 0`, some locally constant function in
`C_c(G, 𝕜)` acts by a nonzero operator. -/
theorem exists_mem_range_toCompactlySupportedContinuousMap_integratedOperatorCc_ne_zero
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] [Nontrivial V] :
    ∃ f ∈ LinearMap.range (compactlySupported.toCompactlySupportedContinuousMap 𝕜 G 𝕜),
      integratedOperatorCc π hπ m f ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := exists_locallyConstantIntegratedOperator_apply_ne_zero π hπ m hv
  exact ⟨_, ⟨f, rfl⟩, fun h ↦ hf (by
    rw [locallyConstantIntegratedOperator_eq_integratedOperatorCc, h, zero_apply])⟩

include hπ in
/-- **Vectors of finite level are dense**: in a strongly continuous representation of a locally
profinite group on a Banach space, the vectors fixed by some compact open subgroup are dense. -/
theorem dense_setOf_exists_isCompact_mem_invariants_restrict :
    Dense {v : V | ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧
      v ∈ (π.restrict (J : Subgroup G).subtype).invariants} := by
  borelize G
  refine fun v ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨J, hJ, h⟩ := exists_norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_lt π hπ
    Measure.haar v hε
  exact ⟨_, ⟨J, hJ, (isProj_locallyConstantIntegratedOperator_normalizedIndicator π hπ
    Measure.haar _).map_mem v⟩, by rwa [dist_comm, dist_eq_norm]⟩

end Nonarchimedean

section Unitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [CompleteSpace V]
  {π : ContRepresentation 𝕜 G V}

/-- **The adjoint of an integrated operator.** For a unitary representation and an
inversion-invariant measure, `π(f)† = π(f^*)` with `f^* g = conj (f g⁻¹)`. -/
theorem IsUnitary.adjoint_locallyConstantIntegratedOperator [ContinuousInv G]
    [OpensMeasurableSpace G] [MeasurableInv G] (hu : IsUnitary π)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (m : Measure G) [IsFiniteMeasureOnCompacts m]
    [m.IsInvInvariant] (f : compactlySupported 𝕜 G 𝕜) :
    ContinuousLinearMap.adjoint (locallyConstantIntegratedOperator π hπ m f) =
      locallyConstantIntegratedOperator π hπ m (compactlySupported.involution 𝕜 G f) := by
  simp only [locallyConstantIntegratedOperator_eq_integratedOperatorCc]
  exact hu.adjoint_integratedOperatorCc m hπ fun g ↦ by simp

/-- In a unitary representation, the normalized indicator of a compact open subgroup `J` acts by the
orthogonal projection onto the `J`-fixed vectors. -/
theorem IsUnitary.locallyConstantIntegratedOperator_normalizedIndicator
    [IsTopologicalGroup G] [BorelSpace G] (hu : IsUnitary π)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (m : Measure G) [IsFiniteMeasureOnCompacts m]
    [m.IsMulLeftInvariant] {J : OpenSubgroup G}
    {hJ : IsCompact (J : Set G)}
    (h : IsUnit (HaarMeasureWithValues.ofMeasureRCLike 𝕜 m (J.toCompactOpens hJ)))
    [(π.restrict (J : Subgroup G).subtype).invariants.HasOrthogonalProjection] :
    locallyConstantIntegratedOperator π hπ m
        (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported =
      (π.restrict (J : Subgroup G).subtype).invariants.starProjection := by
  have hP := isProj_locallyConstantIntegratedOperator_normalizedIndicator π hπ m h
  refine ContinuousLinearMap.ext fun v ↦
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hP.map_mem v) fun w hw ↦ ?_).symm
  rw [mem_invariants_restrict] at hw
  have hinner : ∀ g ∈ (J : Set G), inner 𝕜 w (π g v) = inner 𝕜 w v := fun g hg ↦ by
    conv_lhs => rw [← hw g hg, hu.inner_map_map]
  have hw' : inner 𝕜 w (locallyConstantIntegratedOperator π hπ m
      (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported v) = inner 𝕜 w v := calc
    _ = inner 𝕜 w (⨍ g in J, π g v ∂m) := by
      rw [locallyConstantIntegratedOperator_normalizedIndicator_apply]
    _ = ⨍ g in J, inner 𝕜 w (π g v) ∂m := by
      simpa only [innerSL_apply_apply] using ((innerSL 𝕜 w).average_comp_comm
        ((hπ v).continuousOn.integrableOn_compact' hJ J.isOpen.measurableSet)).symm
    _ = ⨍ _ in J, inner 𝕜 w v ∂m :=
      setAverage_congr_fun J.isOpen.measurableSet (.of_forall hinner)
    _ = inner 𝕜 w v := setAverage_const (J.coe_toCompactOpens hJ ▸
      HaarMeasureWithValues.measure_ne_zero_of_isUnit_ofMeasureRCLike h) hJ.measure_lt_top.ne _
  rw [inner_eq_zero_symm, inner_sub_right, hw', sub_self]

end Unitary

end ContRepresentation
