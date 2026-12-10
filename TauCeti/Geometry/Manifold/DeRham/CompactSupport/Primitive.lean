/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.MeasureTheory.Integral.ConnectedComponent

/-!
# The canonical compactly supported primitive of a compactly supported exact one-form

Let `M` be a smooth manifold, not necessarily compact, and `μ` a measure on `M` which is finite on
compact sets and charges every nonempty open set, such as the Liouville measure of a symplectic
form. A compactly supported exact one-form `α`, the differential of a compactly supported smooth
function, has many compactly supported primitives: any two differ by a compactly supported locally
constant function. Such a function vanishes on every connected component of `M` that is not
compact, and is an arbitrary constant on each compact component. So exactly one compactly
supported primitive has integral zero over every compact connected component. This file constructs
it, as a linear map

`S = TauCeti.compactlySupportedPrimitive I μ`

from the compactly supported exact one-forms to the smooth real functions on `M`. Its value `S α`
is a primitive of `α` (`TauCeti.mextDeriv_ofFunction_compactlySupportedPrimitive`) with compact
support (`TauCeti.hasCompactSupport_compactlySupportedPrimitive`) and with integral zero over every
compact connected component
(`TauCeti.setIntegral_connectedComponent_compactlySupportedPrimitive`), and these three properties
characterize it (`TauCeti.eq_compactlySupportedPrimitive_iff`).

The selector is computed component by component, from the restriction of `α` to each component.

* On a compact component `C`, `S α = f - ⨍_C f dμ` for every primitive `f` of `α` on `C`
  (`TauCeti.compactlySupportedPrimitive_apply_eq_sub_setAverage`): the mean is taken over all of
  `C`, wherever `α` is supported in it. In particular, on a compact manifold `S` is the mean-zero
  primitive of `TauCeti.meanZeroPrimitive`
  (`TauCeti.compactlySupportedPrimitive_eq_meanZeroPrimitive`).
* On a noncompact component, `S α` agrees with every compactly supported primitive of `α` there
  (`TauCeti.compactlySupportedPrimitive_apply_eq_of_not_isCompact`); no normalization enters, so
  on a manifold without compact components `S α` is the unique compactly supported primitive and
  does not depend on `μ` (`TauCeti.compactlySupportedPrimitive_eq_of_forall_not_isCompact`).
* On a component where `α` vanishes, `S α` vanishes
  (`TauCeti.compactlySupportedPrimitive_apply_eq_zero`).

For example, on `M = S² ⊔ ℝ²` with `α` supported in the sphere, `S α` is the mean-zero primitive of
`α` on `S²`, extended by zero to the plane. Subtracting instead the mean over a bounded piece of the
sphere would give a different primitive, depending on that piece.

The selector is natural under diffeomorphisms carrying one measure to the other
(`TauCeti.compactlySupportedPrimitive_eq_comp_of_measurePreserving`), so for the Liouville measure
under every symplectomorphism. It picks out a canonical compactly supported Hamiltonian for each
symplectic vector field whose contraction with the symplectic form is the differential of a
compactly supported function, the normalization used for the compactly supported flux and for the
group `Ham_c` of compactly supported Hamiltonian diffeomorphisms.

## Main definitions

* `TauCeti.compactlySupportedPrimitive I μ`: the linear map sending a compactly supported exact
  one-form to its compactly supported primitive with mean zero on every compact connected
  component.

## Main results

* `TauCeti.mextDeriv_ofFunction_compactlySupportedPrimitive`: `d (S α) = α`.
* `TauCeti.hasCompactSupport_compactlySupportedPrimitive`: `S α` has compact support.
* `TauCeti.setIntegral_connectedComponent_compactlySupportedPrimitive`: `S α` has integral zero
  over every compact connected component.
* `TauCeti.eq_compactlySupportedPrimitive_iff`: these three properties characterize `S α`.
* `TauCeti.compactlySupportedPrimitive_apply_eq_sub_setAverage` and
  `TauCeti.compactlySupportedPrimitive_apply_eq_of_not_isCompact`: `S α` on a compact and on a
  noncompact component, from any primitive of `α` there.
* `TauCeti.compactlySupportedPrimitive_eq_meanZeroPrimitive`: on a compact manifold, `S` is the
  mean-zero primitive.
* `TauCeti.compactlySupportedPrimitive_eq_comp_of_measurePreserving`: naturality under
  measure-preserving diffeomorphisms.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (normalized
  Hamiltonian functions and the flux homomorphism).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, "Cohomology with Compact
  Support".
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [MeasurableSpace M] {μ : Measure M}

section Normalize

/-! ### Subtracting the average over compact components -/

variable (μ) in
/-- A function minus its average over the connected component of each point, where that
component is compact. -/
private def normalizeCompact (f : M → ℝ) (x : M) : ℝ :=
  f x - {y | IsCompact (connectedComponent y)}.indicator
    (fun y ↦ ⨍ z in connectedComponent y, f z ∂μ) x

omit [IsManifold I 2 M] in
include I in
private theorem isLocallyConstant_compactCorrection (f : M → ℝ) :
    IsLocallyConstant ({y | IsCompact (connectedComponent y)}.indicator
      fun y ↦ ⨍ z in connectedComponent y, f z ∂μ) :=
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  IsLocallyConstant.of_constant_on_connected_components fun _ _ hy ↦ by
    classical simp only [indicator_apply, mem_ofPred_eq, connectedComponent_eq hy]

omit [IsManifold I 2 M] in
private theorem contMDiff_normalizeCompact {f : M → ℝ} {n : WithTop ℕ∞}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) n f) : ContMDiff I 𝓘(ℝ, ℝ) n (normalizeCompact μ f) :=
  hf.sub (isLocallyConstant_compactCorrection (I := I) f).contMDiff

omit [IsManifold I 2 M] in
private theorem mextDeriv_normalizeCompact (f : M → ℝ) :
    mextDeriv (RoughForm.ofFunction I (normalizeCompact μ f)) =
      mextDeriv (RoughForm.ofFunction I f) := by
  funext x
  refine mextDeriv_ofFunction_eq_of_eventuallyEq_add_const
    (c := -{y | IsCompact (connectedComponent y)}.indicator
      (fun y ↦ ⨍ z in connectedComponent y, f z ∂μ) x) ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (isLocallyConstant_compactCorrection (I := I) (μ := μ) f) x] with y hy
  rw [normalizeCompact, hy, sub_eq_add_neg]

omit [IsManifold I 2 M] in
private theorem setIntegral_normalizeCompact [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] (f : M → ℝ) {x : M} (hx : IsCompact (connectedComponent x)) :
    ∫ y in connectedComponent x, normalizeCompact μ f y ∂μ = 0 := by
  rw [setIntegral_congr_fun isClosed_connectedComponent.measurableSet fun y hy ↦ by
    rw [normalizeCompact, indicator_of_mem (by rwa [mem_ofPred_eq, ← connectedComponent_eq hy])]]
  exact setIntegral_connectedComponent_sub_setAverage hx.measure_lt_top.ne f

omit [IsManifold I 2 M] in
include I in
/-- Subtracting the averages over compact components keeps compact support: a compact set meets
only finitely many components, as the components are open. -/
private theorem hasCompactSupport_normalizeCompact {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (normalizeCompact μ f) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  -- The compact components meeting the support of `f`, as points of `ConnectedComponents M`.
  set F : Set (ConnectedComponents M) :=
    ((↑) '' tsupport f) ∩ {c | IsCompact (((↑) : M → ConnectedComponents M) ⁻¹' {c})}
  have hF : F.Finite :=
    (hf.isCompact.image ConnectedComponents.continuous_coe).finite_of_discrete.subset
      inter_subset_left
  refine .intro' (K := tsupport f ∪ ⋃ c ∈ F, ((↑) : M → ConnectedComponents M) ⁻¹' {c})
    (hf.isCompact.union (hF.isCompact_biUnion fun c hc ↦ hc.2))
    ((isClosed_tsupport f).union (hF.isClosed_biUnion fun c _ ↦
      isClosed_singleton.preimage ConnectedComponents.continuous_coe)) fun x hx ↦ ?_
  simp only [mem_union, not_or, mem_iUnion, exists_prop, not_exists, not_and] at hx
  rw [normalizeCompact, image_eq_zero_of_notMem_tsupport hx.1, zero_sub, neg_eq_zero]
  by_cases hxc : IsCompact (connectedComponent x)
  · rw [indicator_of_mem hxc]
    -- `f` vanishes on the compact component of `x`, which misses the support of `f`.
    rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_, smul_zero]
    by_contra hy'
    have hcx : ((↑) : M → ConnectedComponents M) ⁻¹' {(x : ConnectedComponents M)} =
        connectedComponent x := connectedComponents_preimage_singleton
    refine hx.2 x ⟨⟨y, subset_tsupport f hy', ?_⟩, ?_⟩ rfl
    · rw [ConnectedComponents.coe_eq_coe, ← connectedComponent_eq hy]
    · rwa [mem_ofPred_eq, hcx]
  · exact indicator_of_notMem hxc _

omit [IsManifold I 2 M] [MeasurableSpace M] in
/-- At a point, the differential of the difference of two functions differentiable there vanishes
when their exterior derivatives agree. -/
private theorem mfderiv_sub_eq_zero {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hfg : mextDeriv (RoughForm.ofFunction I f) x = mextDeriv (RoughForm.ofFunction I g) x) :
    mfderiv I 𝓘(ℝ, ℝ) (f - g) x = 0 := by
  rw [mfderiv_sub hf hg]
  ext v
  have h := congrArg (fun φ ↦ φ ![v]) hfg
  simp only [mextDeriv_ofFunction_apply] at h
  exact sub_eq_zero.mpr h

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Two compactly supported differentiable functions with the same differential and the same
integral over every compact connected component are equal: their difference is locally constant,
so it vanishes on the noncompact components by compact support and on the compact ones by the
integral condition. -/
private theorem eq_of_hasCompactSupport_of_mextDeriv_eq {f g : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfg : mextDeriv (RoughForm.ofFunction I f) = mextDeriv (RoughForm.ofFunction I g))
    (hint : ∀ x, IsCompact (connectedComponent x) →
      ∫ y in connectedComponent x, f y ∂μ = ∫ y in connectedComponent x, g y ∂μ) :
    f = g := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have hlc : IsLocallyConstant (f - g) := (hf.sub hg).isLocallyConstant_of_mfderiv_eq_zero
    fun x ↦ mfderiv_sub_eq_zero (hf x) (hg x) (congrFun hfg x)
  funext x
  refine sub_eq_zero.mp ?_
  by_cases hx : IsCompact (connectedComponent x)
  · refine hlc.apply_eq_zero_of_setIntegral_connectedComponent_eq_zero
      (hx.measure_lt_top (μ := μ)).ne ?_
    rw [Pi.sub_def, integral_sub
      (hf.continuous.integrable_of_hasCompactSupport hfc).integrableOn
      (hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn, hint x hx, sub_self]
  · -- On a noncompact component the constant `f - g` lies in the compact support of `f - g`.
    by_contra hne
    refine hx ((hfc.sub hgc).isCompact.of_isClosed_subset isClosed_connectedComponent
      fun y hy ↦ subset_tsupport _ ?_)
    rw [Function.mem_support, hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
      mem_connectedComponent]
    exact hne

end Normalize

section Primitive

/-! ### The compactly supported primitive -/

omit [MeasurableSpace M] in
/-- The compactly supported smooth primitive of a compactly supported exact one-form chosen by
`TauCeti.exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms`. -/
private def compactPrimitive (α : exactCompactlySupportedForms I M 1) : M → ℝ :=
  (exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I
    α.property).choose

omit [MeasurableSpace M] in
private theorem contMDiff_compactPrimitive (α : exactCompactlySupportedForms I M 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (compactPrimitive α) :=
  (exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I
    α.property).choose_spec.1

omit [MeasurableSpace M] in
private theorem hasCompactSupport_compactPrimitive (α : exactCompactlySupportedForms I M 1) :
    HasCompactSupport (compactPrimitive α) :=
  (exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I
    α.property).choose_spec.2.1

omit [MeasurableSpace M] in
private theorem mextDeriv_compactPrimitive (α : exactCompactlySupportedForms I M 1) :
    mextDeriv (RoughForm.ofFunction I (compactPrimitive α)) =
      ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) :=
  (exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I
    α.property).choose_spec.2.2

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- The normalized chosen primitive is the only compactly supported primitive with integral zero
over every compact connected component. -/
private theorem eq_normalizeCompact_compactPrimitive {α : exactCompactlySupportedForms I M 1}
    {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hfc : HasCompactSupport f)
    (hdf : mextDeriv (RoughForm.ofFunction I f) = ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1))
    (hint : ∀ x, IsCompact (connectedComponent x) → ∫ y in connectedComponent x, f y ∂μ = 0) :
    f = normalizeCompact μ (compactPrimitive α) :=
  eq_of_hasCompactSupport_of_mextDeriv_eq hf
    ((contMDiff_normalizeCompact (contMDiff_compactPrimitive α)).mdifferentiable (by simp)) hfc
    (hasCompactSupport_normalizeCompact (I := I) (hasCompactSupport_compactPrimitive α))
    (by rw [hdf, mextDeriv_normalizeCompact, mextDeriv_compactPrimitive])
    fun x hx ↦ by rw [hint x hx, setIntegral_normalizeCompact _ hx]

variable (I μ) in
/-- The **compactly supported primitive** of a compactly supported exact one-form `α`, for a
measure `μ` finite on compact sets and charging every nonempty open set: the unique compactly
supported smooth function `S α` with `d (S α) = α` and with integral zero over every compact
connected component of `M`. If `f` is any compactly supported primitive of `α`, then
`S α = f - ⨍_C f dμ` on each compact component `C`, and `S α = f` on the noncompact components.
The selector `S` is linear. -/
def compactlySupportedPrimitive : exactCompactlySupportedForms I M 1 →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun α := ⟨normalizeCompact μ (compactPrimitive α),
    contMDiff_normalizeCompact (contMDiff_compactPrimitive α)⟩
  map_add' α β := by
    have hα := contMDiff_normalizeCompact (μ := μ) (contMDiff_compactPrimitive α)
    have hβ := contMDiff_normalizeCompact (μ := μ) (contMDiff_compactPrimitive β)
    have hαc := hasCompactSupport_normalizeCompact (I := I) (μ := μ)
      (hasCompactSupport_compactPrimitive α)
    have hβc := hasCompactSupport_normalizeCompact (I := I) (μ := μ)
      (hasCompactSupport_compactPrimitive β)
    refine ContMDiffMap.ext fun x ↦ (congrFun (eq_normalizeCompact_compactPrimitive
      ((hα.add hβ).mdifferentiable (by simp)) (hαc.add hβc) ?_ fun y hy ↦ ?_) x).symm
    · rw [mextDeriv_ofFunction_add (hα.mdifferentiable (by simp)) (hβ.mdifferentiable (by simp)),
        mextDeriv_normalizeCompact, mextDeriv_normalizeCompact, mextDeriv_compactPrimitive,
        mextDeriv_compactPrimitive, Submodule.coe_add, Submodule.coe_add]
    · rw [Pi.add_def, integral_add
        (hα.continuous.integrable_of_hasCompactSupport hαc).integrableOn
        (hβ.continuous.integrable_of_hasCompactSupport hβc).integrableOn,
        setIntegral_normalizeCompact _ hy, setIntegral_normalizeCompact _ hy, add_zero]
  map_smul' c α := by
    have hα := contMDiff_normalizeCompact (μ := μ) (contMDiff_compactPrimitive α)
    have hαc := hasCompactSupport_normalizeCompact (I := I) (μ := μ)
      (hasCompactSupport_compactPrimitive α)
    refine ContMDiffMap.ext fun x ↦ (congrFun (eq_normalizeCompact_compactPrimitive
      (f := c • normalizeCompact μ (compactPrimitive α))
      (((contDiff_const_smul c).comp_contMDiff hα).mdifferentiable (by simp))
      (hαc.smul_left (f := fun _ ↦ c)) ?_ fun y hy ↦ ?_) x).symm
    · rw [RoughForm.ofFunction_smul, mextDeriv_smul, mextDeriv_normalizeCompact,
        mextDeriv_compactPrimitive, Submodule.coe_smul, Submodule.coe_smul]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, setIntegral_normalizeCompact _ hy, mul_zero]

private theorem coe_compactlySupportedPrimitive (α : exactCompactlySupportedForms I M 1) :
    ⇑(compactlySupportedPrimitive I μ α) = normalizeCompact μ (compactPrimitive α) :=
  (rfl)

/-- The compactly supported primitive of `α` is a primitive of `α`: `d (S α) = α`. -/
@[simp]
theorem mextDeriv_ofFunction_compactlySupportedPrimitive (α : exactCompactlySupportedForms I M 1) :
    mextDeriv (RoughForm.ofFunction I (compactlySupportedPrimitive I μ α)) =
      ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) := by
  rw [coe_compactlySupportedPrimitive, mextDeriv_normalizeCompact, mextDeriv_compactPrimitive]

/-- The compactly supported primitive of `α` is a primitive of `α`, as an identity of smooth
forms. -/
theorem mextDerivₗ_ofFunction_compactlySupportedPrimitive
    (α : exactCompactlySupportedForms I M 1) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (compactlySupportedPrimitive I μ α)) = α :=
  Subtype.ext <| by
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction,
      mextDeriv_ofFunction_compactlySupportedPrimitive]

/-- The compactly supported primitive has compact support. -/
theorem hasCompactSupport_compactlySupportedPrimitive (α : exactCompactlySupportedForms I M 1) :
    HasCompactSupport (compactlySupportedPrimitive I μ α) := by
  rw [coe_compactlySupportedPrimitive]
  exact hasCompactSupport_normalizeCompact (I := I) (hasCompactSupport_compactPrimitive α)

/-- The compactly supported primitive has integral zero over every compact connected
component. -/
theorem setIntegral_connectedComponent_compactlySupportedPrimitive
    (α : exactCompactlySupportedForms I M 1) {x : M} (hx : IsCompact (connectedComponent x)) :
    ∫ y in connectedComponent x, compactlySupportedPrimitive I μ α y ∂μ = 0 := by
  rw [coe_compactlySupportedPrimitive]
  exact setIntegral_normalizeCompact _ hx

/-- **The characterization of the compactly supported primitive.** A differentiable function is
the compactly supported primitive of `α` exactly when it is a compactly supported primitive of `α`
with integral zero over every compact connected component. -/
theorem eq_compactlySupportedPrimitive_iff {α : exactCompactlySupportedForms I M 1} {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) :
    f = compactlySupportedPrimitive I μ α ↔ HasCompactSupport f ∧
      mextDeriv (RoughForm.ofFunction I f) = ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) ∧
      ∀ x, IsCompact (connectedComponent x) → ∫ y in connectedComponent x, f y ∂μ = 0 := by
  refine ⟨?_, fun ⟨hfc, hdf, hint⟩ ↦ eq_normalizeCompact_compactPrimitive hf hfc hdf hint⟩
  rintro rfl
  exact ⟨hasCompactSupport_compactlySupportedPrimitive α,
    mextDeriv_ofFunction_compactlySupportedPrimitive α,
    fun _ hx ↦ setIntegral_connectedComponent_compactlySupportedPrimitive α hx⟩

/-- **The compactly supported primitive on a compact component.** Let `C` be a compact connected
component of `M` and `f` a function differentiable on `C` whose differential agrees with `α` on
`C`. Then at a point of `C`, the compactly supported primitive of `α` is `f - ⨍_C f dμ`. The mean
is taken over the whole component, whatever the support of `α`. -/
theorem compactlySupportedPrimitive_apply_eq_sub_setAverage
    {α : exactCompactlySupportedForms I M 1} {f : M → ℝ} {x : M}
    (hx : IsCompact (connectedComponent x))
    (hf : MDifferentiableOn I 𝓘(ℝ, ℝ) f (connectedComponent x))
    (hdf : ∀ y ∈ connectedComponent x, mextDeriv (RoughForm.ofFunction I f) y =
      ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) y) :
    compactlySupportedPrimitive I μ α x = f x - ⨍ y in connectedComponent x, f y ∂μ := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  set S := compactlySupportedPrimitive I μ α
  have hS : MDifferentiable I 𝓘(ℝ, ℝ) S := S.contMDiff.mdifferentiable (by simp)
  -- On the open connected set `C`, the differential of `S - f` vanishes, so `S = f + c` there.
  have hc : ∀ y ∈ connectedComponent x, S y = f y + (S x - f x) := fun y hy ↦ by
    have h := (hS.mdifferentiableOn.sub hf).apply_eq_of_mfderiv_eq_zero isOpen_connectedComponent
      isPreconnected_connectedComponent (fun z hz ↦ mfderiv_sub_eq_zero (hS z)
        (hf.mdifferentiableAt (isOpen_connectedComponent.mem_nhds hz))
        (by rw [mextDeriv_ofFunction_compactlySupportedPrimitive, hdf z hz]))
      hy mem_connectedComponent
    simp only [Pi.sub_apply] at h
    linarith
  have hmeas := isClosed_connectedComponent (x := x).measurableSet
  have h0 := setIntegral_connectedComponent_compactlySupportedPrimitive (μ := μ) α hx
  rw [setIntegral_congr_fun hmeas hc, integral_add
    (hf.continuousOn.integrableOn_compact' hx hmeas) (integrableOn_const hx.measure_lt_top.ne),
    setIntegral_const, smul_eq_mul] at h0
  have hpos : μ.real (connectedComponent x) ≠ 0 :=
    (measureReal_ne_zero_iff hx.measure_lt_top.ne).2 <|
      isOpen_connectedComponent.measure_ne_zero μ ⟨x, mem_connectedComponent⟩
  rw [setAverage_eq, smul_eq_mul, eq_neg_of_add_eq_zero_left h0, mul_neg,
    inv_mul_cancel_left₀ hpos]
  ring

/-- **The compactly supported primitive on a noncompact component.** Let `f` be a compactly
supported function, differentiable on a noncompact connected component `C` of `M`, whose
differential agrees with `α` on `C`. Then the compactly supported primitive of `α` agrees with `f`
on `C`: no normalization enters on a noncompact component. -/
theorem compactlySupportedPrimitive_apply_eq_of_not_isCompact
    {α : exactCompactlySupportedForms I M 1} {f : M → ℝ} {x : M}
    (hx : ¬IsCompact (connectedComponent x))
    (hf : MDifferentiableOn I 𝓘(ℝ, ℝ) f (connectedComponent x)) (hfc : HasCompactSupport f)
    (hdf : ∀ y ∈ connectedComponent x, mextDeriv (RoughForm.ofFunction I f) y =
      ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) y) :
    compactlySupportedPrimitive I μ α x = f x := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  set S := compactlySupportedPrimitive I μ α
  have hS : MDifferentiable I 𝓘(ℝ, ℝ) S := S.contMDiff.mdifferentiable (by simp)
  have h := (hS.mdifferentiableOn.sub hf).eqOn_zero_of_hasCompactSupport isOpen_connectedComponent
    isPreconnected_connectedComponent (fun z hz ↦ mfderiv_sub_eq_zero (hS z)
      (hf.mdifferentiableAt (isOpen_connectedComponent.mem_nhds hz))
      (by rw [mextDeriv_ofFunction_compactlySupportedPrimitive, hdf z hz]))
    ((hasCompactSupport_compactlySupportedPrimitive α).sub hfc)
    (by rwa [isClosed_connectedComponent.closure_eq]) mem_connectedComponent
  exact sub_eq_zero.mp h

/-- The compactly supported primitive of `α` vanishes on every connected component on which `α`
vanishes. -/
theorem compactlySupportedPrimitive_apply_eq_zero {α : exactCompactlySupportedForms I M 1}
    {x : M}
    (hα : ∀ y ∈ connectedComponent x, ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) y = 0) :
    compactlySupportedPrimitive I μ α x = 0 := by
  have hdf : ∀ y ∈ connectedComponent x,
      mextDeriv (RoughForm.ofFunction I (0 : M → ℝ)) y =
        ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) y := fun y hy ↦ by
    rw [mextDeriv_ofFunction_zero, hα y hy, Pi.zero_apply]
  by_cases hx : IsCompact (connectedComponent x)
  · rw [compactlySupportedPrimitive_apply_eq_sub_setAverage (f := 0) hx mdifferentiableOn_const
      hdf]
    simp
  · exact compactlySupportedPrimitive_apply_eq_of_not_isCompact (f := 0) hx
      mdifferentiableOn_const HasCompactSupport.zero hdf

/-- **Without compact components, the compactly supported primitive is unique.** If no connected
component of `M` is compact, every compactly supported differentiable primitive of `α` is the
compactly supported primitive of `α`; in particular the latter does not depend on `μ`. -/
theorem compactlySupportedPrimitive_eq_of_forall_not_isCompact
    (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {α : exactCompactlySupportedForms I M 1}
    {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hfc : HasCompactSupport f)
    (hdf : mextDeriv (RoughForm.ofFunction I f) = ((α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1)) :
    ⇑(compactlySupportedPrimitive I μ α) = f :=
  ((eq_compactlySupportedPrimitive_iff hf).2 ⟨hfc, hdf, fun x hx ↦ (hM x hx).elim⟩).symm

/-- **On a compact manifold the compactly supported primitive is the mean-zero primitive.** Every
connected component of a compact manifold is compact, so the compactly supported primitive of `α`
is the primitive with integral zero over every component. -/
theorem compactlySupportedPrimitive_eq_meanZeroPrimitive [CompactSpace M]
    (α : exactCompactlySupportedForms I M 1) :
    compactlySupportedPrimitive I μ α =
      meanZeroPrimitive I μ ⟨α, exactCompactlySupportedForms_le_exactForms I 1 α.property⟩ := by
  have hS := (compactlySupportedPrimitive I μ α).contMDiff.mdifferentiable (n := ∞) (by simp)
  refine ContMDiffMap.ext fun x ↦ congrFun ((eq_meanZeroPrimitive_iff hS).2
    ⟨mextDeriv_ofFunction_compactlySupportedPrimitive α, fun y ↦ ?_⟩) x
  exact setIntegral_connectedComponent_compactlySupportedPrimitive α
    isClosed_connectedComponent.isCompact

/-- The compactly supported primitive determines the form: `S` is injective. -/
theorem compactlySupportedPrimitive_injective :
    Function.Injective (compactlySupportedPrimitive I μ) := by
  intro α β h
  refine Subtype.ext <| Subtype.ext ?_
  rw [← mextDeriv_ofFunction_compactlySupportedPrimitive (μ := μ) α,
    ← mextDeriv_ofFunction_compactlySupportedPrimitive (μ := μ) β, h]

end Primitive

section Naturality

/-! ### Naturality -/

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 2 N] [MeasurableSpace N] {ν : Measure N}
  [BorelSpace M] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  [BorelSpace N] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- **Naturality of the compactly supported primitive.** Let `Φ : M → N` be a diffeomorphism
carrying the measure `μ` to `ν`. If the compactly supported exact form `β` on `M` is the pullback
`Φ^* α` of a compactly supported exact form `α` on `N`, then the compactly supported primitive of
`β` is the compactly supported primitive of `α` composed with `Φ`. -/
theorem compactlySupportedPrimitive_eq_comp_of_measurePreserving (Φ : M ≃ₘ⟮I, J⟯ N)
    (hΦ : MeasurePreserving Φ μ ν) {α : exactCompactlySupportedForms J N 1}
    {β : exactCompactlySupportedForms I M 1}
    (hβ : ((β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      mpullback I J Φ ((α : SmoothForm J N ℝ 1) : RoughForm J N ℝ 1)) :
    ⇑(compactlySupportedPrimitive I μ β) = compactlySupportedPrimitive J ν α ∘ Φ := by
  have hS := (compactlySupportedPrimitive J ν α).contMDiff.mdifferentiable (n := ∞) (by simp)
  have hΦd : MDifferentiable I J Φ := Φ.contMDiff.mdifferentiable (by simp)
  have hC (x : M) : Φ '' connectedComponent x = connectedComponent (Φ x) := by
    simpa [connectedComponentIn_univ, image_univ_of_surjective Φ.surjective] using
      Φ.toHomeomorph.image_connectedComponentIn (mem_univ x)
  refine ((eq_compactlySupportedPrimitive_iff (hS.comp hΦd)).mpr
    ⟨(hasCompactSupport_compactlySupportedPrimitive α).comp_homeomorph Φ.toHomeomorph, ?_,
      fun x hx ↦ ?_⟩).symm
  · rw [hβ, ← mpullback_mextDeriv_ofFunction hΦd hS,
      mextDeriv_ofFunction_compactlySupportedPrimitive]
  · simp only [Function.comp_apply]
    rw [← hΦ.setIntegral_image_emb Φ.toHomeomorph.measurableEmbedding, hC,
      setIntegral_connectedComponent_compactlySupportedPrimitive]
    rw [← hC]
    exact hx.image Φ.continuous

end Naturality

end TauCeti
