/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.UniqueContinuation
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.EulerClass
public import TauCeti.Topology.VectorBundle.Complex.Structure.SmulI
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.AntiCauchyRiemann

/-!
# The zero count for the kernel of the formal adjoint of a real Cauchy–Riemann operator

Let `L` be a smooth complex line bundle over a compact Riemann surface `M`, `D` a smooth real
Cauchy–Riemann operator on `L`, and `D*` its formal adjoint on `(0,1)`-forms with values in `L`,
for compatible metrics and a smooth connection. This file proves the zero count for the kernel of
`D*`: a smooth `(0,1)`-form `η` with `D* η = 0` and finitely many zeros has at most
`-(c₁(L)[M] + χ(M))` zeros
(`TauCeti.IsRealCauchyRiemannOperator.`
`ncard_le_neg_evalFundamentalClass_add_eulerChar_of_mem_kerFormalAdjoint`).
On a connected `M` with `c₁(L)[M] + χ(M) > 0` the kernel of `D*` is therefore zero
(`TauCeti.IsRealCauchyRiemannOperator.`
`eq_zero_of_evalFundamentalClass_add_eulerChar_pos_of_mem_kerFormalAdjoint`).
Since the kernel of `D*` is the cokernel of `D`, this is the surjectivity half of the vanishing
theorem for line bundles (McDuff–Salamon, Theorem C.1.10 (iii)); the injectivity half is
`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg`.

The number `c₁(L)[M] + χ(M)` is the first Chern number of the complex line bundle `Λ^{0,1} ⊗ L` of
`(0,1)`-forms with values in `L`
(`TauCeti.evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule`),
of which `η` is a section. In a chart `i` of a finite bundle atlas, the values `r = ηᵢ(1)` at `1` of
the readings of `η` solve the Cauchy–Riemann inequality `‖∂r‖ ≤ C ‖r‖` for the complex-linear
Wirtinger derivative `∂`
(`TauCeti.FiniteBundleAtlas.`
`norm_complexLinearPartL_fderiv_coord_apply_one_le_of_mem_kerFormalAdjoint`),
so the zero count for sections solving such an inequality
(`TauCeti.VectorBundleOrientation.`
`ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le`)
applies once `η` is read in trivializations of `Λ^{0,1} ⊗ L` in which its readings are `r`, up to a
constant factor. That zero count is stated for bundles with model fibre `ℂ`, while the bundle of
`(0,1)`-forms is built with the model fibre `Fin 1 → ℂ`. So the proof

* views `Λ^{0,1} ⊗ L` as the complex vector bundle with model fibre `ℂ` of its complex structure,
  multiplication by `i` (`TauCeti.Bundle.ContinuousComplexStructure.smulI`), which has the same
  Euler class (`TauCeti.Bundle.ContinuousComplexStructure.complexEulerClass_fiber_smulI`);
* trivializes it over the domain of chart `i` by the coordinate along the chart frame form
  `TauCeti.FiniteBundleAtlas.zeroOneFrame`, the `(0,1)`-form reading as `w ↦ conj w • b` for a fixed
  `b ≠ 0`, so that a `(0,1)`-form reads as `b⁻¹ r`; these trivializations are complex linear and so
  carry the complex orientation to the standard orientation of `ℂ`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.`
  `ncard_le_neg_evalFundamentalClass_add_eulerChar_of_mem_kerFormalAdjoint`: the zero count for
  the kernel of `D*`.
* `TauCeti.IsRealCauchyRiemannOperator.`
  `eq_zero_of_evalFundamentalClass_add_eulerChar_pos_of_mem_kerFormalAdjoint`: the kernel of `D*`
  vanishes when `c₁(L)[M] + χ(M) > 0`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (iii) and its proof (p. 603).
-/

public section

noncomputable section

open Bundle Module Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas Bundle.ContinuousComplexStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealAdjointZeroCount : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)]

/-! ### The bundle of `(0,1)`-forms with model fibre `ℂ` -/

/-- The index type of the model fibre of `Λ^{0,1} ⊗ L`, which has a single element. -/
private abbrev Idx : Type := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ)

private local instance instUniqueIdx : Unique Idx :=
  (finCongr (by simp [Complex.finrank_real_complex] : finrank ℝ ℂ / 2 * finrank ℂ ℂ = 1)).unique

/-- The model fibre of the bundle of `(0,1)`-forms with values in `L`. -/
private abbrev Model : Type := Idx → ℂ

variable (L) in
/-- The fibres of the bundle `Λ^{0,1} ⊗ L` of `(0,1)`-forms with values in `L`. -/
private abbrev Fib (x : M) : Type := (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x

private local instance instTopologicalSpaceFib : TopologicalSpace (TotalSpace Model (Fib L)) :=
  subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Model)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L))

private local instance instFiberBundleFib : FiberBundle Model (Fib L) :=
  (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := L) ∞ le_rfl

private local instance instVectorBundleFib : VectorBundle ℂ Model (Fib L) :=
  (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := L) ∞ le_rfl

private local instance instVectorBundleRealFib : VectorBundle ℝ Model (Fib L) :=
  VectorBundle.restrictScalars ℝ ℂ Model (Fib L)

private local instance instFactFinrankModel : Fact (finrank ℝ Model = 2 * finrank ℂ ℂ) :=
  ⟨by rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]⟩

private local instance instContinuousSMulFib (b : M) : ContinuousSMul ℂ (Fib L b) :=
  VectorBundle.continuousSMul ℂ (F := Model) (E := Fib L) b

private local instance instContinuousSMulRealFib (b : M) : ContinuousSMul ℝ (Fib L b) :=
  IsScalarTower.continuousSMul ℂ

variable (L) in
/-- `Λ^{0,1} ⊗ L` with multiplication by `i`, as a continuous complex structure; its complex vector
bundle has model fibre `ℂ`. -/
private abbrev zeroOneI : Bundle.ContinuousComplexStructure Model (Fib L) := smulI Model (Fib L)

private local instance instModuleRealFiberSmulI (b : M) : Module ℝ ((zeroOneI L).Fiber b) :=
  Module.complexToReal _

private local instance instIsScalarTowerFiberSmulI (b : M) :
    IsScalarTower ℝ ℂ ((zeroOneI L).Fiber b) :=
  IsScalarTower.complexToReal

private local instance instVectorBundleRealFiberSmulI : VectorBundle ℝ ℂ (zeroOneI L).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (zeroOneI L).Fiber

private theorem proj_comp_totalSpaceHomeomorph :
    π Model (Fib L) ∘ ⇑((zeroOneI L).totalSpaceHomeomorph ℂ) = π ℂ (zeroOneI L).Fiber :=
  funext fun p ↦ by
    rw [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply]

/-- The first Chern number of the complex vector bundle of `zeroOneI L` is `c₁(L)[M] + χ(M)`. -/
private theorem evalFundamentalClass_complexEulerClass_fiber_smulI [T2Space M] [CompactSpace M] :
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ (zeroOneI L).Fiber (r := 0) (finrank_self ℂ))).down =
      ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M := by
  rw [complexEulerClass_fiber_smulI ℂ (finrank_self ℂ) finrank_zeroOneFormSubmodule_model_eq_one]
  exact evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule

/-- A family of `(0,1)`-forms, as a section of the complex vector bundle of `zeroOneI L`. -/
private def zeroOneSection {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
    (hη : ∀ x, η x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (x : M) :
    (zeroOneI L).Fiber x :=
  ((zeroOneI L).fiberEquiv x).symm ⟨η x, hη x⟩

/-! ### Trivializations reading a `(0,1)`-form at `1` -/

/-- An index of the real chart frame of `(0,1)`-forms. -/
private def k₀ : Fin (finrank ℝ ℂ) := ⟨0, by simp [Complex.finrank_real_complex]⟩

/-- The value at `1` of the reading of the chart frame form `zeroOneFrame A i k₀`. -/
private def b₀ : ℂ := finBasis ℝ ℂ k₀

private theorem b₀_ne_zero : b₀ ≠ 0 := (finBasis ℝ ℂ).ne_zero k₀

section Chart

variable [RiemannianBundle L] (A : FiniteBundleAtlas ℂ M ℂ L)

omit [∀ x, ContinuousSMul ℂ (L x)] [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] [RiemannianBundle L] in
/-- The image of chart `i` is read from the base set of the trivialization of one-forms. -/
private theorem image_subset_target_inter_preimage_baseSet_tangentHom (i : Fin A.n) :
    (A.image i : Set ℂ) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet := by
  simpa only [image_tangentHom, chart_tangentHom] using
    A.tangentHom.image_subset_target_inter_preimage_baseSet i

omit [∀ x, ContinuousSMul ℂ (L x)] [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] in
private theorem zeroOneFrame_ne_zero (i : Fin A.n) {x : M}
    (hx : x ∈ (A.tangentHom.triv i).baseSet) :
    A.zeroOneFrame i k₀ x ≠ 0 := by
  intro h
  have h1 := congrArg (· 1)
    ((A.tangentHom.triv i).continuousLinearMapAt_symmL (R := ℝ) hx
      (ContinuousLinearMap.antilinearOfOneL ℂ (finBasis ℝ ℂ k₀)))
  rw [← A.zeroOneFrame_def i k₀ x, h, map_zero] at h1
  simp only [zero_apply, ContinuousLinearMap.antilinearOfOneL_apply_apply_one] at h1
  exact b₀_ne_zero h1.symm

/-- On the base set of the trivialization of one-forms of chart `i`, the chart frame form
`zeroOneFrame A i k₀` spans `Λ^{0,1} ⊗ L`. -/
private theorem isSubbundleFrameOn (i : Fin A.n) :
    IsSubbundleFrameOn (ℂ →L[ℝ] ℂ) ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L))
      (fun _ : Idx ↦ A.zeroOneFrame i k₀) (A.tangentHom.triv i).baseSet where
  continuousOn _ := (A.contMDiffOn_zeroOneFrame i k₀).continuousOn
  linearIndependent hx := linearIndependent_unique_iff.2 (zeroOneFrame_ne_zero A i hx)
  span_eq {x} hx := by
    have hmem : A.zeroOneFrame i k₀ x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
      ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).2
        (A.isZeroOneForm_zeroOneFrame i k₀ x)
    have : FiniteDimensional ℂ (Fib L x) := VectorBundle.finiteDimensional ℂ Model (Fib L) x
    let v : Fib L x := ⟨_, hmem⟩
    have hv : v ≠ 0 := fun h ↦ zeroOneFrame_ne_zero A i hx (congrArg Subtype.val h)
    -- The fibre has complex dimension one, so the nonzero vector `v` spans it.
    have htop : Submodule.span ℂ {v} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (S := Submodule.span ℂ {v}) (by
        rw [finrank_span_singleton hv,
          (ofComplexManifold ℂ M).finrank_zeroOneFormSubmodule (F := ℂ)]
        simp [Complex.finrank_real_complex])
    calc Submodule.span ℂ (range fun _ : Idx ↦ A.zeroOneFrame i k₀ x)
        = (Submodule.span ℂ {v}).map
            ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x).subtype := by
          rw [range_const, Submodule.map_span, image_singleton]
          rfl
      _ = _ := by rw [htop, Submodule.map_subtype_top]

/-- The trivialization of `Λ^{0,1} ⊗ L` given by the chart frame form `zeroOneFrame A i k₀`. -/
private def frameTriv (i : Fin A.n) : Trivialization Model (π Model (Fib L)) :=
  (isSubbundleFrameOn A i).trivialization (A.tangentHom.triv i).open_baseSet

/-- A `(0,1)`-form on the base set of chart `i` is its coordinate times the chart frame form. -/
private theorem coe_eq_frameTriv_smul (i : Fin A.n) {x : M}
    (hx : x ∈ (A.tangentHom.triv i).baseSet) (θ : Fib L x) :
    (θ : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x) =
      (frameTriv A i ⟨x, θ⟩).2 default • A.zeroOneFrame i k₀ x := by
  have h := ((isSubbundleFrameOn A i).basis hx).sum_equivFun θ
  rw [Fintype.sum_unique] at h
  rw [frameTriv, IsSubbundleFrameOn.trivialization_apply _ _ hx]
  conv_lhs => rw [← h]
  simp

/-- The trivialization of the complex vector bundle of `zeroOneI L` sending a `(0,1)`-form to its
coordinate in the chart frame form `zeroOneFrame A i k₀`. -/
private def chartTriv (i : Fin A.n) : Trivialization ℂ (π ℂ (zeroOneI L).Fiber) :=
  let T := ((frameTriv A i).transFiberHomeomorph
    (ContinuousLinearEquiv.funUnique Idx ℂ ℂ).toHomeomorph).compHomeomorph
    ((zeroOneI L).totalSpaceHomeomorph ℂ)
  { toOpenPartialHomeomorph := T.toOpenPartialHomeomorph
    baseSet := T.baseSet
    open_baseSet := T.open_baseSet
    source_eq := T.source_eq.trans (congrArg (· ⁻¹' _) proj_comp_totalSpaceHomeomorph)
    target_eq := T.target_eq
    proj_toFun := fun p hp ↦ (T.proj_toFun p hp).trans
      (congrFun proj_comp_totalSpaceHomeomorph p) }

private theorem chartTriv_baseSet (i : Fin A.n) :
    (chartTriv A i).baseSet = (A.tangentHom.triv i).baseSet := by
  rw [← IsSubbundleFrameOn.trivialization_baseSet (isSubbundleFrameOn A i)
    (A.tangentHom.triv i).open_baseSet]
  rfl

private theorem chartTriv_apply_snd (i : Fin A.n) (p : TotalSpace ℂ (zeroOneI L).Fiber) :
    (chartTriv A i p).2 =
      (frameTriv A i ⟨p.proj, smulIFiberEquiv Model (Fib L) p.proj p.snd⟩).2 default := by
  simp [chartTriv, Trivialization.compHomeomorph, smulIFiberEquiv_apply,
    Bundle.ContinuousComplexStructure.fiberEquiv_apply]

private local instance instIsLinearFrameTriv (i : Fin A.n) : (frameTriv A i).IsLinear ℂ := by
  unfold frameTriv
  infer_instance

private theorem mem_frameTriv_baseSet {i : Fin A.n} {x : M}
    (hx : x ∈ (A.tangentHom.triv i).baseSet) :
    x ∈ (frameTriv A i).baseSet := by
  rwa [frameTriv, IsSubbundleFrameOn.trivialization_baseSet]

private local instance instIsLinearChartTriv (i : Fin A.n) : (chartTriv A i).IsLinear ℂ where
  linear b hb := by
    have h := (frameTriv A i).linear ℂ (mem_frameTriv_baseSet A ((chartTriv_baseSet A i) ▸ hb))
    refine ⟨fun v w ↦ ?_, fun c v ↦ ?_⟩
    · simp only [chartTriv_apply_snd, map_add, h.map_add, Pi.add_apply]
    · simp only [chartTriv_apply_snd, map_smul, h.map_smul, Pi.smul_apply]

private local instance instIsLinearRealChartTriv (i : Fin A.n) : (chartTriv A i).IsLinear ℝ where
  linear b hb := by
    have h := (chartTriv A i).linear ℂ hb
    exact ⟨h.map_add, fun r v ↦ h.map_smul (r : ℂ) v⟩

/-- The trivialization `chartTriv A i` reads the complex orientation of the bundle of `zeroOneI L`
as the standard orientation of `ℂ`. -/
private theorem mapOrientation_chartTriv (i : Fin A.n) {x : M} (hx : x ∈ (chartTriv A i).baseSet)
    (h : 2 * finrank ℂ ℂ = 2) :
    (chartTriv A i).mapOrientation (Fin 2) hx
        (VectorBundleOrientation.reindex (finCongr h)
          (VectorBundleOrientation.complex ℂ (zeroOneI L).Fiber) x) =
      Complex.orientation := by
  let f := ((chartTriv A i).linearEquivAt ℂ x hx).symm
  have he : (chartTriv A i).linearEquivAt ℝ x hx = (f.restrictScalars ℝ).symm :=
    LinearEquiv.ext fun v ↦ by simp [f, Trivialization.linearEquivAt_apply]
  rw [Trivialization.mapOrientation_apply,
    ← VectorBundleOrientation.map_orientation_eq_reindex_complex h f, he, ← Orientation.map_symm,
    Equiv.symm_apply_apply]

/-- **The reading of a `(0,1)`-form in `chartTriv A i`** at the point read at `y` in chart `i` is
`b₀⁻¹` times the value at `1` of its reading in chart `i`. -/
private theorem chartTriv_apply_snd_eq {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
    (hη : ∀ x, η x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (i : Fin A.n)
    {y : ℂ} (hy : y ∈ A.image i) :
    (chartTriv A i ⟨(A.chart i).symm y, zeroOneSection hη ((A.chart i).symm y)⟩).2 =
      b₀⁻¹ * A.tangentHom.coord i η y 1 := by
  have hx := (image_subset_target_inter_preimage_baseSet_tangentHom A i hy).2
  set c := (frameTriv A i ⟨(A.chart i).symm y, ⟨η ((A.chart i).symm y), hη _⟩⟩).2 default
  have hc := coe_eq_frameTriv_smul A i hx ⟨η ((A.chart i).symm y), hη _⟩
  -- The reading of `η` at `y` is that of the form `c • zeroOneFrame A i k₀`, which agrees with `η`
  -- at the point read at `y`.
  have hcoord : A.tangentHom.coord i η y = c • A.tangentHom.coord i (A.zeroOneFrame i k₀) y := by
    rw [← coord_tangentHom_smul, A.tangentHom.coord_def i η y, A.tangentHom.coord_def i _ y]
    exact congrArg (fun θ ↦ (A.tangentHom.triv i ⟨(A.chart i).symm y, θ⟩).2) hc
  rw [chartTriv_apply_snd, smulIFiberEquiv_apply, zeroOneSection,
    Bundle.ContinuousComplexStructure.fiberEquiv_symm_apply, hcoord, coord_zeroOneFrame A i k₀ hx]
  simp only [smul_apply, ContinuousLinearMap.antilinearOfOneL_apply_apply_one, smul_eq_mul]
  rw [eq_inv_mul_iff_mul_eq₀ b₀_ne_zero, mul_comm]
  rfl

end Chart

namespace IsRealCauchyRiemannOperator

open scoped RealInnerProductSpace

variable [RiemannianBundle L] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ L]
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) ℂ L)
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  (hV : ∀ x (u v : L x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
  {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}

/-- The bound `λᵢ ‖Kᵢ‖ / 2` of the Cauchy–Riemann inequality solved by the readings of the kernel
of `D*` in chart `i`. -/
private def chartBound (A : FiniteBundleAtlas ℂ M ℂ L) (i : Fin A.n) (y : ℂ) : ℝ :=
  A.chartConformalFactor i y * ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ / 2

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ L]
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
include hJ in
/-- **The readings of the kernel of `D*` in the trivializations `chartTriv A i`.** On the image of
chart `i`, the reading of a smooth `(0,1)`-form `η` with `D* η = 0` in `chartTriv A i` is `C¹` and
solves the Cauchy–Riemann inequality `‖∂f‖ ≤ (λᵢ ‖Kᵢ‖ / 2) ‖f‖` for the complex-linear
Wirtinger derivative `∂`. -/
private theorem chartTriv_reading (A : FiniteBundleAtlas ℂ M ℂ L) (hη : η ∈ hD.kerFormalAdjoint cov)
    (hmem : ∀ x, η x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x) (i : Fin A.n) :
    ContDiffOn ℝ 1 (fun y ↦ (chartTriv A i
        ⟨(A.chart i).symm y, zeroOneSection hmem ((A.chart i).symm y)⟩).2) (A.image i) ∧
      ∀ y ∈ A.image i, ‖wirtingerDeriv (fun y ↦ (chartTriv A i
          ⟨(A.chart i).symm y, zeroOneSection hmem ((A.chart i).symm y)⟩).2) y‖ ≤
        chartBound hD cov A i y * ‖(chartTriv A i
          ⟨(A.chart i).symm y, zeroOneSection hmem ((A.chart i).symm y)⟩).2‖ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hηs := ((hD.mem_kerFormalAdjoint cov).1 hη).1
  have hsub : (A.image i : Set ℂ) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet := by
    simpa only [image_tangentHom, chart_tangentHom] using
      A.tangentHom.image_subset_target_inter_preimage_baseSet i
  have hr : ContDiffOn ℝ 1 (fun y ↦ A.tangentHom.coord i η y 1) (A.image i) :=
    (((A.tangentHom.contDiffOn_coord hηs i).clm_apply contDiffOn_const).mono hsub).of_le
      (by simp)
  have heq : EqOn (fun y ↦ (chartTriv A i
      ⟨(A.chart i).symm y, zeroOneSection hmem ((A.chart i).symm y)⟩).2)
      (b₀⁻¹ • fun y ↦ A.tangentHom.coord i η y 1) (A.image i) := fun y hy ↦
    chartTriv_apply_snd_eq A hmem i hy
  refine ⟨(contDiffOn_const.smul hr).congr heq, fun y hy ↦ ?_⟩
  -- Near `y` the reading is `b₀⁻¹` times the value at `1` of the chart reading of `η`, which solves
  -- the inequality.
  have hW : wirtingerDeriv (fun y ↦ (chartTriv A i
      ⟨(A.chart i).symm y, zeroOneSection hmem ((A.chart i).symm y)⟩).2) y =
      wirtingerDeriv (b₀⁻¹ • fun y ↦ A.tangentHom.coord i η y 1) y := by
    rw [wirtingerDeriv_eq_complexLinearPart, wirtingerDeriv_eq_complexLinearPart,
      (Filter.eventuallyEq_of_mem ((A.image i).isOpen.mem_nhds hy) heq).fderiv_eq]
  have hb := A.norm_complexLinearPartL_fderiv_coord_apply_one_le_of_mem_kerFormalAdjoint hD cov hJ
    hη i hy
  rw [ContinuousLinearMap.complexLinearPartL_apply, ← wirtingerDeriv_eq_complexLinearPart] at hb
  have hy' := heq hy
  simp only [Pi.smul_apply] at hy'
  rw [hW, wirtingerDeriv_const_smul, norm_smul, hy', norm_smul, chartBound]
  calc ‖b₀⁻¹‖ * ‖wirtingerDeriv (fun y ↦ A.tangentHom.coord i η y 1) y‖
      ≤ ‖b₀⁻¹‖ * (A.chartConformalFactor i y *
          ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ / 2 *
            ‖A.tangentHom.coord i η y 1‖) := by gcongr
    _ = _ := by ring

include hDs hJ hV in
/-- The bound `λᵢ ‖Kᵢ‖ / 2` is locally bounded on the image of chart `i`. -/
private theorem exists_eventually_chartBound_le [T2Space M] (A : FiniteBundleAtlas ℂ M ℂ L)
    (i : Fin A.n)
    {y : ℂ} (hy : y ∈ A.image i) : ∃ B, ∀ᶠ w in 𝓝 y, chartBound hD cov A i w ≤ B := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hsub : (A.image i : Set ℂ) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet := by
    simpa only [image_tangentHom, chart_tangentHom] using
      A.tangentHom.image_subset_target_inter_preimage_baseSet i
  have hC : ContinuousOn (chartBound hD cov A i) (A.image i) :=
    (((A.contDiffOn_chartConformalFactor i).continuousOn.mono fun z hz ↦ (hsub hz).1).mul
      ((A.contDiffOn_chartZeroOneZeroOrder i hD cov hDs hJ hV).continuousOn.mono
        hsub).norm).div_const 2
  exact ⟨chartBound hD cov A i y + 1, (hC.continuousAt ((A.image i).isOpen.mem_nhds hy)).eventually
    (Iic_mem_nhds (lt_add_one _))⟩

variable [T2Space M] [CompactSpace M]

include hD hDs hJ hV in
/-- **The zero count for the kernel of the formal adjoint.** On a compact Riemann surface `M`, let
`D` be a smooth real Cauchy–Riemann operator on a smooth complex line bundle `L`, and `D*` its
formal adjoint for compatible metrics and a smooth connection. A smooth `(0,1)`-form `η` with
`D* η = 0` and finitely many zeros has at most `-(c₁(L)[M] + χ(M))` zeros. -/
theorem ncard_le_neg_evalFundamentalClass_add_eulerChar_of_mem_kerFormalAdjoint
    (hη : η ∈ hD.kerFormalAdjoint cov) (hZ : {x | η x = 0}.Finite) :
    ({x | η x = 0}.ncard : ℤ) ≤
      -(((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ) (V := L)
  obtain ⟨hηs, hη01, -⟩ := (hD.mem_kerFormalAdjoint cov).1 hη
  have hmem (x : M) : η x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := L) x :=
    ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).2 (hη01 x)
  choose idx hidx using A.exists_mem_dom
  have hs0 : {x | zeroOneSection hmem x = 0} = {x | η x = 0} := by
    ext x
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg ((zeroOneI L).fiberEquiv x) h
      rw [zeroOneSection, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.map_zero] at h'
      exact congrArg Subtype.val h'
    · have h' : (⟨η x, hmem x⟩ : Fib L x) = 0 := Subtype.ext h
      exact (congrArg ((zeroOneI L).fiberEquiv x).symm h').trans
        ((zeroOneI L).fiberEquiv x).symm.map_zero
  have hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (zeroOneSection hmem x) :=
    (zeroOneI L).continuous_totalSpaceMk_fiberEquiv_symm (G := ℂ)
      ((isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) Model _).continuous_iff.2 hηs.continuous)
  have : ∀ z, (chartTriv A (idx z)).IsLinear ℝ := fun z ↦ instIsLinearRealChartTriv A (idx z)
  rw [← evalFundamentalClass_complexEulerClass_fiber_smulI, ← hs0, complexEulerClass_def]
  exact
    VectorBundleOrientation.ncard_le_neg_evalFundamentalClass_eulerClass_of_norm_wirtingerDeriv_le _
    Complex.finrank_real_complex _ hs (fun z ↦ A.chart (idx z)) (fun z ↦ chartTriv A (idx z))
    (fun _ ↦ Complex.orientation) (fun z _ ↦ A.dom_subset_chart_source _ (hidx z))
    (fun z ↦ A.image (idx z)) (fun z ↦ chartBound hD cov A (idx z)) (hs0 ▸ hZ)
    (fun z _ ↦ (chartTriv_baseSet A _).symm ▸ A.tangentHom.dom_subset_baseSet _ (hidx z))
    (fun z _ ↦ Eventually.of_forall fun x hx ↦ mapOrientation_chartTriv A _ hx _)
    (fun z _ ↦ localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) _) (A.dom_subset_chart_source _ (hidx z)))
    (fun z _ ↦ (A.image _).isOpen) (fun z _ ↦ A.mem_image.2 ⟨z, hidx z, rfl⟩)
    (fun z _ ↦ (chartTriv_reading hD cov hJ A hη hmem _).1)
    (fun z _ _ hy ↦ exists_eventually_chartBound_le hD cov hDs hJ hV A _ hy)
    (fun z _ ↦ (chartTriv_reading hD cov hJ A hη hmem _).2)

include hD hDs hJ hV in
/-- **Vanishing of the kernel of the formal adjoint in large degree.** On a compact connected
Riemann surface `M`, if `c₁(L)[M] + χ(M) > 0`, every smooth `(0,1)`-form `η` with `D* η = 0` is
zero. -/
theorem eq_zero_of_evalFundamentalClass_add_eulerChar_pos_of_mem_kerFormalAdjoint [ConnectedSpace M]
    (hpos : 0 < ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M)
    (hη : η ∈ hD.kerFormalAdjoint cov) : η = 0 := by
  -- A nonzero kernel element has finitely many zeros, at most `-(c₁(L)[M] + χ(M)) < 0` of them.
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hZ := hD.finite_setOf_eq_zero_of_mem_kerFormalAdjoint cov hJ hDs hV hη ⟨x, hx⟩
  have := ncard_le_neg_evalFundamentalClass_add_eulerChar_of_mem_kerFormalAdjoint hD cov hDs hJ hV
    hη hZ
  omega

end IsRealCauchyRiemannOperator

end TauCeti
