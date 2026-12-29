/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.Algebra.Module.Complement

/-!
# The differential on Sobolev functions

Let `M` be a compact manifold modelled on `ℝⁿ`, without boundary. This file collects facts about
the smooth functions in the Sobolev spaces `H^r` of functions on `M`, and about the differential
`d : H^r → H^t(T*M)`, `t + 1 ≤ r`, the action on Sobolev spaces of the flat connection on the
trivial line bundle.

* The smooth functions form a dense subspace of `H^r` (`TauCeti.Manifold.smoothToSobolev`).
* A function whose differential is a smooth one-form is smooth.
* On a connected manifold, the functions with `df = 0` are the constants, and the functions of mean
  zero, for a Riemannian metric, are a closed complement of them.
* Every function is the sum of a constant and a function of mean zero, so the differentials of the
  functions of mean zero in `H^(s + 1)` form the closed subspace `d H^(s + 1)` of `H^s(T*M)`.

A Riemannian metric is used in the proofs, through the Laplacian `Δ⁺ = d* d`, but appears in the
statements only through the Laplacian and the integral of functions.

## Main definitions

* `TauCeti.Manifold.smoothToSobolev`: the inclusion of the smooth functions into `H^r`.

## Main results

* `TauCeti.Manifold.exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq`: regularity of
  primitives.
* `TauCeti.Manifold.ker_sobolevLaplacian`: on a connected manifold, the harmonic functions are the
  constants.
* `TauCeti.Manifold.ker_sobolevCovariantDerivativeCLM_trivial`: on a connected manifold, the
  functions with `df = 0` are the constants.
* `TauCeti.Manifold.isTopCompl_ker_sobolevIntegralL_ker_sobolevCovariantDerivativeCLM_trivial`:
  `H^r = H^r_0 ⊕ ker d`, where `H^r_0` consists of the functions of mean zero.
* `TauCeti.Manifold.isClosed_range_sobolevCovariantDerivativeCLM_comp_subtypeL`: `d H^(s + 1)_0` is
  closed in `H^s(T*M)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §1
  (the Laplace operator on a compact manifold).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.Manifold

open BundleDistribution SquareChartPartition CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) {r t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The differential `d : H^r → H^t(T*M)` of functions. -/
local notation "dₛ" => CovariantDerivative.sobolevCovariantDerivativeCLM
  (CovariantDerivative.trivial (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) ℝ)

/-! ### Smooth functions in Sobolev spaces -/

variable (r) in
/-- The inclusion of the smooth real functions into `H^r`. -/
def smoothToSobolev : C^∞⟮I₀, M; ℝ⟯ →ₗ[ℝ] A.sobolevSpace r where
  toFun g := A.ofContMDiffSection r (ContMDiffSection.trivialEquiv.symm g)
  map_add' g h := by rw [map_add, map_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (ContMDiffSection.ext fun x ↦ by simp)

variable (r) in
/-- The element of `H^r` of a smooth function is that of the corresponding section of the trivial
line bundle. -/
theorem smoothToSobolev_apply (g : C^∞⟮I₀, M; ℝ⟯) :
    smoothToSobolev A r g = A.ofContMDiffSection r (ContMDiffSection.trivialEquiv.symm g) :=
  (rfl)

variable (r) in
/-- A smooth function is determined by its element of `H^r`. -/
theorem smoothToSobolev_injective : Function.Injective (smoothToSobolev A r) :=
  (A.ofContMDiffSection_injective r).comp ContMDiffSection.trivialEquiv.symm.injective

variable (r) in
/-- The smooth functions are dense in `H^r`. -/
theorem denseRange_smoothToSobolev : DenseRange (smoothToSobolev A r) :=
  (congrArg Dense (ContMDiffSection.trivialEquiv.symm.surjective.range_comp
    (A.ofContMDiffSection r))).mpr (A.denseRange_ofContMDiffSection r)

variable (r) in
/-- The constant function `c` is `c` times the constant function `1`. -/
theorem smoothToSobolev_const (c : ℝ) :
    smoothToSobolev A r (ContMDiffMap.const c) =
      c • smoothToSobolev A r (ContMDiffMap.const 1) := by
  rw [← map_smul]
  exact congrArg _ (ContMDiffMap.ext fun x ↦ by simp)

variable (r) in
/-- The constant functions depend continuously on their value. -/
theorem continuous_smoothToSobolev_const :
    Continuous fun c : ℝ ↦ smoothToSobolev A r (ContMDiffMap.const c) :=
  (continuous_id.smul continuous_const).congr fun c ↦ (smoothToSobolev_const A r c).symm

/-! ### The differential of functions -/

omit [T2Space M] [CompactSpace M] in
/-- Smooth constant functions have differential zero. -/
private theorem smoothCovariantDerivative_trivialEquiv_symm_const (c : ℝ) :
    (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).smoothCovariantDerivative
      (ContMDiffSection.trivialEquiv.symm (ContMDiffMap.const c)) = 0 :=
  ContMDiffSection.ext fun x ↦ by
    rw [smoothCovariantDerivative_apply, trivial_apply, ContMDiffSection.coe_trivialEquiv_symm,
      ContMDiffSection.coe_zero, Pi.zero_apply]
    exact mvfderiv_const (I := I₀) (M := M) c

/-- Constant functions have differential zero. -/
@[simp]
theorem sobolevCovariantDerivativeCLM_smoothToSobolev_const (h : t + 1 ≤ r) (c : ℝ) :
    dₛ A B h (smoothToSobolev A r (ContMDiffMap.const c)) = 0 := by
  rw [smoothToSobolev_apply, sobolevCovariantDerivativeCLM_ofContMDiffSection,
    smoothCovariantDerivative_trivialEquiv_symm_const, map_zero]

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local instance instIsContMDiffRiemannianBundleOneTangentSpaceDifferential :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **Harmonic functions are constant** on a connected manifold: the kernel of `Δ⁺ : H^r → H^t` is
the line of constant functions. -/
theorem ker_sobolevLaplacian [PreconnectedSpace M] (h : t + 2 ≤ r) :
    (sobolevLaplacian A h).ker = ℝ ∙ smoothToSobolev A r (ContMDiffMap.const 1) := by
  refine le_antisymm (fun u hu ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨v, rfl, hv⟩ :=
      exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero h hu
    rw [Submodule.mem_span_singleton]
    obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
    · refine ⟨0, ?_⟩
      rw [zero_smul]
      exact ((congrArg _ (ContMDiffSection.ext isEmptyElim)).trans
        (map_zero (A.ofContMDiffSection r))).symm
    · refine ⟨v x₀, ?_⟩
      rw [← smoothToSobolev_const, smoothToSobolev_apply]
      exact congrArg _ (ContMDiffSection.ext fun x ↦ by simpa using (hv x x₀).symm)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smoothToSobolev_apply,
      sobolevLaplacian_ofContMDiffSection, smoothRoughLaplacian_eq_smoothFormalAdjoint_comp,
      LinearMap.comp_apply, smoothCovariantDerivative_trivialEquiv_symm_const, map_zero, map_zero]

/-- For a Riemannian metric, the kernel of the differential is that of the Laplacian. -/
private theorem ker_sobolevCovariantDerivativeCLM_trivial_aux [PreconnectedSpace M]
    (h : t + 1 ≤ r) :
    (dₛ A B h).ker = ℝ ∙ smoothToSobolev A r (ContMDiffMap.const 1) := by
  refine le_antisymm (fun f hf ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · have hf' : dₛ A B h f = 0 := hf
    rw [← ker_sobolevLaplacian A (t := t - 1) (by linarith), LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe,
      ← sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM (B := B) (sub_add_cancel t 1).le h,
      hf', map_zero]
  · exact sobolevCovariantDerivativeCLM_smoothToSobolev_const A B h 1

/-- **The functions of mean zero and the constants are complementary** on a connected manifold:
`H^r = H^r_0 ⊕ ker d`, where `H^r_0` consists of the functions of mean zero, and the kernel of
`d : H^r → H^t(T*M)` of the constant functions
(`TauCeti.Manifold.ker_sobolevCovariantDerivativeCLM_trivial`). The decomposition is topological. -/
theorem isTopCompl_ker_sobolevIntegralL_ker_sobolevCovariantDerivativeCLM_trivial
    [PreconnectedSpace M] (h : t + 1 ≤ r) :
    (A.sobolevIntegralL r).ker.IsTopCompl (dₛ A B h).ker := by
  rw [ker_sobolevCovariantDerivativeCLM_trivial_aux A B h,
    ← ker_sobolevLaplacian A (t := r - 2) (by linarith)]
  exact (isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL _).symm

/-- **The volume is not zero**: on a nonempty manifold the integral of the constant function `1`
does not vanish. -/
theorem sobolevIntegralL_smoothToSobolev_one_ne_zero [Nonempty M] :
    A.sobolevIntegralL r (smoothToSobolev A r (ContMDiffMap.const 1)) ≠ 0 := by
  borelize M
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  rw [smoothToSobolev_apply, sobolevIntegralL_ofContMDiffSection]
  simp [MeasureTheory.measureReal_eq_zero_iff, NeZero.ne (riemannianVolume I₀ M)]

/-- A function of class `H^r` is the sum of a constant, its mean, and a function of mean zero. -/
theorem exists_eq_smoothToSobolev_const_add (f : A.sobolevSpace r) :
    ∃ c : ℝ, ∃ m ∈ (A.sobolevIntegralL r).ker,
      f = smoothToSobolev A r (ContMDiffMap.const c) + m := by
  obtain _ | _ := isEmpty_or_nonempty M
  · -- On the empty manifold every integral vanishes.
    refine ⟨0, f, ?_, by rw [smoothToSobolev_const, zero_smul, zero_add]⟩
    refine (A.denseRange_ofContMDiffSection r).induction_on
      (p := fun f ↦ f ∈ (A.sobolevIntegralL r).ker) f (A.sobolevIntegralL r).isClosed_ker
      fun v ↦ ?_
    borelize M
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sobolevIntegralL_ofContMDiffSection,
      MeasureTheory.integral_of_isEmpty]
  · obtain ⟨m, hm, k, hk, rfl⟩ := Submodule.mem_sup.1
      ((ContinuousLinearMap.isTopCompl_ker_span_singleton
        (sobolevIntegralL_smoothToSobolev_one_ne_zero A)).isCompl.sup_eq_top ▸
          Submodule.mem_top (x := f))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hk
    exact ⟨c, m, hm, by rw [smoothToSobolev_const A r c, add_comm]⟩

/-- On a connected manifold, a function of mean zero with `df = 0` vanishes. -/
theorem eq_zero_of_sobolevCovariantDerivativeCLM_eq_zero [PreconnectedSpace M] (h : t + 1 ≤ r)
    {m : A.sobolevSpace r} (hm : m ∈ (A.sobolevIntegralL r).ker) (hd : dₛ A B h m = 0) :
    m = 0 :=
  Submodule.disjoint_def.1
    (isTopCompl_ker_sobolevIntegralL_ker_sobolevCovariantDerivativeCLM_trivial A B
      h).isCompl.disjoint m hm hd

variable (s : ℝ) in
/-- **The differentials of the functions of mean zero are closed** in `H^s(T*M)`. -/
theorem isClosed_range_sobolevCovariantDerivativeCLM_comp_subtypeL :
    IsClosed (range (dₛ A B (le_refl (s + 1)) ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL)) := by
  have h : range (dₛ A B (le_refl (s + 1)) ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL) =
      (dₛ A B (le_refl (s + 1))).range := by
    refine Subset.antisymm (range_subset_iff.2 fun m ↦ ⟨m, rfl⟩) ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨c, m, hm, rfl⟩ := exists_eq_smoothToSobolev_const_add A f
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_add,
      ContinuousLinearMap.coe_coe,
      sobolevCovariantDerivativeCLM_smoothToSobolev_const, zero_add]
  rw [h]
  exact ((isMetricCompatible_trivial (I := I₀) (M := M)
    (F := ℝ)).isTopCompl_range_ker_sobolevCovariantDerivativeCLM A B s).isClosed

/-- Regularity of primitives, for a Riemannian metric. -/
private theorem exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq_aux (h : t + 1 ≤ r)
    {η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] ℝ, fun x : M ↦ TangentSpace I₀ x →L[ℝ] Trivial M ℝ x⟯}
    {f : A.sobolevSpace r} (hf : dₛ A B h f = B.ofContMDiffSection t η) :
    ∃ g : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A r g = f := by
  borelize M
  have hell := ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀ M)).isSectionElliptic
  -- `Δ f = d* η` is smooth.
  have hΔ : sobolevLaplacian A (t := t - 1) (by linarith) f = A.ofContMDiffSection (t - 1)
      ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) η) := by
    rw [← sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM (B := B) (sub_add_cancel t 1).le
      h f, hf, sobolevFormalAdjointCLM_ofContMDiffSection]
  rw [sobolevLaplacian_def] at hΔ
  obtain ⟨v, hv, -⟩ := hell.exists_ofContMDiffSection_eq A A _ hΔ
  exact ⟨ContMDiffSection.trivialEquiv v, by
    rw [smoothToSobolev_apply, LinearEquiv.symm_apply_apply, hv]⟩

end Metric

/-- A compact manifold carries a smooth Riemannian metric: a statement which does not mention one
holds if it holds in the presence of one. -/
private theorem of_riemannianBundle {p : Prop}
    (h : ∀ [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)], p) : p := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤) (F := CoordinateSpace n)
    (E := fun x : M ↦ TangentSpace I₀ x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) := ⟨g.toRiemannianMetric⟩
  exact h

/-- **Constant functions are the functions with `df = 0`** on a connected manifold: the kernel of
`d : H^r → H^t(T*M)` is the line of constant functions. -/
theorem ker_sobolevCovariantDerivativeCLM_trivial [PreconnectedSpace M] (h : t + 1 ≤ r) :
    (dₛ A B h).ker = ℝ ∙ smoothToSobolev A r (ContMDiffMap.const 1) :=
  of_riemannianBundle (n := n) (M := M) (ker_sobolevCovariantDerivativeCLM_trivial_aux A B h)

/-- **Regularity of primitives.** A function of class `H^r` whose differential is a smooth one-form
is smooth. -/
theorem exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq (h : t + 1 ≤ r)
    {η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] ℝ, fun x : M ↦ TangentSpace I₀ x →L[ℝ] Trivial M ℝ x⟯}
    {f : A.sobolevSpace r} (hf : dₛ A B h f = B.ofContMDiffSection t η) :
    ∃ g : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A r g = f :=
  of_riemannianBundle (n := n) (M := M)
    (exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq_aux A B h hf)

end TauCeti.Manifold
