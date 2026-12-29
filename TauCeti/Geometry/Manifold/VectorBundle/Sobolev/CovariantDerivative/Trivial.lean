/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential

/-!
# The flat connection on Sobolev functions

Let `M` be a compact manifold modelled on `ℝⁿ`, without boundary. This file collects the facts about
the smooth functions in the Sobolev spaces `H^r` of functions on `M`, and about the differential
`d : H^r → H^t(T*M)`, `t + 1 ≤ r`, the action on Sobolev spaces of the flat connection on the
trivial line bundle, which need no Riemannian metric.

* The smooth functions form a dense subspace of `H^r` (`TauCeti.Manifold.smoothToSobolev`).
* The constant sections `ContMDiffSection.trivialConst` have differential zero, and on a connected
  manifold they are the functions with `df = 0`.

## Main definitions

* `TauCeti.Manifold.smoothToSobolev`: the inclusion of the smooth functions into `H^r`.

## Main results

* `TauCeti.Manifold.denseRange_smoothToSobolev`: the smooth functions are dense in `H^r`.
* `CovariantDerivative.smoothCovariantDerivative_trivial_trivialConst`: the flat connection kills
  the constant sections.
* `TauCeti.Manifold.ker_sobolevCovariantDerivativeCLM_trivial`: on a connected manifold, the
  functions with `df = 0` are the constants.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Constant sections are parallel** for the flat connection on a trivial bundle. -/
@[simp]
theorem smoothCovariantDerivative_trivial_trivialConst (c : F) :
    (trivial (I := I) (M := M) F).smoothCovariantDerivative
      (ContMDiffSection.trivialConst I M ∞ c) = 0 :=
  ContMDiffSection.ext fun x ↦ by
    rw [smoothCovariantDerivative_apply, trivial_apply, ContMDiffSection.coe_trivialConst,
      ContMDiffSection.coe_zero, Pi.zero_apply]
    exact mvfderiv_const (I := I) (M := M) c

end CovariantDerivative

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
/-- The element of `H^r` of a constant function is that of the constant section. -/
theorem smoothToSobolev_const (c : ℝ) :
    smoothToSobolev A r (ContMDiffMap.const c) =
      A.ofContMDiffSection r (ContMDiffSection.trivialConst I₀ M ∞ c) := by
  rw [smoothToSobolev_apply]
  exact congrArg _ (ContMDiffSection.ext fun x ↦ by
    rw [ContMDiffSection.trivialEquiv_symm_apply, ContMDiffSection.trivialConst_apply,
      ContMDiffMap.const_apply])

variable (r) in
/-- A smooth function is determined by its element of `H^r`. -/
theorem smoothToSobolev_injective : Function.Injective (smoothToSobolev A r) :=
  (A.ofContMDiffSection_injective r).comp ContMDiffSection.trivialEquiv.symm.injective

variable (r) in
/-- The smooth functions are dense in `H^r`. -/
theorem denseRange_smoothToSobolev : DenseRange (smoothToSobolev A r) :=
  (congrArg Dense (ContMDiffSection.trivialEquiv.symm.surjective.range_comp
    (A.ofContMDiffSection r))).mpr (A.denseRange_ofContMDiffSection r)

variable {A} in
/-- A smooth function which takes the same value at all points lies in the line of the constant
function `1`. -/
theorem ofContMDiffSection_mem_span_trivialConst {σ : Cₛ^∞⟮I₀; ℝ, Trivial M ℝ⟯}
    (hσ : ∀ x y, σ x = σ y) :
    A.ofContMDiffSection r σ ∈
      ℝ ∙ A.ofContMDiffSection r (ContMDiffSection.trivialConst I₀ M ∞ 1) := by
  rw [Submodule.mem_span_singleton]
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
  · refine ⟨0, ?_⟩
    rw [zero_smul, ← map_zero (A.ofContMDiffSection r)]
    exact congrArg _ (ContMDiffSection.ext isEmptyElim)
  · refine ⟨σ x₀, ?_⟩
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    exact congrArg _ (ContMDiffSection.ext fun x ↦
      (ContMDiffSection.trivialConst_apply _ x).trans (hσ x₀ x))

/-! ### The differential of functions -/

/-- Constant functions have differential zero. -/
theorem sobolevCovariantDerivativeCLM_ofContMDiffSection_trivialConst (h : t + 1 ≤ r) (c : ℝ) :
    dₛ A B h (A.ofContMDiffSection r (ContMDiffSection.trivialConst I₀ M ∞ c)) = 0 := by
  rw [sobolevCovariantDerivativeCLM_ofContMDiffSection,
    smoothCovariantDerivative_trivial_trivialConst, map_zero]

/-- **Constant functions are the functions with `df = 0`** on a connected manifold: the kernel of
`d : H^r → H^t(T*M)` is the line of constant functions. -/
theorem ker_sobolevCovariantDerivativeCLM_trivial [PreconnectedSpace M] (h : t + 1 ≤ r) :
    (dₛ A B h).ker = ℝ ∙ A.ofContMDiffSection r (ContMDiffSection.trivialConst I₀ M ∞ 1) := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
    (sobolevCovariantDerivativeCLM_ofContMDiffSection_trivialConst A B h 1))
  rw [ker_sobolevCovariantDerivativeCLM]
  rintro _ ⟨σ, hσ, rfl⟩
  refine ofContMDiffSection_mem_span_trivialConst fun x₀ x ↦ ?_
  -- A smooth function with zero derivative on a preconnected manifold is constant.
  have hσd : MDifferentiable I₀ 𝓘(ℝ) fun y ↦ (σ y : ℝ) := by
    simpa only [ContMDiffSection.coe_trivialEquiv] using
      (ContMDiffSection.trivialEquiv σ).contMDiff.mdifferentiable (by simp)
  refine hσd.apply_eq_of_mfderiv_eq_zero (fun z ↦ ?_) x₀ x
  rw [← mvfderiv_eq_zero_iff]
  simpa using congrArg (fun τ ↦ τ z) (LinearMap.mem_ker.1 hσ)

end TauCeti.Manifold
