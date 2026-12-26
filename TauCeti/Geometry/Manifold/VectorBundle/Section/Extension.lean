/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.BumpFunction
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExtendByZero
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Global sections with a prescribed value

Let `V` be a `C^n` real vector bundle, `n ≤ ∞`, over a finite-dimensional Hausdorff `C^n`
manifold. Every vector in `V` is the value of a global `C^n` section. This lets tensorial
operations on globally `C^n` sections define maps on individual fibres. The section
`FiberBundle.contMDiffExtend I F v` cuts off Mathlib's `FiberBundle.extend F v`, which is constant
in the trivialization at the base point of `v` on its base set, with a smooth bump function
supported in that base set, the same one for every vector of the fibre
(`FiberBundle.exists_contMDiffExtend_eq_smul`); it does not depend on `n`. It agrees with
`FiberBundle.extend F v` near the base point, its closed support is compact and lies in that base
set, distinct vectors of a fibre give distinct sections, and in a vector bundle it is linear in `v`
(`FiberBundle.contMDiffExtendₗ`), continuously so at each point (`FiberBundle.contMDiffExtendL`).
Equivalently, evaluation of global `C^n` sections at a point is surjective.

For applications requiring a linear family of global sections agreeing with the constant-coordinate
local sections of `FiberBundle.trivializationAt F V x` near `x`, `ContMDiffSection.liftModel`
composes `FiberBundle.contMDiffExtendₗ` with `(FiberBundle.trivializationAt F V x).symmL ℝ x`.

Every fibre vector is moreover the value of a compactly supported `C^n` section supported in any
prescribed neighbourhood of its base point
(`ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset`): a global `C^n` section with that
value, cut off by a smooth bump function. More generally, any section that is `C^n` (`n ≤ ∞`) on a
neighbourhood `U` of a compact set `K` extends to a global compactly supported `C^n` section
agreeing with it near `K` and supported in `U`
(`ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset`). In a fixed bundle
trivialization one can prescribe the coordinate function near `K`
(`Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq`). On functions supported in `K`
acting fibrewise, a section may therefore be replaced by one with compact support
(`IsCompact.exists_isCompact_tsupport_forall_smul_eq`). In the same way, a `C^n`
section over an open subset, multiplied by a `C^n` function with compact closed support in that
subset and extended by zero, gives a global compactly supported `C^n` section supported in the
subset and agreeing with it wherever the function is `1`
(`ContMDiffSection.exists_isCompact_tsupport_subset_eq_of_eq_one_of_opens`). With bump functions,
such a section agrees near each point of the subset with a global `C^n` section
(`ContMDiffSection.exists_eventually_eq_of_opens`), and a choice of such a global section is
`ContMDiffSection.extendAt`. Sums and multiples of such extensions agree near the point with the
corresponding sums and multiples over the subset (`ContMDiffSection.eventually_add_eq_of_opens`,
`ContMDiffSection.eventually_smul_eq_of_opens`,
`ContMDiffSection.eventually_smul_function_eq_of_opens`). Such a section even agrees near each
compact subset of the open subset with a global compactly supported `C^n` section whose closed
support lies in the open subset
(`ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens`).

For data along a map on a set with closed image, local extensions suffice to prescribe the
values of a global section on that image. `IsClosed.exists_contMDiffSection_extension` uses
Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local` to glue these extensions.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

namespace FiberBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]
  (F : Type*) {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]

section Construction

variable [TopologicalSpace F] [∀ x, Zero (V x)] [FiberBundle F V]

/-- A global section of `V` through the fibre vector `v : V x`: Mathlib's `FiberBundle.extend F v`,
which is constant in the trivialization at `x` on its base set, cut off by a smooth bump function
supported in that base set. When `ℝ` acts on the fibres by a multiplicative action it takes the
value `v` at `x` (`FiberBundle.contMDiffExtend_apply_self`), and in a `C^n` vector bundle over a
`C^n` manifold, `n ≤ ∞`, it is `C^n` (`FiberBundle.contMDiff_contMDiffExtend`). -/
noncomputable def contMDiffExtend [∀ x, SMul ℝ (V x)] {x : M} (v : V x) : Π y : M, V y :=
  (((SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 <|
    (trivializationAt F V x).open_baseSet.mem_nhds <| mem_baseSet_trivializationAt F V x).choose :
      M → ℝ) • extend F v

variable (V) in
/-- `FiberBundle.contMDiffExtend I F v` is `FiberBundle.extend F v` times one smooth bump function,
centred at the base point `x` of `v`, supported in the base set of the trivialization at `x`, and
the same for every `v : V x`. -/
theorem exists_contMDiffExtend_eq_smul [∀ x, SMul ℝ (V x)] (x : M) :
    ∃ ρ : SmoothBumpFunction I x, tsupport ρ ⊆ (trivializationAt F V x).baseSet ∧
      ∀ v : V x, contMDiffExtend I F v = (ρ : M → ℝ) • extend F v := by
  have hρ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 <|
    (trivializationAt F V x).open_baseSet.mem_nhds <| mem_baseSet_trivializationAt F V x
  exact ⟨hρ.choose, hρ.choose_spec.2, fun _ ↦ rfl⟩

/-- `FiberBundle.contMDiffExtend I F v` takes the value `v` at the base point of `v`. -/
@[simp]
theorem contMDiffExtend_apply_self [∀ x, MulAction ℝ (V x)] {x : M} (v : V x) :
    contMDiffExtend I F v x = v := by
  simp [contMDiffExtend]

/-- Near the base point of `v`, `FiberBundle.contMDiffExtend I F v` agrees with Mathlib's
`FiberBundle.extend F v`. -/
theorem eventually_contMDiffExtend_eq_extend [∀ x, MulAction ℝ (V x)] {x : M} (v : V x) :
    ∀ᶠ y in 𝓝 x, contMDiffExtend I F v y = extend F v y := by
  obtain ⟨ρ, -, hρ⟩ := exists_contMDiffExtend_eq_smul I F V x
  filter_upwards [ρ.eventuallyEq_one] with y hy
  simp [hρ, hy]

/-- `FiberBundle.contMDiffExtend I F` is injective on each fibre `V x`. -/
theorem contMDiffExtend_injective [∀ x, MulAction ℝ (V x)] {x : M} :
    Function.Injective (contMDiffExtend I F : V x → Π y : M, V y) := fun v w h ↦ by
  simpa using congr_fun h x

/-- Two fibre vectors over the same point have the same section `FiberBundle.contMDiffExtend I F`
exactly when they are equal. -/
@[simp]
theorem contMDiffExtend_inj [∀ x, MulAction ℝ (V x)] {x : M} {v w : V x} :
    contMDiffExtend I F v = contMDiffExtend I F w ↔ v = w :=
  (contMDiffExtend_injective I F).eq_iff

variable [∀ x, SMulWithZero ℝ (V x)]

/-- The closed support of `FiberBundle.contMDiffExtend I F v` lies in the base set of the
trivialization at the base point of `v`. -/
theorem closure_setOf_contMDiffExtend_ne_zero_subset_baseSet {x : M} (v : V x) :
    closure {y | contMDiffExtend I F v y ≠ 0} ⊆ (trivializationAt F V x).baseSet := by
  obtain ⟨ρ, hρs, hρ⟩ := exists_contMDiffExtend_eq_smul I F V x
  refine (closure_mono fun y hy ↦ Function.mem_support.2 fun h ↦ ?_).trans hρs
  simp [hρ, h] at hy

/-- The closed support of `FiberBundle.contMDiffExtend I F v` is compact. -/
theorem isCompact_closure_setOf_contMDiffExtend_ne_zero {x : M} (v : V x) :
    IsCompact (closure {y | contMDiffExtend I F v y ≠ 0}) := by
  obtain ⟨ρ, -, hρ⟩ := exists_contMDiffExtend_eq_smul I F V x
  refine ρ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure
    (closure_mono fun y hy ↦ Function.mem_support.2 fun h ↦ ?_)
  simp [hρ, h] at hy

/-- `FiberBundle.contMDiffExtend I F v` vanishes off the base set of the trivialization at the
base point of `v`. -/
theorem contMDiffExtend_apply_of_notMem_baseSet {x y : M} (v : V x)
    (hy : y ∉ (trivializationAt F V x).baseSet) : contMDiffExtend I F v y = 0 := by
  by_contra h
  exact hy <| closure_setOf_contMDiffExtend_ne_zero_subset_baseSet I F v <| subset_closure h

end Construction

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

section Linear

variable (V) in
/-- `FiberBundle.contMDiffExtend I F` evaluated at `y`, as a continuous linear map from the fibre
over `x` to the fibre over `y`. -/
noncomputable def contMDiffExtendL (x y : M) : V x →L[ℝ] V y :=
  ((trivializationAt F V x).symmL ℝ y ∘L
      ((exists_contMDiffExtend_eq_smul I F V x).choose y •
        (trivializationAt F V x).continuousLinearMapAt ℝ x)).copy
    (fun v ↦ contMDiffExtend I F v y) <| funext fun v ↦ by
      obtain ⟨hρs, hρ⟩ := (exists_contMDiffExtend_eq_smul I F V x).choose_spec
      -- Name the bump function, so that `simp` does not rewrite inside its defining property.
      generalize (exists_contMDiffExtend_eq_smul I F V x).choose = ρ at hρs hρ ⊢
      by_cases hy : y ∈ (trivializationAt F V x).baseSet
      · simp only [hρ, Pi.smul_apply', extend, ContinuousLinearMap.comp_apply, smul_apply,
          Trivialization.continuousLinearMapAt_apply, mem_baseSet_trivializationAt F V x,
          Trivialization.coe_linearMapAt_of_mem, map_smul, hy, Trivialization.symmL_apply]
      · simp only [hρ, Pi.smul_apply', image_eq_zero_of_notMem_tsupport fun h ↦ hy (hρs h),
          zero_smul, ContinuousLinearMap.comp_zero, zero_apply]

variable (V) in
/-- `FiberBundle.contMDiffExtend I F` as a linear map from the fibre over `x` to the sections
of `V`. -/
noncomputable def contMDiffExtendₗ (x : M) : V x →ₗ[ℝ] Π y : M, V y :=
  LinearMap.pi fun y ↦ (contMDiffExtendL I F V x y).toLinearMap

/-- `FiberBundle.contMDiffExtendₗ I F V x` applies `FiberBundle.contMDiffExtend I F`. -/
@[simp]
theorem contMDiffExtendₗ_apply {x : M} (v : V x) :
    contMDiffExtendₗ I F V x v = contMDiffExtend I F v := (rfl)

/-- `FiberBundle.contMDiffExtendL I F V x y` evaluates `FiberBundle.contMDiffExtend I F` at
`y`. -/
@[simp]
theorem contMDiffExtendL_apply {x : M} (y : M) (v : V x) :
    contMDiffExtendL I F V x y v = contMDiffExtend I F v y := (rfl)

/- `contMDiffExtendₗ I F V x v` is `contMDiffExtend I F v` by definition (`contMDiffExtendₗ_apply`),
so the linearity lemmas below are those of the linear map `contMDiffExtendₗ I F V x`. -/

/-- `FiberBundle.contMDiffExtend I F` sends the zero vector to the zero section. -/
@[simp]
theorem contMDiffExtend_zero {x : M} : contMDiffExtend I F (0 : V x) = 0 :=
  map_zero (contMDiffExtendₗ I F V x)

/-- `FiberBundle.contMDiffExtend I F` is additive in the fibre vector. -/
@[simp]
theorem contMDiffExtend_add {x : M} (v w : V x) :
    contMDiffExtend I F (v + w) = contMDiffExtend I F v + contMDiffExtend I F w :=
  map_add (contMDiffExtendₗ I F V x) v w

/-- `FiberBundle.contMDiffExtend I F` commutes with real scalar multiplication. -/
@[simp]
theorem contMDiffExtend_smul {x : M} (c : ℝ) (v : V x) :
    contMDiffExtend I F (c • v) = c • contMDiffExtend I F v :=
  map_smul (contMDiffExtendₗ I F V x) c v

/-- `FiberBundle.contMDiffExtend I F` commutes with negation. -/
@[simp]
theorem contMDiffExtend_neg {x : M} (v : V x) :
    contMDiffExtend I F (-v) = -contMDiffExtend I F v :=
  map_neg (contMDiffExtendₗ I F V x) v

/-- `FiberBundle.contMDiffExtend I F` commutes with subtraction. -/
@[simp]
theorem contMDiffExtend_sub {x : M} (v w : V x) :
    contMDiffExtend I F (v - w) = contMDiffExtend I F v - contMDiffExtend I F w :=
  map_sub (contMDiffExtendₗ I F V x) v w

/-- In a vector bundle, `FiberBundle.contMDiffExtend I F v` is the zero section exactly when `v`
is zero. -/
@[simp]
theorem contMDiffExtend_eq_zero {x : M} {v : V x} : contMDiffExtend I F v = 0 ↔ v = 0 := by
  rw [← contMDiffExtend_zero I F (x := x), contMDiffExtend_inj]

variable (V) in
/-- At the base point, `FiberBundle.contMDiffExtendL I F V x x` is the identity of the fibre
over `x`. -/
@[simp]
theorem contMDiffExtendL_self (x : M) :
    contMDiffExtendL I F V x x = ContinuousLinearMap.id ℝ (V x) := by
  ext v
  simp

/-- Off the base set of the trivialization at `x`, `FiberBundle.contMDiffExtendL I F V x y`
is zero. -/
theorem contMDiffExtendL_of_notMem_baseSet {x y : M}
    (hy : y ∉ (trivializationAt F V x).baseSet) : contMDiffExtendL I F V x y = 0 := by
  ext v
  exact contMDiffExtend_apply_of_notMem_baseSet I F v hy

variable (V) in
/-- At each point `y`, `FiberBundle.contMDiffExtend I F v y` depends continuously on `v`. -/
theorem continuous_contMDiffExtend_apply (x y : M) :
    Continuous fun v : V x ↦ contMDiffExtend I F v y :=
  (contMDiffExtendL I F V x y).continuous

end Linear

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`,
`FiberBundle.contMDiffExtend I F v` is a global `C^n` section. -/
theorem contMDiff_contMDiffExtend {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] {x : M} (v : V x) :
    CMDiff n (T% (contMDiffExtend I F v)) := by
  obtain ⟨ρ, hρs, hρ⟩ := exists_contMDiffExtend_eq_smul I F V x
  rw [hρ]
  refine (SmoothBumpFunction.contMDiff_of_isManifold ρ).contMDiffOn.smul_section_of_tsupport
    (trivializationAt F V x).open_baseSet hρs ?_
  rw [(trivializationAt F V x).contMDiffOn_section_baseSet_iff]
  exact (contMDiffOn_const (c := (trivializationAt F V x ⟨x, v⟩).2)).congr fun y hy ↦ by
    simp [extend, hy]

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`, every fibre vector is the value of a
global `C^n` section. The fibre need not be finite-dimensional, and the base need not be compact or
boundaryless. -/
theorem exists_contMDiff_section_eq (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] {x : M} (v : V x) :
    ∃ s : Π y : M, V y, CMDiff n (T% s) ∧ s x = v :=
  ⟨contMDiffExtend I F v, contMDiff_contMDiffExtend I F v, contMDiffExtend_apply_self I F v⟩

end FiberBundle

namespace ContMDiffSection

section Surjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`, evaluation of `C^n` sections at a
point is surjective: every fibre vector is the value of a global `C^n` section. -/
theorem evalLinearMap_surjective (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (x : M) :
    Function.Surjective (evalLinearMap I F n V x) := fun v ↦ by
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F n v
  exact ⟨⟨s, hs⟩, by simpa using hsx⟩

section LiftModel

open scoped Topology

variable (I F V) in
/-- Compose `FiberBundle.contMDiffExtendₗ I F V x` with `(trivializationAt F V x).symmL ℝ x`,
producing an `ℝ`-linear lift from the model fibre `F` to global `C^n` sections agreeing near `x`
with the constant-coordinate local sections of `trivializationAt F V x`. -/
noncomputable def liftModel (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (x : M) :
    F →ₗ[ℝ] Cₛ^n⟮I; F, V⟯ :=
  let L := (FiberBundle.contMDiffExtendₗ I F V x).comp
    ((FiberBundle.trivializationAt F V x).symmL ℝ x).toLinearMap
  { toFun u := ⟨L u, FiberBundle.contMDiff_contMDiffExtend I F _⟩
    map_add' u₁ u₂ := by ext y; exact congr_fun (L.map_add u₁ u₂) y
    map_smul' c u := by ext y; exact congr_fun (L.map_smul c u) y }

/-- `ContMDiffSection.liftModel` evaluates pointwise to `FiberBundle.contMDiffExtend` of
`(trivializationAt F V x).symmL ℝ x u`. -/
theorem liftModel_apply {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (x : M) (u : F) (y : M) :
    liftModel I F V n x u y =
      FiberBundle.contMDiffExtend I F ((FiberBundle.trivializationAt F V x).symmL ℝ x u) y := by
  rfl

/-- Near `x`, `ContMDiffSection.liftModel` agrees with the constant-coordinate local sections of
`trivializationAt F V x`. -/
theorem liftModel_eventuallyEq {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (x : M) (u : F) :
    ∀ᶠ y in 𝓝 x, liftModel I F V n x u y = (FiberBundle.trivializationAt F V x).symmL ℝ y u := by
  let e := FiberBundle.trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  filter_upwards [FiberBundle.eventually_contMDiffExtend_eq_extend I F (e.symmL ℝ x u),
    e.open_baseSet.mem_nhds hx] with y hy hye
  rw [liftModel_apply, hy, FiberBundle.extend, Trivialization.symmL_apply e hx,
    Trivialization.symmL_apply e hye]
  simp [e, hx]

/-- At the base point `x`, `ContMDiffSection.liftModel` evaluates to
`(trivializationAt F V x).symmL`. -/
@[simp]
theorem liftModel_apply_self {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] (x : M) (u : F) :
    liftModel I F V n x u x = (FiberBundle.trivializationAt F V x).symmL ℝ x u :=
  (liftModel_eventuallyEq x u).self_of_nhds

end LiftModel

end Surjective

section CompactSupport

open Set
open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} [ENat.LEInfty n]
  [IsManifold I n M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle n F V I]

/-- In a `C^n` vector bundle over a `C^n` manifold, `n ≤ ∞`, every vector `v` of the fibre over
`x₀` is the value at `x₀` of a `C^n` section (smooth when `n = ∞`) whose closed support is compact
and contained in any prescribed neighbourhood `U` of `x₀`. -/
theorem exists_apply_eq_isCompact_tsupport_subset (x₀ : M) (v : V x₀) {U : Set M}
    (hU : U ∈ 𝓝 x₀) :
    ∃ s : Cₛ^n⟮I; F, V⟯, s x₀ = v ∧ IsCompact s.tsupport ∧ s.tsupport ⊆ U := by
  obtain ⟨t, ht, htv⟩ := FiberBundle.exists_contMDiff_section_eq I F n v
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hU
  let s : Cₛ^n⟮I; F, V⟯ :=
    ⟨(ρ : M → ℝ) • t, ρ.contMDiff_of_isManifold.smul_section ht⟩
  have hsρ : s.tsupport ⊆ _root_.tsupport ρ :=
    (tsupport_subset_iff (_root_.isClosed_tsupport _)).2 fun x hx ↦ by
      simp [s, image_eq_zero_of_notMem_tsupport (f := (ρ : M → ℝ)) hx]
  exact ⟨s, by simp [s, htv],
    ρ.hasCompactSupport.isCompact.of_isClosed_subset s.isClosed_tsupport hsρ, hsρ.trans hρ⟩

omit [FiniteDimensional ℝ E] [ENat.LEInfty n] [IsManifold I n M]
  [ContMDiffVectorBundle n F V I] in
/-- Let `ρ` be a `C^n` function on `M` whose closed support is compact and contained in the open
subset `U`. A `C^n` section `s` over `U` agrees wherever `ρ = 1` with a global compactly supported
`C^n` section whose closed support lies in `U`: the product of `s` with `ρ`, extended by zero. -/
theorem exists_isCompact_tsupport_subset_eq_of_eq_one_of_opens {U : TopologicalSpace.Opens M}
    (s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) n ρ) (hρc : HasCompactSupport ρ) (hρU : _root_.tsupport ρ ⊆ U) :
    ∃ t : Cₛ^n⟮I; F, V⟯,
      IsCompact t.tsupport ∧ t.tsupport ⊆ U ∧ ∀ y : U, ρ y = 1 → t y = s y := by
  -- The function `ρ` restricted to `U` has compact support, since `tsupport ρ ⊆ U`; the
  -- ascription elaborates the closed support of `ρ ∘ Subtype.val` as that of `f`.
  let f : C^n⟮I, U; ℝ⟯ := ⟨ρ ∘ Subtype.val, hρ.comp contMDiff_subtypeVal⟩
  have hf : HasCompactSupport f :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hρc.isCompact
      fun y hy ↦ ⟨⟨y, hρU hy⟩, rfl⟩).of_isClosed_subset (_root_.isClosed_tsupport _)
      (tsupport_comp_subset_preimage ρ continuous_subtypeVal :)
  let t : compactlySupported I F n ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) :=
    ⟨f • s, smul_function_mem_compactlySupported_of_hasCompactSupport f hf s⟩
  refine ⟨extendByZero t, mem_compactlySupported.1 (extendByZero_mem_compactlySupported t),
    by rw [tsupport_extendByZero]; rintro _ ⟨x, -, rfl⟩; exact x.property, fun y hy ↦ ?_⟩
  rw [extendByZero_apply_of_mem, smul_apply]
  simp only [f, ContMDiffMap.coeFn_mk, Function.comp_apply, hy]
  -- The scalar action on the fibre of the pullback bundle over `y` is that on the fibre of `V`.
  exact one_smul ℝ (s y)

omit [ContMDiffVectorBundle n F V I] in
/-- Over a `C^n` manifold, `n ≤ ∞`, a `C^n` section of a vector bundle over an open subset `U`
agrees near any point of `U` with a global `C^n` section: its product with a smooth bump function
supported in `U`, extended by zero. -/
theorem exists_eventually_eq_of_opens {U : TopologicalSpace.Opens M}
    (s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) (x : U) :
    ∃ t : Cₛ^n⟮I; F, V⟯, ∀ᶠ y : U in 𝓝 x, t y = s y := by
  obtain ⟨ρ, -, hρU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.1
        (U.isOpen.mem_nhds x.property)
  obtain ⟨t, -, -, ht⟩ := exists_isCompact_tsupport_subset_eq_of_eq_one_of_opens s
    ρ.contMDiff_of_isManifold ρ.hasCompactSupport hρU
  exact ⟨t, ((continuous_subtypeVal.tendsto x).eventually ρ.eventuallyEq_one).mono ht⟩

omit [ContMDiffVectorBundle n F V I] in
/-- A global `C^n` section agreeing near `x` with a `C^n` section `s` over the open subset `U`,
chosen by `ContMDiffSection.exists_eventually_eq_of_opens`. -/
noncomputable def extendAt {U : TopologicalSpace.Opens M}
    (s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) (x : U) :
    Cₛ^n⟮I; F, V⟯ :=
  (exists_eventually_eq_of_opens s x).choose

omit [ContMDiffVectorBundle n F V I] in
/-- `ContMDiffSection.extendAt s x` agrees with `s` near `x`. -/
theorem eventually_extendAt {U : TopologicalSpace.Opens M}
    (s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) (x : U) :
    ∀ᶠ y : U in 𝓝 x, extendAt s x y = s y :=
  (exists_eventually_eq_of_opens s x).choose_spec

end CompactSupport

section OpensGerm

open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {U : TopologicalSpace.Opens M}

/-- Global sections agreeing near `x` with two sections over the open subset `U` have a sum
agreeing near `x` with their sum. -/
theorem eventually_add_eq_of_opens
    {s s' : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯} {x : U}
    {t t' : Cₛ^n⟮I; F, V⟯} (h : ∀ᶠ y : U in 𝓝 x, t y = s y)
    (h' : ∀ᶠ y : U in 𝓝 x, t' y = s' y) :
    ∀ᶠ y : U in 𝓝 x, (t + t') y = (s + s') y := by
  filter_upwards [h, h'] with y hy hy'
  rw [coe_add, Pi.add_apply, hy, hy']
  -- The sum in the fibre of `V` over `y` is the sum in the fibre of the pullback bundle.
  rfl

/-- A global section agreeing near `x` with a section over the open subset `U` has a multiple
agreeing near `x` with the same multiple. -/
theorem eventually_smul_eq_of_opens
    {s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯} {x : U}
    {t : Cₛ^n⟮I; F, V⟯} (c : ℝ) (h : ∀ᶠ y : U in 𝓝 x, t y = s y) :
    ∀ᶠ y : U in 𝓝 x, (c • t) y = (c • s) y := by
  filter_upwards [h] with y hy
  rw [coe_smul, Pi.smul_apply, hy]
  -- The scalar action on the fibre of `V` over `y` is that on the fibre of the pullback bundle.
  rfl

/-- A global section `t` agreeing near `x` with a section `s` over the open subset `U`, multiplied
by a function `g` on `M` agreeing near `x` with a function `h` on `U`, agrees near `x` with
`h • s`. -/
theorem eventually_smul_function_eq_of_opens
    {s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯} {x : U}
    {t : Cₛ^n⟮I; F, V⟯} {g : C^n⟮I, M; ℝ⟯} {h : C^n⟮I, U; ℝ⟯}
    (hg : (g : M → ℝ) ∘ Subtype.val =ᶠ[𝓝 x] h) (ht : ∀ᶠ y : U in 𝓝 x, t y = s y) :
    ∀ᶠ y : U in 𝓝 x, (g • t) y = (h • s) y := by
  filter_upwards [hg, ht] with y hgy hy
  rw [smul_apply, smul_apply, ← hgy, hy]
  -- The scalar action on the fibre of `V` over `y` is that on the fibre of the pullback bundle.
  rfl

end OpensGerm

section LocalExtension

open Set
open scoped Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  [ENat.LEInfty n] {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Every section `s` that is `C^n` (`n ≤ ∞`) on a neighbourhood `U` of a compact set `K`
extends to a global compactly supported `C^n` section agreeing with `s` on a neighbourhood of `K`
and with closed support contained in `U`. -/
theorem exists_eventuallyEq_isCompact_tsupport_subset {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ 𝓝ˢ K) {s : ∀ x, V x} (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (T% s) U) :
    ∃ s' : Cₛ^n⟮I; F, V⟯,
      (∀ᶠ x in 𝓝ˢ K, s' x = s x) ∧ IsCompact s'.tsupport ∧ s'.tsupport ⊆ U := by
  obtain ⟨σ, hσ, hσ1, hσc, hσU, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hU)
  let s' : Cₛ^n⟮I; F, V⟯ :=
    ⟨σ • s, (hσ.of_le ENat.LEInfty.out).contMDiffOn.smul_section_of_tsupport
      isOpen_interior hσU (hs.mono interior_subset)⟩
  have hs'σ : s'.tsupport ⊆ _root_.tsupport σ :=
    (tsupport_subset_iff (_root_.isClosed_tsupport _)).2 fun x hx ↦ by
      simp [s', image_eq_zero_of_notMem_tsupport hx]
  exact ⟨s', hσ1.mono fun x hx ↦ by simp [s', hx],
    hσc.isCompact.of_isClosed_subset s'.isClosed_tsupport hs'σ,
    hs'σ.trans (hσU.trans interior_subset)⟩

/-- A `C^n` coordinate function on an open neighbourhood `U` of a compact set `K` in a
bundle trivialization is realized by a global `C^n` section near `K`. Its closed support is
compact and contained in `U`. -/
theorem _root_.Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq
    [ContMDiffVectorBundle n F V I] (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUt : U ⊆ t.baseSet)
    {g : M → F} (hg : ContMDiffOn I 𝓘(ℝ, F) n g U) :
    ∃ s : Cₛ^n⟮I; F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (fun z ↦ (t ⟨z, s z⟩).2) =ᶠ[𝓝ˢ K] g := by
  have hUK : U ∈ 𝓝ˢ K := eventually_nhdsSet_iff_forall.2 fun x hx ↦ hU.mem_nhds (hKU hx)
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (T% fun z ↦ t.symm z (g z)) U := by
    refine (t.contMDiffOn_section_iff hU hUt).2 (hg.congr fun z hz ↦ ?_)
    rw [t.apply_mk_symm (hUt hz)]
  obtain ⟨s, heq, hc, hsub⟩ := exists_eventuallyEq_isCompact_tsupport_subset hK hUK hs
  refine ⟨s, hc, hsub, ?_⟩
  filter_upwards [heq, hUK] with z hz hzU
  rw [hz, t.apply_mk_symm (hUt hzU)]

/-- A `C^n` section `s` (`n ≤ ∞`) of a vector bundle over an open subset `U` agrees near any
compact subset `K` of `U` with a global compactly supported `C^n` section whose closed support lies
in `U`: the product of `s` with a smooth cutoff equal to `1` near `K` and supported in `U`,
extended by zero. -/
theorem exists_eventuallyEq_isCompact_tsupport_subset_of_opens {U : TopologicalSpace.Opens M}
    (s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) {K : Set U}
    (hK : IsCompact K) :
    ∃ t : Cₛ^n⟮I; F, V⟯,
      IsCompact t.tsupport ∧ t.tsupport ⊆ U ∧ ∀ᶠ y : U in 𝓝ˢ K, t y = s y := by
  obtain ⟨σ, hσ, hσ1, hσc, hσU, -⟩ :=
    (hK.image continuous_subtypeVal).exists_contMDiff_one_nhds_tsupport_subset I U.isOpen
      (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  obtain ⟨t, htc, htU, ht⟩ := exists_isCompact_tsupport_subset_eq_of_eq_one_of_opens s
    (hσ.of_le ENat.LEInfty.out) hσc hσU
  refine ⟨t, htc, htU, eventually_nhdsSet_iff_forall.2 fun x hx ↦ ?_⟩
  exact (continuous_subtypeVal.continuousAt.eventually
    (hσ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hx)))).mono ht

/-- **Cutting off a section near a compact set.** For a compact set `K` and a `C^n` section `h`
(`n ≤ ∞`) there is a `C^n` section `h'` with compact support such that `f • h = f • h'` for
every `C^n` function `f` with values in a nontrivially normed field `𝕜` that is a normed
`ℝ`-algebra (e.g. `ℂ`), acting fibrewise, that is supported in `K`. The section `h'` is built
by `ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset` to agree with `h` near
`K`; only the identity `f • h = f • h'` is recorded. -/
theorem _root_.IsCompact.exists_isCompact_tsupport_forall_smul_eq (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] {K : Set M} (hK : IsCompact K)
    (h : Cₛ^n⟮I; F, V⟯) :
    ∃ h' : Cₛ^n⟮I; F, V⟯, IsCompact h'.tsupport ∧
      ∀ f : C^n⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯, _root_.tsupport f ⊆ K → f • h = f • h' := by
  obtain ⟨h', hh', hc, -⟩ := exists_eventuallyEq_isCompact_tsupport_subset hK
    Filter.univ_mem h.contMDiff.contMDiffOn
  refine ⟨h', hc, fun f hf ↦ ?_⟩
  ext x
  by_cases hx : x ∈ _root_.tsupport f
  · simp only [smul_apply_of_normedAlgebra, hh'.self_of_nhdsSet x (hf hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end LocalExtension

end ContMDiffSection

open Set in
/-- A section along a map on a set with closed image extends globally if it extends locally
near each point of the image. The extension can be chosen to vanish outside any prescribed
open neighbourhood of the image. -/
theorem IsClosed.exists_contMDiffSection_extension
    {E F H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    {n : ℕ∞} {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {f : M → N} {K : Set M} (hK : IsClosed (f '' K)) {U : Set N}
    (hU : IsOpen U) (hKU : f '' K ⊆ U) (s : (x : M) → V (f x))
    (hloc : ∀ x ∈ K, ∃ W ∈ 𝓝 (f x), ∃ σ : (y : N) → V y,
      ContMDiffOn J (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) W ∧
        ∀ y ∈ K, f y ∈ W → σ (f y) = s y) :
    ∃ σ : Cₛ^n⟮J; F, V⟯, (∀ x ∈ K, σ (f x) = s x) ∧ ∀ y ∉ U, σ y = 0 := by
  -- The admissible values at `y`: those of `s` at the points of `K` over `y`, and `0` off `U`.
  let t : (y : N) → Set (V y) := fun y ↦
    (⋂ x ∈ K, ⋂ (h : f x = y), {h ▸ s x}) ∩ {v | y ∉ U → v = 0}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y
    refine (convex_iInter₂ fun x _ ↦ convex_iInter fun h ↦ convex_singleton _).inter ?_
    by_cases hy : y ∈ U
    · simpa [hy] using convex_univ
    · simp [hy]
  have hlocal : ∀ y₀ : N, ∃ W ∈ 𝓝 y₀, ∃ σ : (y : N) → V y,
      ContMDiffOn J (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) W ∧
        ∀ y ∈ W, σ y ∈ t y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ f '' K
    · obtain ⟨x, hx, rfl⟩ := hy₀
      obtain ⟨W, hW, σ, hσ, hσf⟩ := hloc x hx
      refine ⟨W ∩ U, Filter.inter_mem hW (hU.mem_nhds (hKU ⟨x, hx, rfl⟩)), σ,
        hσ.mono inter_subset_left, fun y hy ↦ ⟨?_, fun h ↦ absurd hy.2 h⟩⟩
      simp only [mem_iInter, mem_singleton_iff]
      rintro x' hx' rfl
      exact hσf x' hx' hy.1
    · refine ⟨(f '' K)ᶜ, hK.isOpen_compl.mem_nhds hy₀, fun y ↦ 0,
        (Bundle.contMDiff_zeroSection ℝ V).contMDiffOn, fun y hy ↦ ⟨?_, fun _ ↦ rfl⟩⟩
      simp only [mem_iInter, mem_singleton_iff]
      rintro x hx rfl
      exact absurd ⟨x, hx, rfl⟩ hy
  obtain ⟨σ, hσ⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local (F_fiber := F) J V t ht hlocal
  refine ⟨σ, fun x hx ↦ ?_, fun y hy ↦ (hσ y).2 hy⟩
  have h := (hσ (f x)).1
  simp only [mem_iInter, mem_singleton_iff] at h
  exact h x hx rfl
