/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.ParallelTransport
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.FiberNorm
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Holder.FiberNorm
import TauCeti.Topology.VectorBundle.Riemannian.ContinuousMultilinearMap

/-!
# Iterated covariant derivatives of Hölder sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary modelled on `E`, and let `∇ᵀ` and `∇` be smooth connections on `TM` and
`V`. The `j`-th covariant derivative `∇ʲs` of a section `s` of `V`
(`CovariantDerivative.iteratedCovariantDerivative`) is a section of the bundle `Mult^j(TM, V)` of
`V`-valued covariant tensors of rank `j`, which is read in the charts of the atlas
`TauCeti.FiniteBundleAtlas.tangentMultilinear` on the charts of an atlas of `V`. This file shows
that for `α ≤ 1` it maps sections of class `C^{k+j,α}` to sections of class `C^{k,α}`
(`CovariantDerivative.memHolderSection_iteratedCovariantDerivative`), and that conversely a `Cʲ`
section whose `j`-th covariant derivative is of class `C^{k,α}` is of class `C^{k+j,α}`
(`CovariantDerivative.memHolderSection_iteratedCovariantDerivative_iff`). The `j`-th covariant
derivative is moreover a bounded operator from `C^{k+j,α}(V)` to `C^{k,α}(Mult^j(TM, V))`
(`CovariantDerivative.iteratedCovariantDerivativeHolderL`).

Taking `k = 0` above, a `Cʲ` section `s` is of class `C^{j,α}` exactly when `∇ʲs` is of class
`C^{0,α}`. Combined with the characterization of `C^{0,α}` by parallel transport for `0 < α ≤ 1`
(`TauCeti.FiniteBundleAtlas.memHolderSection_zero_iff_exists_hasParallelIncrementLE`), and with
`TauCeti.FiniteBundleAtlas.memHolderSection_exponent_zero_iff_contMDiff` for `α = 0`, this describes
`C^{j,α}(V)` without charts for `α ≤ 1`: it consists of the `Cʲ` sections `s` for which `∇ʲs`
differs from its parallel transport along `C¹` curves of small length `ℓ` by `O(ℓ ^ α)`. The norm of
`C^{j,α}(V)` given by a finite atlas is equivalent to the sum of the suprema of the fibre norms of
`∇ˡs`, `l ≤ j`, and the least `κ ≥ 0` such that this difference is at most `κ ℓ ^ α` for all `C¹`
curves of length `ℓ ≤ δ`, where `δ > 0` is sufficiently small and fixed for all sections.

The step from `∇ʲs` to `∇ʲ⁺¹s` is the total covariant derivative
`(∇B)(u₀, u₁, …, u_j) = (∇_{u₀} B)(u₁, …, u_j)`. In each chart it is read as the covariant
derivative of `B` for the connection induced on `Mult^j(TM, V)`, followed by the constant isometry
`(E →L[ℝ] Mult^j(E, F)) ≃ Mult^(j+1)(E, F)` which uncurries the first variable
(`CovariantDerivative.coord_totalCovariantDerivative`). A constant linear map of the values
preserves `C^{k,α}` readings, so the statement follows from the one for a single connection
(`IsCovariantDerivativeOn.memHolderSection_tangentHom`), and the converse and the norm bounds from
`IsCovariantDerivativeOn.memHolderSection_tangentHom_iff` and
`IsCovariantDerivativeOn.exists_norm_le_mul_add_norm_holderL`, by induction on `j`. The norm bounds
need an atlas with convex chart images, which may be assumed since the space and its norm, up to
equivalence, do not depend on the atlas (`TauCeti.HolderSection.exists_norm_atlasEquiv_le`).

The induction on `j`, the reduction to `C^{0,α}` for `Mult^j(TM, V)` and the independence of the
connections follow the arguments for little Hölder sections in
`TauCeti/Geometry/Manifold/VectorBundle/Holder/Little/IteratedCovariantDerivative.lean`, where the
corresponding statements are
`CovariantDerivative.mem_littleHolder_iff_of_toSection_eq_totalCovariantDerivative`,
`CovariantDerivative.mem_littleHolder_iff_of_toSection_eq_iteratedCovariantDerivative`,
`TauCeti.HolderSection.mem_littleHolder_iff_forall_exists_hasParallelIncrementLE` and
`TauCeti.HolderSection.forall_exists_hasParallelIncrementLE_iff_of_connections`.

## Main definitions

* `CovariantDerivative.totalCovariantDerivativeHolderL`: the total covariant derivative as a
  bounded operator from `C^{k+1,α}` to `C^{k,α}` tensor fields.
* `CovariantDerivative.iteratedCovariantDerivativeHolderL`: the `j`-th covariant derivative as a
  bounded operator from `C^{k+j,α}` sections to `C^{k,α}` tensor fields.

## Main results

* `CovariantDerivative.memHolderSection_totalCovariantDerivative`: the total covariant derivative
  maps `C^{k+1,α}` tensor fields to `C^{k,α}` tensor fields.
* `CovariantDerivative.memHolderSection_iteratedCovariantDerivative`: the `j`-th covariant
  derivative maps `C^{k+j,α}` sections to `C^{k,α}` tensor fields.
* `CovariantDerivative.memHolderSection_totalCovariantDerivative_iff` and
  `CovariantDerivative.memHolderSection_iteratedCovariantDerivative_iff`: these derivatives detect
  Hölder regularity. In `CovariantDerivative.memHolderSection_succ_iff_totalCovariantDerivative` and
  `CovariantDerivative.memHolderSection_add_iff_iteratedCovariantDerivative` the differentiability
  of the section is part of the characterization instead of a hypothesis.
* `CovariantDerivative.iteratedCovariantDerivativeHolderL_succ` and
  `CovariantDerivative.norm_iteratedCovariantDerivativeHolderL_zero`: the recursion of the bounded
  operators, which starts with an isometry.
* `CovariantDerivative.norm_eq_norm_of_toSection_eq_totalCovariantDerivative`: the covariant
  derivative of a tensor field for the induced connection has the norm of its total covariant
  derivative.
* `CovariantDerivative.exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL`: the norm of a
  `C^{k+1,α}` tensor field is bounded by its fibre norms and the norm of its total covariant
  derivative.
* `CovariantDerivative.exists_norm_le_mul_norm_of_toSection_eq_iteratedCovariantDerivative`: the
  `j`-th covariant derivative is bounded from `C^{k+j,α}` to `C^{k,α}`.
* `TauCeti.FiniteBundleAtlas.memHolderSection_iff_contMDiff_and_exists_hasParallelIncrementLE`:
  `C^{k,α}` sections through parallel transport of the `k`-th covariant derivative.
* `TauCeti.exists_hasParallelIncrementLE_iff_of_connections`: the condition on parallel transport
  does not depend on the connections.
* `HolderSection.exists_norm_le_mul_add_of_toSection_eq_iteratedCovariantDerivative`, in the
  namespace `TauCeti`: conversely, the norm of `w` is bounded by the fibre norms of its covariant
  derivatives of order less than `j` and the norm of `∇ʲw`.
* `HolderSection.exists_forall_norm_iteratedCovariantDerivative_le_and_hasParallelIncrementLE` and
  `HolderSection.exists_norm_le_mul_add_of_hasParallelIncrementLE_iteratedCovariantDerivative`, in
  the namespace `TauCeti`: the equivalence of the norm given by a finite atlas with the one given by
  covariant derivatives and parallel transport.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4 (total covariant derivatives and parallel transport).
* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
-/

public section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff NNReal

universe u

namespace CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  (A : FiniteBundleAtlas E M F V) {j k : ℕ} {α : ℝ≥0}

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]

variable {A}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- The chart images of the atlas of `Mult^j(TM, V)`-valued one-forms are those of the atlas of
`Mult^(j+1)(TM, V)`. -/
private theorem image_tangentHom_tangentMultilinear (i : Fin A.n) :
    (A.tangentMultilinear j).tangentHom.image i = (A.tangentMultilinear (j + 1)).image i := by
  simp [(A.tangentMultilinear j).image_tangentHom i]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- In each chart, the reading of the covariant derivative `∇B` of a section `B` of
`Mult^j(TM, V)`, for the induced connection, is the reading of the total covariant derivative of
`B` curried in the first variable. -/
private theorem coord_continuousMultilinearMap_eq
    (B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (i : Fin A.n) {y : E} (hy : y ∈ (A.tangentMultilinear j).tangentHom.image i) :
    (A.tangentMultilinear j).tangentHom.coord i (covT.continuousMultilinearMap (Fin j) cov B) y =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
        ((A.tangentMultilinear (j + 1)).coord i (totalCovariantDerivative covT cov j B) y) := by
  have hy' : y ∈ A.image i := by simpa [(A.tangentMultilinear j).image_tangentHom i] using hy
  rw [coord_totalCovariantDerivative covT cov A B i hy', LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- The curried and the uncurried total covariant derivative have the same Hölder regularity: they
differ by a constant isometry in every chart. -/
private theorem memHolderSection_tangentHom_iff_totalCovariantDerivative
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)} :
    (A.tangentMultilinear j).tangentHom.MemHolderSection k α
        (covT.continuousMultilinearMap (Fin j) cov B) ↔
      (A.tangentMultilinear (j + 1)).MemHolderSection k α
        (totalCovariantDerivative covT cov j B) := by
  have himage := image_tangentHom_tangentMultilinear (A := A) (j := j)
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
  refine ⟨fun h ↦ h.of_coord_eq_clm_apply (A := (A.tangentMultilinear j).tangentHom)
    (B := A.tangentMultilinear (j + 1)) (fun i : Fin A.n ↦ i)
    (fun i ↦ (himage i).ge)
    (fun _ ↦ (e.symm : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F)) fun i y hy ↦ ?_,
    fun h ↦ h.of_coord_eq_clm_apply (A := A.tangentMultilinear (j + 1))
    (B := (A.tangentMultilinear j).tangentHom) (fun i : Fin A.n ↦ i)
    (fun i ↦ (himage i).le)
    (fun _ ↦ (e : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F →L[ℝ]
      E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F))
    fun i y hy ↦ coord_continuousMultilinearMap_eq covT cov B i hy⟩
  rw [coord_continuousMultilinearMap_eq covT cov B i ((himage i).ge hy)]
  exact (e.symm_apply_apply _).symm

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- The zeroth covariant derivative `∇⁰s` has the Hölder regularity of `s`: in every chart their
readings differ by a constant isometry. -/
private theorem memHolderSection_iteratedCovariantDerivative_zero_iff {s : ∀ x, V x} :
    (A.tangentMultilinear 0).MemHolderSection k α (iteratedCovariantDerivative covT cov 0 s) ↔
      A.MemHolderSection k α s := by
  set e := continuousMultilinearCurryFin0 ℝ E F
  refine ⟨fun h ↦ h.of_coord_eq_clm_apply (A := A.tangentMultilinear 0) (B := A)
    (fun i : Fin A.n ↦ i)
    (fun i ↦ (A.image_tangentMultilinear 0 i).ge)
    (fun _ ↦ (e : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F →L[ℝ] F)) fun i y hy ↦ ?_,
    fun h ↦ h.of_coord_eq_clm_apply (A := A) (B := A.tangentMultilinear 0)
    (fun i : Fin A.n ↦ i)
    (fun i ↦ (A.image_tangentMultilinear 0 i).le)
    (fun _ ↦ (e.symm : F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F)) fun i y hy ↦
      coord_iteratedCovariantDerivative_zero covT cov A s i
        ((A.image_tangentMultilinear 0 i).le hy)⟩
  rw [coord_iteratedCovariantDerivative_zero covT cov A s i hy]
  exact (e.apply_symm_apply _).symm

/-- **Hölder regularity is detected by the total covariant derivative.** For smooth connections and
`α ≤ 1`, a section `B` of `Mult^j(TM, V)` has `C^{k+1,α}` readings if and only if it is
differentiable and its total covariant derivative has `C^{k,α}` readings. -/
theorem memHolderSection_succ_iff_totalCovariantDerivative (hα : α ≤ 1)
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)} :
    (A.tangentMultilinear j).MemHolderSection (k + 1) α B ↔
      MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F))
        (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
          (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) y) (V y))
          x (B x)) ∧
        (A.tangentMultilinear (j + 1)).MemHolderSection k α
          (totalCovariantDerivative covT cov j B) := by
  have := A.t2Space
  have hs : ContMDiffCovariantDerivative (covT.continuousMultilinearMap (Fin j) cov) (k + 1) :=
    mod_cast contMDiffCovariantDerivative_continuousMultilinearMap covT cov (k + 1)
  rw [← memHolderSection_tangentHom_iff_totalCovariantDerivative]
  exact (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
    |>.memHolderSection_succ_iff hs.contMDiff (A.tangentMultilinear j) hα

/-- **Hölder regularity of the total covariant derivative.** For smooth connections and `α ≤ 1`,
the total covariant derivative maps sections of `Mult^j(TM, V)` with `C^{k+1,α}` readings to
sections of `Mult^(j+1)(TM, V)` with `C^{k,α}` readings. -/
theorem memHolderSection_totalCovariantDerivative (hα : α ≤ 1)
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hB : (A.tangentMultilinear j).MemHolderSection (k + 1) α B) :
    (A.tangentMultilinear (j + 1)).MemHolderSection k α
      (totalCovariantDerivative covT cov j B) :=
  ((memHolderSection_succ_iff_totalCovariantDerivative covT cov hα).1 hB).2

/-- **Hölder regularity of the iterated covariant derivatives.** For smooth connections and
`α ≤ 1`, the `j`-th covariant derivative of a section of `V` with `C^{k+j,α}` readings is a section
of `Mult^j(TM, V)` with `C^{k,α}` readings. -/
theorem memHolderSection_iteratedCovariantDerivative (hα : α ≤ 1) {s : ∀ x, V x}
    (hs : A.MemHolderSection (k + j) α s) :
    (A.tangentMultilinear j).MemHolderSection k α (iteratedCovariantDerivative covT cov j s) := by
  induction j generalizing k with
  | zero => exact (memHolderSection_iteratedCovariantDerivative_zero_iff covT cov).2 hs
  | succ j ih =>
    rw [iteratedCovariantDerivative_succ]
    exact memHolderSection_totalCovariantDerivative covT cov hα
      (ih (by rwa [add_right_comm, add_assoc]))

/-- **The total covariant derivative detects Hölder regularity.** For smooth connections and
`α ≤ 1`, a differentiable section of `Mult^j(TM, V)` is of class `C^{k+1,α}` if and only if its
total covariant derivative is of class `C^{k,α}`. -/
theorem memHolderSection_totalCovariantDerivative_iff (hα : α ≤ 1)
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hB : MDifferentiable 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F))
      fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) x (B x)) :
    (A.tangentMultilinear (j + 1)).MemHolderSection k α (totalCovariantDerivative covT cov j B) ↔
      (A.tangentMultilinear j).MemHolderSection (k + 1) α B := by
  refine ⟨fun h ↦ (memHolderSection_succ_iff_totalCovariantDerivative covT cov hα).2 ⟨hB, h⟩,
    memHolderSection_totalCovariantDerivative covT cov hα⟩

/-- **The iterated covariant derivatives detect Hölder regularity.** For smooth connections and
`α ≤ 1`, a `Cʲ` section of `V` is of class `C^{k+j,α}` if and only if its `j`-th covariant
derivative is of class `C^{k,α}`. -/
theorem memHolderSection_iteratedCovariantDerivative_iff (hα : α ≤ 1) {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) j fun x ↦ TotalSpace.mk' F x (s x)) :
    (A.tangentMultilinear j).MemHolderSection k α (iteratedCovariantDerivative covT cov j s) ↔
      A.MemHolderSection (k + j) α s := by
  refine ⟨fun h ↦ ?_, memHolderSection_iteratedCovariantDerivative covT cov hα⟩
  induction j generalizing k with
  | zero => exact (memHolderSection_iteratedCovariantDerivative_zero_iff covT cov).1 h
  | succ j ih =>
    have hn (l : ℕ) : (l : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
    -- The `j`-th covariant derivative of the `C^{j+1}` section `s` is `C¹`.
    have hj : (A.tangentMultilinear j).MemHolderSection 1 0
        (iteratedCovariantDerivative covT cov j s) :=
      memHolderSection_iteratedCovariantDerivative covT cov zero_le_one
        ((memHolderSection_exponent_zero_iff_contMDiff (n := ∞) (hn _)).2
          (by rwa [add_comm 1 j]))
    have hj' := (memHolderSection_exponent_zero_iff_contMDiff (n := ∞) (hn _)).1 hj
    rw [iteratedCovariantDerivative_succ] at h
    have := ih (hs.of_le (by norm_cast; omega))
      ((memHolderSection_totalCovariantDerivative_iff covT cov hα
        (hj'.mdifferentiable one_ne_zero)).1 h)
    rwa [add_right_comm, add_assoc] at this

/-- **Hölder regularity is detected by the iterated covariant derivatives.** For smooth connections
and `α ≤ 1`, a section `s` of `V` has `C^{k+j,α}` readings if and only if it is `Cʲ` and its `j`-th
covariant derivative has `C^{k,α}` readings. This is
`CovariantDerivative.memHolderSection_iteratedCovariantDerivative_iff` with the regularity `Cʲ` of
`s` as part of the characterization. -/
theorem memHolderSection_add_iff_iteratedCovariantDerivative (hα : α ≤ 1) {s : ∀ x, V x} :
    A.MemHolderSection (k + j) α s ↔
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) j (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        (A.tangentMultilinear j).MemHolderSection k α
          (iteratedCovariantDerivative covT cov j s) := by
  refine ⟨fun hs ↦ ⟨?_, memHolderSection_iteratedCovariantDerivative covT cov hα hs⟩,
    fun ⟨hj, h⟩ ↦ (memHolderSection_iteratedCovariantDerivative_iff covT cov hα hj).1 h⟩
  have hn : ((k + j : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) hn
  have := ContMDiffVectorBundle.of_le (F := F) (E := V) (IB := 𝓘(ℝ, E)) hn
  exact hs.contMDiff.of_le (mod_cast j.le_add_left k)

/-! ### Norms -/

open TauCeti.HolderSection

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- The total covariant derivative of a tensor field `B` and the covariant derivative of `B` for
the induced connection have the same Hölder norm: their readings correspond under the isometry which
uncurries the first variable. -/
theorem norm_eq_norm_of_toSection_eq_totalCovariantDerivative
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    {u : HolderSection (A.tangentMultilinear j).tangentHom k α}
    {v : HolderSection (A.tangentMultilinear (j + 1)) k α}
    (hu : toSection u = covT.continuousMultilinearMap (Fin j) cov B)
    (hv : toSection v = totalCovariantDerivative covT cov j B) : ‖u‖ = ‖v‖ :=
  (norm_eq_of_coord_eq_linearIsometryEquiv_apply (A := (A.tangentMultilinear j).tangentHom)
    (B := A.tangentMultilinear (j + 1)) (σ := fun i : Fin A.n ↦ i) Function.surjective_id
    (fun i : Fin A.n ↦ (A.image_tangentMultilinear (j + 1) i).trans
      (((A.tangentMultilinear j).image_tangentHom i).trans (A.image_tangentMultilinear j i)).symm)
    (fun _ ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm)
    fun (i : Fin A.n) y hy ↦ by
      rw [hv, hu]
      exact coord_totalCovariantDerivative covT cov A B i
        ((A.image_tangentMultilinear (j + 1) i).le hy)).symm

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- The zeroth covariant derivative preserves the Hölder norm: in every chart the readings differ by
a constant isometry. -/
private theorem norm_eq_of_toSection_eq_iteratedCovariantDerivative_zero
    {v : HolderSection A k α} {w : HolderSection (A.tangentMultilinear 0) k α}
    (h : toSection w = iteratedCovariantDerivative covT cov 0 (toSection v)) : ‖w‖ = ‖v‖ :=
  norm_eq_of_coord_eq_linearIsometryEquiv_apply (A := A) (B := A.tangentMultilinear 0)
    (σ := fun i : Fin A.n ↦ i) Function.surjective_id (A.image_tangentMultilinear 0)
    (fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F).symm) fun i y hy ↦ by
      rw [h]
      exact coord_iteratedCovariantDerivative_zero covT cov A _ i
        ((A.image_tangentMultilinear 0 i).le hy)

/-- For an atlas with convex chart images, the norm of a `C^{k+1,α}` tensor field is equivalent to
the supremum of its readings plus the norm of its total covariant derivative. -/
private theorem exists_norm_le_mul_add_of_totalCovariantDerivative_of_convex
    (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection (A.tangentMultilinear j) (k + 1) α)
      (v : HolderSection (A.tangentMultilinear (j + 1)) k α),
      toSection v = totalCovariantDerivative covT cov j (toSection w) →
      ‖v‖ ≤ C * ‖w‖ ∧ ∀ B : ℝ, 0 ≤ B →
        (∀ i, ∀ y ∈ (A.tangentMultilinear j).image i,
          ‖(A.tangentMultilinear j).coord i (toSection w) y‖ ≤ B) → ‖w‖ ≤ C * (B + ‖v‖) := by
  have := A.t2Space
  have hcov := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
  have hs : ContMDiffCovariantDerivative (covT.continuousMultilinearMap (Fin j) cov) (k + 1) :=
    mod_cast contMDiffCovariantDerivative_continuousMultilinearMap covT cov (k + 1)
  have hconv' : ∀ i, Convex ℝ ((A.tangentMultilinear j).image i : Set E) :=
    fun i : Fin A.n ↦ by simpa only [image_tangentMultilinear] using hconv i
  obtain ⟨C, hC⟩ :=
    hcov.exists_norm_le_mul_add_norm_holderL hs.contMDiff (A.tangentMultilinear j) hconv' hα
  set L := hcov.holderL hs.contMDiff (A.tangentMultilinear j) hconv' hα
  refine ⟨C + ‖L‖₊, fun w v hv ↦ ?_⟩
  have hLv : ‖L w‖ = ‖v‖ := norm_eq_norm_of_toSection_eq_totalCovariantDerivative covT cov
    (hcov.toSection_holderL hs.contMDiff _ hconv' hα w) hv
  refine ⟨hLv.ge.trans ((L.le_opNorm w).trans ?_), fun B hB hw ↦ (hC w B hB hw).trans ?_⟩
  · gcongr
    exact le_add_of_nonneg_left C.coe_nonneg
  · rw [hLv]
    gcongr
    exact le_self_add

/-- For an atlas with convex chart images, the norm of `w ∈ C^{k+j,α}(V)` is equivalent to the
supremum of the readings of its covariant derivatives of order less than `j` plus the norm of `∇ʲw`
in `C^{k,α}`. The order `k + j` is a variable `m`, so that no casts are needed in the induction. -/
private theorem exists_norm_le_mul_add_of_iteratedCovariantDerivative_of_convex
    (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1) {m : ℕ} (hm : m = k + j) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A m α) (v : HolderSection (A.tangentMultilinear j) k α),
      toSection v = iteratedCovariantDerivative covT cov j (toSection w) →
      ‖v‖ ≤ C * ‖w‖ ∧ ∀ B : ℝ, 0 ≤ B →
        (∀ l < j, ∀ i, ∀ y ∈ (A.tangentMultilinear l).image i,
          ‖(A.tangentMultilinear l).coord i
            (iteratedCovariantDerivative covT cov l (toSection w)) y‖ ≤ B) →
        ‖w‖ ≤ C * (B + ‖v‖) := by
  induction j generalizing k with
  | zero =>
    subst hm
    refine ⟨1, fun w v hv ↦ ?_⟩
    have h : ‖v‖ = ‖w‖ := norm_eq_of_toSection_eq_iteratedCovariantDerivative_zero covT cov hv
    exact ⟨by rw [h, NNReal.coe_one, one_mul], fun B hB _ ↦ by
      rw [← h, NNReal.coe_one, one_mul]
      exact le_add_of_nonneg_left hB⟩
  | succ j ih =>
    have hm' : m = k + 1 + j := by omega
    obtain ⟨C₁, h₁⟩ := ih hm'
    obtain ⟨C₂, h₂⟩ := exists_norm_le_mul_add_of_totalCovariantDerivative_of_convex
      (A := A) (j := j) (k := k) covT cov hconv hα
    refine ⟨C₂ * C₁ + C₁ * (1 + C₂), fun w v hv ↦ ?_⟩
    -- The `j`-th covariant derivative, as an element of `C^{k+1,α}(Mult^j(TM, V))`.
    obtain ⟨w', hw'⟩ := memHolderSection_iff_exists_toSection_eq.1
      (memHolderSection_iteratedCovariantDerivative (A := A) (k := k + 1) (j := j)
        (s := toSection w) covT cov hα (hm' ▸ memHolderSection_toSection w))
    obtain ⟨hv₂, hw₂⟩ := h₂ w' v (by rw [hv, hw', iteratedCovariantDerivative_succ])
    obtain ⟨hv₁, hw₁⟩ := h₁ w w' hw'
    push_cast
    refine ⟨?_, fun B hB hw ↦ ?_⟩
    · have h0 : 0 ≤ (C₁ * (1 + C₂) : ℝ) * ‖w‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hv₁ C₂.coe_nonneg]
    · have h := hw₁ B hB fun l hl ↦ hw l (hl.trans j.lt_succ_self)
      have h' := hw₂ B hB (by rw [hw']; exact hw j j.lt_succ_self)
      have h0 : 0 ≤ (C₂ * C₁ : ℝ) * (B + ‖v‖) + C₁ * ‖v‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h' C₁.coe_nonneg]

/-- **Boundedness of the iterated covariant derivatives.** For smooth connections and `α ≤ 1`, there
is `C` with `‖∇ʲw‖_{C^{k,α}} ≤ C ‖w‖_{C^{m,α}}` for every `w ∈ C^{m,α}(V)` with `m = k + j`, where
`∇ʲw` is an element `v` of `C^{k,α}(Mult^j(TM, V))`. -/
theorem exists_norm_le_mul_norm_of_toSection_eq_iteratedCovariantDerivative (hα : α ≤ 1) {m : ℕ}
    (hm : m = k + j) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A m α) (v : HolderSection (A.tangentMultilinear j) k α),
      toSection v = iteratedCovariantDerivative covT cov j (toSection w) → ‖v‖ ≤ C * ‖w‖ := by
  have := A.t2Space
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨A', hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨C, hC⟩ := exists_norm_le_mul_add_of_iteratedCovariantDerivative_of_convex
    covT cov hconv hα hm
  let e := atlasEquiv A A' m α hα (hn m)
  let e' := atlasEquiv (A'.tangentMultilinear j) (A.tangentMultilinear j) k α hα (hn k)
  refine ⟨‖e'.toContinuousLinearMap‖₊ * (C *
    ‖e.toContinuousLinearMap‖₊), fun w v hv ↦ ?_⟩
  have h := (hC (e w) (e'.symm v) (by
    rw [toSection_atlasEquiv_symm, toSection_atlasEquiv, hv])).1
  push_cast
  rw [mul_assoc, mul_assoc]
  calc ‖v‖ = ‖e' (e'.symm v)‖ := by rw [e'.apply_symm_apply]
    _ ≤ _ := e'.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := by
      gcongr
      exact h.trans (by gcongr; exact e.toContinuousLinearMap.le_opNorm w)

/-! ### The iterated covariant derivatives as bounded operators -/

/-- The total covariant derivative as a linear map `C^{k+1,α} → C^{k,α}`;
`totalCovariantDerivativeHolderL` is its bounded form. -/
private noncomputable def totalCovariantDerivativeHolder (hα : α ≤ 1) :
    HolderSection (A.tangentMultilinear j) (k + 1) α →ₗ[ℝ]
      HolderSection (A.tangentMultilinear (j + 1)) k α where
  toFun w := HolderSection.ofSection
    (totalCovariantDerivative covT cov j (HolderSection.toSection w))
    (memHolderSection_totalCovariantDerivative covT cov hα (memHolderSection_toSection w))
  map_add' w w' := HolderSection.ext <| funext fun x ↦ by
    ext u
    simp [(covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.add
      (HolderSection.mdifferentiableAt_toSection w x)
      (HolderSection.mdifferentiableAt_toSection w' x)]
  map_smul' c w := HolderSection.ext <| funext fun x ↦ by
    ext u
    simp [(covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.smul_const c
      (HolderSection.mdifferentiableAt_toSection w x)]

private theorem toSection_totalCovariantDerivativeHolder (hα : α ≤ 1)
    (w : HolderSection (A.tangentMultilinear j) (k + 1) α) :
    HolderSection.toSection (totalCovariantDerivativeHolder covT cov hα w) =
      totalCovariantDerivative covT cov j (HolderSection.toSection w) :=
  HolderSection.toSection_ofSection _ _

/-- **The total covariant derivative** as a bounded operator
`C^{k+1,α}(Mult^j(TM, V)) → C^{k,α}(Mult^(j+1)(TM, V))`, for smooth connections and `α ≤ 1`. It
sends an element to the total covariant derivative of its underlying section
(`CovariantDerivative.toSection_totalCovariantDerivativeHolderL`). -/
noncomputable def totalCovariantDerivativeHolderL (hα : α ≤ 1) :
    HolderSection (A.tangentMultilinear j) (k + 1) α →L[ℝ]
      HolderSection (A.tangentMultilinear (j + 1)) k α where
  toLinearMap := totalCovariantDerivativeHolder covT cov hα
  -- By the closed graph theorem it suffices that the readings at a point depend continuously on the
  -- element. In a chart they are `d Bᵢ + Zᵢ Bᵢ`, up to a constant isometry.
  cont := by
    have := FiniteDimensional.completeSpace ℝ F
    refine HolderSection.continuous_of_continuous_coord_chart (A := A.tangentMultilinear (j + 1))
      (totalCovariantDerivativeHolder covT cov hα) fun i x hx ↦ ?_
    have hy := (A.image_tangentMultilinear (j + 1) i).le
      ((A.tangentMultilinear (j + 1)).mem_image.2 ⟨x, hx, rfl⟩)
    have hy' := (A.image_tangentMultilinear j i).ge hy
    have hcov := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.mono
      (subset_univ ((A.tangentMultilinear j).triv i).baseSet)
    simp_rw [toSection_totalCovariantDerivativeHolder,
      coord_totalCovariantDerivative covT cov A _ i hy,
      hcov.coord_tangentHom_eq_fderiv_add_chartZeroOrder hy'
        (HolderSection.mdifferentiableAt_toSection _ _)]
    exact (LinearIsometryEquiv.continuous _).comp
      ((HolderSection.continuous_fderiv_coord_toSection hy').add
        ((ContinuousLinearMap.continuous _).comp (HolderSection.continuous_coord_toSection hy')))

/-- The bounded operator is the total covariant derivative on the underlying sections. -/
@[simp]
theorem toSection_totalCovariantDerivativeHolderL (hα : α ≤ 1)
    (w : HolderSection (A.tangentMultilinear j) (k + 1) α) :
    HolderSection.toSection (totalCovariantDerivativeHolderL covT cov hα w) =
      totalCovariantDerivative covT cov j (HolderSection.toSection w) :=
  toSection_totalCovariantDerivativeHolder covT cov hα w

/-- The `j`-th covariant derivative is a bounded operator on Hölder sections. -/
private theorem exists_forall_toSection_eq_iteratedCovariantDerivative (hα : α ≤ 1) {m : ℕ}
    (hm : m = k + j) :
    ∃ T : HolderSection A m α →L[ℝ] HolderSection (A.tangentMultilinear j) k α,
      ∀ w, HolderSection.toSection (T w) =
        iteratedCovariantDerivative covT cov j (HolderSection.toSection w) := by
  induction j generalizing k with
  | zero =>
    subst hm
    let T : HolderSection A m α →ₗ[ℝ] HolderSection (A.tangentMultilinear 0) m α :=
      { toFun w := HolderSection.ofSection
          (iteratedCovariantDerivative covT cov 0 (HolderSection.toSection w))
          (memHolderSection_iteratedCovariantDerivative covT cov hα (memHolderSection_toSection w))
        map_add' w w' := HolderSection.ext <| funext fun x ↦ by ext u; simp
        map_smul' c w := HolderSection.ext <| funext fun x ↦ by ext u; simp }
    refine ⟨T.mkContinuous 1 fun w ↦ ?_, fun w ↦ HolderSection.toSection_ofSection _ _⟩
    rw [one_mul]
    exact (norm_eq_of_toSection_eq_iteratedCovariantDerivative_zero covT cov
      (HolderSection.toSection_ofSection _ _)).le
  | succ j ih =>
    obtain ⟨T, hT⟩ := ih (k := k + 1) (by omega)
    exact ⟨totalCovariantDerivativeHolderL covT cov hα ∘L T, fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, toSection_totalCovariantDerivativeHolderL, hT,
        iteratedCovariantDerivative_succ]⟩

/-- **The `j`-th covariant derivative** as a bounded operator
`C^{m,α}(V) → C^{k,α}(Mult^j(TM, V))` for `m = k + j`, smooth connections and `α ≤ 1`. It sends an
element to the `j`-th covariant derivative of its underlying section
(`CovariantDerivative.toSection_iteratedCovariantDerivativeHolderL`), which determines it. The order
`m` is a variable, so that it need not be written as a sum. -/
noncomputable def iteratedCovariantDerivativeHolderL (hα : α ≤ 1) {m : ℕ} (hm : m = k + j) :
    HolderSection A m α →L[ℝ] HolderSection (A.tangentMultilinear j) k α :=
  (exists_forall_toSection_eq_iteratedCovariantDerivative covT cov hα hm).choose

/-- The bounded operator is the `j`-th covariant derivative on the underlying sections. -/
@[simp]
theorem toSection_iteratedCovariantDerivativeHolderL (hα : α ≤ 1) {m : ℕ} (hm : m = k + j)
    (w : HolderSection A m α) :
    HolderSection.toSection (iteratedCovariantDerivativeHolderL covT cov hα hm w) =
      iteratedCovariantDerivative covT cov j (HolderSection.toSection w) :=
  (exists_forall_toSection_eq_iteratedCovariantDerivative covT cov hα hm).choose_spec w

-- High priority: otherwise `Submodule.norm_coe` first rewrites the norm to that of the coercion.
/-- The zeroth covariant derivative preserves the norm: it only reads a section as the rank-`0`
tensor field of its values. -/
@[simp high]
theorem norm_iteratedCovariantDerivativeHolderL_zero (hα : α ≤ 1) {m : ℕ} (hm : m = k + 0)
    (w : HolderSection A m α) : ‖iteratedCovariantDerivativeHolderL covT cov hα hm w‖ = ‖w‖ := by
  cases hm
  exact norm_eq_of_toSection_eq_iteratedCovariantDerivative_zero covT cov
    (toSection_iteratedCovariantDerivativeHolderL covT cov hα rfl w)

/-- The `(j+1)`-th covariant derivative is the total covariant derivative of the `j`-th. -/
theorem iteratedCovariantDerivativeHolderL_succ (hα : α ≤ 1) {m : ℕ} (hm : m = k + (j + 1)) :
    iteratedCovariantDerivativeHolderL (A := A) covT cov hα hm =
      totalCovariantDerivativeHolderL covT cov hα ∘L
        iteratedCovariantDerivativeHolderL covT cov hα (hm.trans (by omega) : m = k + 1 + j) :=
  ContinuousLinearMap.ext fun w ↦ HolderSection.ext (by simp [iteratedCovariantDerivative_succ])

end CovariantDerivative

/-! ### Parallel transport -/

namespace TauCeti

open CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {k : ℕ} {α : ℝ≥0}

/-- **`C^{k,α}` sections through parallel transport of the `k`-th covariant derivative.** Let `covT`
and `cov` be smooth connections on `TM` and on a bundle `V` with a continuous fibre norm, let `cov'`
be any continuous connection on the bundle `Mult^k(TM, V)` with its operator norms, for instance the
one induced by `covT` and `cov`, and let `α ≤ 1`. A section `s` of `V` is of class `C^{k,α}`
exactly when it is `Cᵏ` and there are `κ` and `δ > 0` such that `∇ᵏs` differs from its parallel
transport along any `C¹` curve of length `ℓ ≤ δ` by at most `κ ℓ ^ α`.

The right-hand side does not mention the finite atlas `A`, and the left-hand side mentions neither
the connections nor the metrics. -/
theorem FiniteBundleAtlas.memHolderSection_iff_contMDiff_and_exists_hasParallelIncrementLE
    (hα : α ≤ 1)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
    (cov' : CovariantDerivative 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    [ContMDiffCovariantDerivative cov' 0] {s : ∀ x, V x} :
    A.MemHolderSection k α s ↔
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        ∃ κ, ∃ δ > (0 : ℝ),
          cov'.HasParallelIncrementLE α κ δ (iteratedCovariantDerivative covT cov k s) := by
  have := A.t2Space
  have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) hk
  have := ContMDiffVectorBundle.of_le (F := F) (E := V) (IB := 𝓘(ℝ, E)) hk
  refine ⟨fun h ↦ ⟨h.contMDiff, ?_⟩, fun ⟨hs, h⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := memHolderSection_iff_exists_toSection_eq.1
      (memHolderSection_iteratedCovariantDerivative (k := 0) covT cov hα (by rwa [zero_add]))
    obtain ⟨C, δ, hδ, hC⟩ := HolderSection.exists_forall_hasParallelIncrementLE
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A.tangentMultilinear k) cov' hα
    exact ⟨_, δ, hδ, hv ▸ hC v⟩
  · -- For `α = 0`, sections of class `C^{k,0}` are the `Cᵏ` sections.
    rcases eq_zero_or_pos α with rfl | hα₀
    · exact (memHolderSection_exponent_zero_iff_contMDiff hk).2 hs
    · simpa only [zero_add] using
        (memHolderSection_iteratedCovariantDerivative_iff (k := 0) covT cov hα hs).1
          ((memHolderSection_zero_iff_exists_hasParallelIncrementLE
            (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
            (V := fun x ↦
              ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
            (A := A.tangentMultilinear k) (cov := cov') hα₀ hα).2 h)

/-- **Independence of the connections.** For `α ≤ 1` and a `Cᵏ` section `s`, the condition that
the difference of `∇ᵏs` from its parallel transport along `C¹` curves of small length `ℓ` is
`O(ℓ ^ α)` does not depend on the smooth connections on `TM` and `V` defining `∇ᵏ`, nor on the
continuous connection on `Mult^k(TM, V)` defining the parallel transport. -/
theorem exists_hasParallelIncrementLE_iff_of_connections [CompactSpace M] [T2Space M] (hα : α ≤ 1)
    (covT₁ covT₂ : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov₁ cov₂ : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT₁ ∞] [ContMDiffCovariantDerivative covT₂ ∞]
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (cov₁' cov₂' : CovariantDerivative 𝓘(ℝ, E)
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    [ContMDiffCovariantDerivative cov₁' 0] [ContMDiffCovariantDerivative cov₂' 0]
    {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x (s x)) :
    (∃ κ, ∃ δ > (0 : ℝ),
        cov₁'.HasParallelIncrementLE α κ δ (iteratedCovariantDerivative covT₁ cov₁ k s)) ↔
      ∃ κ, ∃ δ > (0 : ℝ),
        cov₂'.HasParallelIncrementLE α κ δ (iteratedCovariantDerivative covT₂ cov₂ k s) := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  have h₁ := A.memHolderSection_iff_contMDiff_and_exists_hasParallelIncrementLE hα
    covT₁ cov₁ cov₁' (s := s)
  have h₂ := A.memHolderSection_iff_contMDiff_and_exists_hasParallelIncrementLE hα
    covT₂ cov₂ cov₂' (s := s)
  simpa only [hs, true_and] using h₁.symm.trans h₂

namespace HolderSection

/-- **The chart norm bounds the connection norm.** For smooth connections `covT` and `cov`, a
continuous connection `cov'` on `Mult^k(TM, V)` and `α ≤ 1`, there are `C` and `δ > 0` such that for
every `w ∈ C^{k,α}(V)` the fibre norms of the covariant derivatives `∇ʲw`, `j ≤ k`, are at most
`C ‖w‖`, and `∇ᵏw` differs from its parallel transport along any `C¹` curve of length `ℓ ≤ δ` by at
most `C ‖w‖ ℓ ^ α`. -/
theorem exists_forall_norm_iteratedCovariantDerivative_le_and_hasParallelIncrementLE (hα : α ≤ 1)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
    (cov' : CovariantDerivative 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    [ContMDiffCovariantDerivative cov' 0] :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ w : HolderSection A k α,
      (∀ j ≤ k, ∀ x, ‖iteratedCovariantDerivative covT cov j (toSection w) x‖ ≤ C * ‖w‖) ∧
        cov'.HasParallelIncrementLE α (C * ‖w‖) δ
          (iteratedCovariantDerivative covT cov k (toSection w)) := by
  have := A.t2Space
  -- The `j`-th covariant derivative, as an element of `C^{k-j,α}(Mult^j(TM, V))`.
  have hv (j : ℕ) (hj : j ≤ k) (w : HolderSection A k α) :
      ∃ v : HolderSection (A.tangentMultilinear j) (k - j) α,
        toSection v = iteratedCovariantDerivative covT cov j (toSection w) :=
    memHolderSection_iff_exists_toSection_eq.1 (memHolderSection_iteratedCovariantDerivative
      covT cov hα (by rw [Nat.sub_add_cancel hj]; exact memHolderSection_toSection w))
  have hb (j : Fin (k + 1)) : ∃ C : ℝ≥0, ∀ (w : HolderSection A k α) (x : M),
      ‖iteratedCovariantDerivative covT cov j (toSection w) x‖ ≤ C * ‖w‖ := by
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
    obtain ⟨C₁, h₁⟩ := exists_norm_le_mul_norm_of_toSection_eq_iteratedCovariantDerivative
      (A := A) (j := j) (k := k - j) covT cov hα (Nat.sub_add_cancel hj).symm
    obtain ⟨C₂, h₂⟩ := exists_forall_norm_toSection_le (k := k - j) (α := α)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A := A.tangentMultilinear j)
    refine ⟨C₂ * C₁, fun w x ↦ ?_⟩
    obtain ⟨v, hv⟩ := hv j hj w
    rw [← hv, NNReal.coe_mul, mul_assoc]
    exact (h₂ v x).trans (by gcongr; exact h₁ w v hv)
  choose C hC using hb
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  obtain ⟨C₁, h₁⟩ := exists_norm_le_mul_norm_of_toSection_eq_iteratedCovariantDerivative
    (A := A) (j := k) (k := 0) covT cov hα (zero_add k).symm
  obtain ⟨C₂, δ, hδ, h₂⟩ := exists_forall_hasParallelIncrementLE
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A.tangentMultilinear k) cov' hα
  refine ⟨C' + C₂ * C₁, δ, hδ, fun w ↦ ⟨fun j hj x ↦ ?_, ?_⟩⟩
  · refine (hC ⟨j, Nat.lt_succ_iff.2 hj⟩ w x).trans ?_
    gcongr
    exact (hC' _).trans le_self_add
  · obtain ⟨v, hv⟩ := memHolderSection_iff_exists_toSection_eq.1
      (memHolderSection_iteratedCovariantDerivative (A := A) (k := 0) (j := k)
        (s := toSection w) covT cov hα ((zero_add k).symm ▸ memHolderSection_toSection w))
    rw [← hv]
    refine (h₂ v).mono ?_ le_rfl
    push_cast
    have := mul_le_mul_of_nonneg_left (h₁ w v hv) C₂.coe_nonneg
    have h0 : 0 ≤ C' * ‖w‖ := by positivity
    linarith

/-- **One descending step.** For smooth connections and `α ≤ 1` there is `C` with
`‖w‖_{C^{k+1,α}} ≤ C (S + ‖∇w‖_{C^{k,α}})` for every `C^{k+1,α}` section `w` of `Mult^j(TM, V)` with
`‖w x‖ ≤ S` for all `x`, where `∇w` is the total covariant derivative. -/
theorem _root_.CovariantDerivative.exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] {j : ℕ}
    (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection (A.tangentMultilinear j) (k + 1) α) (S : ℝ≥0),
      (∀ x, ‖toSection w x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖totalCovariantDerivativeHolderL covT cov hα w‖) := by
  -- Pass to an atlas with convex chart images, which leaves the underlying sections unchanged.
  have := A.t2Space
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨A', hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨C₀, h₀⟩ := exists_norm_atlasEquiv_le (A := A.tangentMultilinear j)
    (B := A'.tangentMultilinear j) (k := k + 1) (n := ∞) hα (hn (k + 1))
  obtain ⟨C₁, h₁⟩ := exists_norm_le_mul_add_of_totalCovariantDerivative_of_convex
    (A := A') (j := j) (k := k) covT cov hconv hα
  obtain ⟨c, hc, -⟩ := FiniteBundleAtlas.exists_forall_norm_coord_le_and_norm_le
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A'.tangentMultilinear j)
  let e := atlasEquiv (A.tangentMultilinear (j + 1)) (A'.tangentMultilinear (j + 1)) k α hα (hn k)
  refine ⟨C₀.toNNReal * (C₁ * (c + ‖e.toContinuousLinearMap‖₊)), fun w S hS ↦ ?_⟩
  set v := totalCovariantDerivativeHolderL covT cov hα w
  set w' := atlasEquiv (A.tangentMultilinear j) (A'.tangentMultilinear j) (k + 1) α hα
    (n := ∞) (hn (k + 1)) w
  have hw' : toSection w' = toSection w := toSection_atlasEquiv _ _ w
  have hwn : ‖w'‖ ≤ C₁ * (c * S + ‖e v‖) :=
    (h₁ w' (e v) (by
      rw [toSection_atlasEquiv, hw', toSection_totalCovariantDerivativeHolderL])).2
      (c * S) (by positivity) (hw' ▸ hc _ S hS)
  have hev : ‖e v‖ ≤ ‖e.toContinuousLinearMap‖ * ‖v‖ := e.toContinuousLinearMap.le_opNorm v
  push_cast
  rw [mul_assoc]
  refine (h₀ w).2.trans (mul_le_mul (Real.le_coe_toNNReal C₀) (hwn.trans ?_) (norm_nonneg _)
    NNReal.zero_le_coe)
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg c.coe_nonneg (norm_nonneg v), mul_nonneg (norm_nonneg
    e.toContinuousLinearMap) S.coe_nonneg]

/-- **The chart norm through the top covariant derivative.** For smooth connections `covT` and `cov`
and `α ≤ 1`, there is `C` with `‖w‖_{C^{m,α}} ≤ C (B + ‖∇ʲw‖_{C^{k,α}})` for every `w ∈ C^{m,α}(V)`
with `m = k + j` such that the fibre norms of the covariant derivatives `∇ˡw`, `l < j`, are at most
`B`, where `∇ʲw` is an element `v` of `C^{k,α}(Mult^j(TM, V))`. Conversely,
`CovariantDerivative.exists_norm_le_mul_norm_of_toSection_eq_iteratedCovariantDerivative` bounds
`‖∇ʲw‖_{C^{k,α}}` by a multiple of `‖w‖`; applied to each `∇ˡw`, `l < j`, and followed by
`TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_le_and_norm_le`, it also bounds the fibre norms
of the lower order derivatives by a multiple of `‖w‖`. Hence the norm of `C^{m,α}(V)` is equivalent
to the supremum of the fibre norms of the `∇ˡw`, `l < j`, plus the norm of `∇ʲw` in `C^{k,α}`. -/
theorem exists_norm_le_mul_add_of_toSection_eq_iteratedCovariantDerivative (hα : α ≤ 1)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] {j m : ℕ}
    (hm : m = k + j) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A m α) (v : HolderSection (A.tangentMultilinear j) k α)
      (B : ℝ), toSection v = iteratedCovariantDerivative covT cov j (toSection w) → 0 ≤ B →
      (∀ l < j, ∀ x, ‖iteratedCovariantDerivative covT cov l (toSection w) x‖ ≤ B) →
      ‖w‖ ≤ C * (B + ‖v‖) := by
  -- Pass to an atlas with convex chart images.
  have := A.t2Space
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨A', hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨C₀, h₀⟩ := exists_norm_atlasEquiv_le (A := A) (B := A') (k := m) (n := ∞) hα (hn m)
  obtain ⟨C₁, h₁⟩ := exists_norm_le_mul_add_of_iteratedCovariantDerivative_of_convex
    (A := A') covT cov hconv hα hm
  -- The fibre norms of the lower order derivatives bound their readings in the new atlas.
  choose C₃ h₃ _ using fun l : Fin j ↦
    FiniteBundleAtlas.exists_forall_norm_coord_le_and_norm_le
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A'.tangentMultilinear l)
  obtain ⟨C₄, h₄⟩ := Finite.exists_le C₃
  let e := atlasEquiv (A'.tangentMultilinear j) (A.tangentMultilinear j) k α hα (hn k)
  refine ⟨C₀.toNNReal * (C₁ * (C₄ + ‖e.symm.toContinuousLinearMap‖₊)), fun w v B hv hB hw ↦ ?_⟩
  set w' := atlasEquiv A A' m α hα (n := ∞) (hn m) w
  have hw' : toSection w' = toSection w := toSection_atlasEquiv _ _ w
  have hwn : ‖w'‖ ≤ C₁ * (C₄ * B + ‖e.symm v‖) :=
    (h₁ w' (e.symm v) (by rw [toSection_atlasEquiv_symm, hv, hw'])).2 (C₄ * B) (by positivity)
      fun l hl i y hy ↦ by
        rw [hw']
        refine (h₃ ⟨l, hl⟩ _ B (hw l hl) i y hy).trans ?_
        gcongr
        exact h₄ _
  have hev : ‖e.symm v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖v‖ :=
    e.symm.toContinuousLinearMap.le_opNorm v
  push_cast
  rw [mul_assoc]
  refine (h₀ w).2.trans (mul_le_mul (Real.le_coe_toNNReal C₀) (hwn.trans ?_) (norm_nonneg _)
    NNReal.zero_le_coe)
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg C₄.coe_nonneg (norm_nonneg v), mul_nonneg (norm_nonneg
    e.symm.toContinuousLinearMap) hB]

/-- **The connection norm bounds the chart norm.** For smooth connections `covT` and `cov`, a
continuous connection `cov'` on `Mult^k(TM, V)`, `α ≤ 1` and any scale `δ > 0`, there is `C` with
`‖w‖ ≤ C (B + κ)` for every `w ∈ C^{k,α}(V)` such that the fibre norms of the covariant derivatives
`∇ʲw`, `j ≤ k`, are at most `B`, and `∇ᵏw` differs from its parallel transport along any `C¹` curve
of length `ℓ ≤ δ` by at most `κ ℓ ^ α`. Together with
`HolderSection.exists_forall_norm_iteratedCovariantDerivative_le_and_hasParallelIncrementLE`, the
norm of `C^{k,α}(V)` given by finitely many charts is equivalent to the one given by a Riemannian
metric, a fibre norm and connections. -/
theorem exists_norm_le_mul_add_of_hasParallelIncrementLE_iteratedCovariantDerivative (hα : α ≤ 1)
    (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
    (cov' : CovariantDerivative 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    [ContMDiffCovariantDerivative cov' 0] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A k α) (B κ : ℝ), 0 ≤ B → 0 ≤ κ →
      (∀ j ≤ k, ∀ x, ‖iteratedCovariantDerivative covT cov j (toSection w) x‖ ≤ B) →
      cov'.HasParallelIncrementLE α κ δ (iteratedCovariantDerivative covT cov k (toSection w)) →
      ‖w‖ ≤ C * (B + κ) := by
  have := A.t2Space
  obtain ⟨C₁, h₁⟩ := exists_norm_le_mul_add_of_toSection_eq_iteratedCovariantDerivative
    (A := A) (k := 0) hα covT cov (zero_add k).symm
  obtain ⟨C₂, h₂⟩ :=
    exists_norm_le_mul_add_of_hasParallelIncrementLE
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A.tangentMultilinear k) cov' hα hδ
  refine ⟨C₁ * (1 + C₂), fun w B κ hB hκ hw hwκ ↦ ?_⟩
  -- The `k`-th covariant derivative, as an element of `C^{0,α}(Mult^k(TM, V))`.
  obtain ⟨v, hv⟩ := memHolderSection_iff_exists_toSection_eq.1
    (memHolderSection_iteratedCovariantDerivative (A := A) (k := 0) (j := k)
      (s := toSection w) covT cov hα ((zero_add k).symm ▸ memHolderSection_toSection w))
  have hvn : ‖v‖ ≤ C₂ * (B + κ) :=
    h₂ v B κ hB hκ (by rw [hv]; exact hw k le_rfl) (by rwa [hv])
  refine (h₁ w v B hv hB fun j hj ↦ hw j hj.le).trans ?_
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg C₂.coe_nonneg hκ]

end HolderSection
end TauCeti
