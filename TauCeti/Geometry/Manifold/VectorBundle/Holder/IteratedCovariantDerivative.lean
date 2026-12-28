/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative

/-!
# Iterated covariant derivatives of Hölder sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary modelled on `E`, and let `∇ᵀ` and `∇` be smooth connections on `TM` and
`V`. The `j`-th covariant derivative `∇ʲs` of a section `s` of `V`
(`CovariantDerivative.iteratedCovariantDerivative`) is a section of the bundle `Mult^j(TM, V)` of
`V`-valued covariant tensors of rank `j`, which is read in the charts of the atlas
`TauCeti.FiniteBundleAtlas.tangentMultilinear` on the charts of an atlas of `V`. This file shows
that for `α ≤ 1` it maps sections of class `C^{k+j,α}` to sections of class `C^{k,α}`
(`CovariantDerivative.memHolderSection_iteratedCovariantDerivative`).

The step from `∇ʲs` to `∇ʲ⁺¹s` is the total covariant derivative
`(∇B)(u₀, u₁, …, u_j) = (∇_{u₀} B)(u₁, …, u_j)`. In each chart it is read as the covariant
derivative of `B` for the connection induced on `Mult^j(TM, V)`, followed by the constant isometry
`(E →L[ℝ] Mult^j(E, F)) ≃ Mult^(j+1)(E, F)` which uncurries the first variable
(`CovariantDerivative.coord_totalCovariantDerivative`). A constant linear map of the values
preserves `C^{k,α}` readings, so the statement follows from the one for a single connection
(`IsCovariantDerivativeOn.memHolderSection_succ_iff`).

The same comparison shows the converse: a `Cʲ` section whose `j`-th covariant derivative is of class
`C^{k,α}` is itself of class `C^{k+j,α}`
(`CovariantDerivative.memHolderSection_add_iff_iteratedCovariantDerivative`). The `j`-th covariant
derivative is moreover a bounded operator from `C^{k+j,α}(V)` to `C^{k,α}(Mult^j(TM, V))`
(`CovariantDerivative.iteratedCovariantDerivativeHolderL`).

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
* `CovariantDerivative.memHolderSection_succ_iff_totalCovariantDerivative` and
  `CovariantDerivative.memHolderSection_add_iff_iteratedCovariantDerivative`: conversely, these
  derivatives detect Hölder regularity.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4 (total covariant derivatives).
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
  -- The charts of both tensor atlases are those of `A`, so their index types are `Fin A.n`.
  have himage (i : Fin A.n) : (A.tangentMultilinear (j + 1)).image i =
      (A.tangentMultilinear j).tangentHom.image i := by
    simp [(A.tangentMultilinear j).image_tangentHom i]
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
  have hcoord (i : Fin A.n) (y : E) (hy : y ∈ (A.tangentMultilinear (j + 1)).image i) :=
    coord_totalCovariantDerivative covT cov A B i ((A.image_tangentMultilinear (j + 1) i).le hy)
  refine ⟨fun h ↦ h.of_coord_eq_clm_apply (A := (A.tangentMultilinear j).tangentHom)
    (B := A.tangentMultilinear (j + 1)) (fun i : Fin A.n ↦ i) (fun i ↦ (himage i).le)
    (fun _ ↦ (e.symm : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F)) hcoord,
    fun h ↦ h.of_coord_eq_clm_apply (A := A.tangentMultilinear (j + 1))
    (B := (A.tangentMultilinear j).tangentHom) (fun i : Fin A.n ↦ i) (fun i ↦ (himage i).ge)
    (fun _ ↦ (e : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F →L[ℝ]
      E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) fun i y hy ↦ ?_⟩
  rw [hcoord i y ((himage i).ge hy)]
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
  | zero =>
    exact hs.of_coord_eq_clm_apply (A := A) (B := A.tangentMultilinear 0) (fun i : Fin A.n ↦ i)
      (fun i ↦ (A.image_tangentMultilinear 0 i).le)
      (fun _ ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm :
        F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F))
      fun i y hy ↦ coord_iteratedCovariantDerivative_zero covT cov A s i
        ((A.image_tangentMultilinear 0 i).le hy)
  | succ j ih =>
    rw [iteratedCovariantDerivative_succ]
    exact memHolderSection_totalCovariantDerivative covT cov hα
      (ih (by rwa [add_right_comm, add_assoc]))

/-- **Hölder regularity is detected by the iterated covariant derivatives.** For smooth connections
and `α ≤ 1`, a section `s` of `V` has `C^{k+j,α}` readings if and only if it is `Cʲ` and its `j`-th
covariant derivative has `C^{k,α}` readings. -/
theorem memHolderSection_add_iff_iteratedCovariantDerivative (hα : α ≤ 1) {s : ∀ x, V x} :
    A.MemHolderSection (k + j) α s ↔
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) j (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        (A.tangentMultilinear j).MemHolderSection k α
          (iteratedCovariantDerivative covT cov j s) := by
  have := A.t2Space
  have := FiniteDimensional.proper_real E
  refine ⟨fun hs ↦ ⟨((memHolderSection_exponent_zero_iff_contMDiff (n := ∞) (mod_cast le_top)).1
      (hs.mono_exponent zero_le)).of_le (mod_cast j.le_add_left k),
    memHolderSection_iteratedCovariantDerivative covT cov hα hs⟩, fun h ↦ ?_⟩
  obtain ⟨hj, hs⟩ := h
  induction j generalizing k with
  | zero =>
    exact hs.of_coord_eq_clm_apply (A := A.tangentMultilinear 0) (B := A) (fun i : Fin A.n ↦ i)
      (fun i ↦ (A.image_tangentMultilinear 0 i).ge)
      (fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F :
        ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F →L[ℝ] F))
      fun i y hy ↦ by
        rw [coord_iteratedCovariantDerivative_zero covT cov A s i hy]
        exact ((continuousMultilinearCurryFin0 ℝ E F).apply_symm_apply _).symm
  | succ j ih =>
    rw [← add_assoc, add_right_comm]
    refine ih (hj.of_le (Nat.cast_le.2 j.le_succ))
      ((memHolderSection_succ_iff_totalCovariantDerivative covT cov hα).2
        ⟨?_, iteratedCovariantDerivative_succ covT cov j s ▸ hs⟩)
    -- A `Cʲ⁺¹` section is of class `C^{1+j,0}`, so its `j`-th covariant derivative is of class
    -- `C^{1,0}`.
    have h₀ : A.MemHolderSection (0 + 1 + j) 0 s :=
      (memHolderSection_exponent_zero_iff_contMDiff (n := ∞) (mod_cast le_top)).2
        (by rwa [zero_add, add_comm])
    exact ((memHolderSection_succ_iff_totalCovariantDerivative covT cov zero_le_one).1
      (memHolderSection_iteratedCovariantDerivative covT cov zero_le_one h₀)).1

/-! ### The iterated covariant derivatives as bounded operators -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The derivative at a point of the reading of an element of `C^{k+1,α}(V)` depends continuously on
the element. -/
private theorem continuous_fderiv_coord_toSection {i : Fin A.n} {y : E} (hy : y ∈ A.image i) :
    Continuous fun w : HolderSection A (k + 1) α ↦
      fderiv ℝ (A.coord i (HolderSection.toSection w)) y := by
  refine ((CkHolderSpaceOn.continuous_extend_apply y).comp
    ((CkHolderSpaceOn.fderivL k α (A.image i) F).continuous.comp
      ((continuous_apply i).comp continuous_subtypeVal))).congr fun w ↦ ?_
  rw [Function.comp_apply, CkHolderSpaceOn.extend_apply_of_mem _ hy]
  exact CkHolderSpaceOn.fderivL_apply_eq_fderiv _ (HolderSection.coord_toSection w i) ⟨y, hy⟩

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
    exact (LinearIsometryEquiv.continuous _).comp ((continuous_fderiv_coord_toSection hy').add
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
    exact HolderSection.norm_le_of_coord_eq_clm_apply (A := A) (B := A.tangentMultilinear 0)
      (fun i : Fin A.n ↦ i) (fun i ↦ (A.image_tangentMultilinear 0 i).le)
      (fun _ ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm :
        F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F)) zero_le_one
      (fun _ x ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm.norm_map x).le.trans_eq
        (one_mul _).symm) fun i y hy ↦
      (congrArg (fun s ↦ (A.tangentMultilinear 0).coord i s y)
        (HolderSection.toSection_ofSection _ _)).trans
        (coord_iteratedCovariantDerivative_zero covT cov A _ i
          ((A.image_tangentMultilinear 0 i).le hy))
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

end CovariantDerivative
