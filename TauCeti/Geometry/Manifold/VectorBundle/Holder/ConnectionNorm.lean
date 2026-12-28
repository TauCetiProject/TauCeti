/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.ParallelTransport
public import TauCeti.Topology.VectorBundle.Riemannian.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.FiberNorm
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative

/-!
# The spaces `C^{k,α}(V)` through a connection

Let `V → M` be a smooth real vector bundle with a continuous fibre norm over a compact manifold
without boundary with a continuous Riemannian metric, let `∇ᵀ` and `∇` be smooth connections on `TM`
and `V`, and let `∇'` be any continuous connection on the bundle `Mult^k(TM, V)` of `V`-valued
covariant tensors of rank `k`, for instance the one induced by `∇ᵀ` and `∇`. For `α ≤ 1` this file
describes the space `C^{k,α}(V)` and its norm, which are defined through finitely many charts and
frames (`TauCeti.HolderSection`), by the metrics and the connections alone.

* A section `u` is of class `C^{k,α}` exactly when it is `Cᵏ` and `∇ᵏu` has `α`-Hölder parallel
  increments: the parallel transport of `∇ᵏu (γ 0)` along a `C¹` curve `γ` of small length `ℓ`
  differs from `∇ᵏu (γ 1)` by at most `κ ℓ ^ α`
  (`TauCeti.FiniteBundleAtlas.memHolderSection_iff_exists_hasParallelIncrementLE`).
* The finite-chart norm of `C^{k,α}(V)` is equivalent to the connection norm
  `sup_{j ≤ k} sup_x ‖∇ʲu x‖ + κ(u)`, where `κ(u)` is the best constant `κ` in the bound on the
  parallel increments of `∇ᵏu` along curves of length at most a fixed small `δ`. The two
  inequalities are
  `TauCeti.HolderSection.exists_forall_norm_le_and_hasParallelIncrementLE_mul_norm` and
  `TauCeti.HolderSection.exists_forall_norm_le_of_iteratedCovariantDerivative`.

In particular neither the space nor the equivalence class of its norm depends on the metrics or the
connections.

The proof descends from `∇ᵏu` to `u`. The bound on the parallel increments controls `∇ᵏu` in
`C^{0,α}`. One covariant derivative `∇ʲ⁺¹u` in `C^{l,α}` and a bound on the values of `∇ʲu` control
`∇ʲu` in `C^{l+1,α}`
(`CovariantDerivative.exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL`), and `k` such
steps lead to `u` in `C^{k,α}`
(`CovariantDerivative.exists_norm_le_mul_add_norm_iteratedCovariantDerivativeHolderL`).

## Main results

* `CovariantDerivative.exists_norm_le_mul_add_norm_iteratedCovariantDerivativeHolderL`: the norm
  of `C^{k+j,α}(V)` is bounded by the supremum norms of `u, ∇u, …, ∇ʲ⁻¹u` plus the norm of `∇ʲu` in
  `C^{k,α}`.
* `TauCeti.FiniteBundleAtlas.memHolderSection_iff_exists_hasParallelIncrementLE`: the
  characterization of `C^{k,α}` sections.
* `TauCeti.HolderSection.exists_forall_norm_le_and_hasParallelIncrementLE_mul_norm` and
  `TauCeti.HolderSection.exists_forall_norm_le_of_iteratedCovariantDerivative`: the equivalence of
  the finite-chart norm and the connection norm.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Chapter 2, for
  function spaces on Riemannian manifolds defined through covariant derivatives.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4, for total covariant derivatives and parallel transport.
-/

public section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas CovariantDerivative
open scoped Manifold ContDiff NNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
  {A : FiniteBundleAtlas E M F V} {j k m : ℕ} {α : ℝ≥0}

namespace CovariantDerivative

/-! ### Descending through covariant derivatives -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [ContinuousFiberNorm F V] in
/-- The covariant derivative of a tensor field has at most the norm of its total covariant
derivative: in every chart they differ by a constant isometry. -/
private theorem norm_le_norm_totalCovariantDerivativeHolderL (hα : α ≤ 1)
    (w : HolderSection (A.tangentMultilinear j) (k + 1) α)
    (v : HolderSection (A.tangentMultilinear j).tangentHom k α)
    (hv : HolderSection.toSection v =
      covT.continuousMultilinearMap (Fin j) cov (HolderSection.toSection w)) :
    ‖v‖ ≤ ‖totalCovariantDerivativeHolderL covT cov hα w‖ := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
  -- The charts of both tensor atlases are those of `A`, so their index types are `Fin A.n`.
  have himage (i : Fin A.n) : (A.tangentMultilinear j).tangentHom.image i = A.image i :=
    ((A.tangentMultilinear j).image_tangentHom i).trans (A.image_tangentMultilinear j i)
  have h := HolderSection.norm_le_of_coord_eq_clm_apply (v := v)
    (w := totalCovariantDerivativeHolderL covT cov hα w) (fun i : Fin A.n ↦ i)
    (fun i ↦ ((himage i).trans (A.image_tangentMultilinear (j + 1) i).symm).le)
    (fun _ ↦ (e : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F →L[ℝ]
      E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) zero_le_one
    (fun _ B ↦ (e.norm_map B).le.trans_eq (one_mul _).symm) fun i y hy ↦ by
      rw [hv, toSection_totalCovariantDerivativeHolderL,
        coord_totalCovariantDerivative covT cov A _ i ((himage i).le hy)]
      exact (e.apply_symm_apply _).symm
  rwa [one_mul] at h

/-- The case of an atlas with convex chart images of
`CovariantDerivative.exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL`. -/
private theorem exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL_of_convex
    (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection (A.tangentMultilinear j) (k + 1) α) (S : ℝ≥0),
      (∀ x, ‖HolderSection.toSection w x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖totalCovariantDerivativeHolderL covT cov hα w‖) := by
  have := A.t2Space
  have hcov := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
  have hs : ContMDiffCovariantDerivative (covT.continuousMultilinearMap (Fin j) cov) (k + 1) :=
    mod_cast contMDiffCovariantDerivative_continuousMultilinearMap covT cov (k + 1)
  have hconv' : ∀ i, Convex ℝ ((A.tangentMultilinear j).image i : Set E) :=
    fun i : Fin A.n ↦ by simpa only [image_tangentMultilinear] using hconv i
  obtain ⟨C, hC⟩ := hcov.exists_norm_le_mul_add_norm_holderL hs.contMDiff
    (A.tangentMultilinear j) hconv' hα
  obtain ⟨c, hc⟩ := exists_norm_coord_chart_le_and_norm_le
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A.tangentMultilinear j)
  refine ⟨C * (c + 1), fun w S hS ↦ ?_⟩
  have h := norm_le_norm_totalCovariantDerivativeHolderL covT cov hα w _
    (hcov.toSection_holderL hs.contMDiff (A.tangentMultilinear j) hconv' hα w)
  refine (hC w (c * S) fun i y hy ↦ ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := (A.tangentMultilinear j).mem_image.1 hy
    exact ((hc _ i x hx).1).trans (by push_cast; gcongr; exact hS x)
  · push_cast
    rw [mul_assoc]
    gcongr
    refine (add_le_add_right h _).trans ?_
    have h₁ : 0 ≤ (c : ℝ) * ‖totalCovariantDerivativeHolderL covT cov hα w‖ := by positivity
    linarith [S.coe_nonneg]

/-- **One descending step.** For smooth connections and `α ≤ 1` there is `C` with
`‖w‖_{C^{k+1,α}} ≤ C (S + ‖∇w‖_{C^{k,α}})` for every `C^{k+1,α}` section `w` of `Mult^j(TM, V)` with
`‖w x‖ ≤ S` for all `x`, where `∇w` is the total covariant derivative. -/
theorem exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection (A.tangentMultilinear j) (k + 1) α) (S : ℝ≥0),
      (∀ x, ‖HolderSection.toSection w x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖totalCovariantDerivativeHolderL covT cov hα w‖) := by
  -- Pass to an atlas with convex chart images, which leaves the underlying sections unchanged.
  have := A.t2Space
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨B, hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : ℕ∞ω) + 1 ≤ ∞ := mod_cast le_top
  obtain ⟨C, hC⟩ := exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL_of_convex
    (j := j) (k := k) covT cov hconv hα
  obtain ⟨D, hD⟩ := HolderSection.exists_norm_atlasEquiv_le (A := A.tangentMultilinear j)
    (B := B.tangentMultilinear j) (k := k + 1) hα (hn (k + 1))
  obtain ⟨D', hD'⟩ := HolderSection.exists_norm_atlasEquiv_le (A := A.tangentMultilinear (j + 1))
    (B := B.tangentMultilinear (j + 1)) (k := k) hα (hn k)
  refine ⟨D.toNNReal * C * (1 + D'.toNNReal), fun w S hS ↦ ?_⟩
  set w' := HolderSection.atlasEquiv (A.tangentMultilinear j) (B.tangentMultilinear j) (k + 1) α hα
    (hn (k + 1)) w
  have hw' : totalCovariantDerivativeHolderL covT cov hα w' =
      HolderSection.atlasEquiv (A.tangentMultilinear (j + 1)) (B.tangentMultilinear (j + 1)) k α hα
        (hn k) (totalCovariantDerivativeHolderL covT cov hα w) :=
    HolderSection.ext (by simp [w'])
  have h₁ := hC w' S (by simpa [w'] using hS)
  have h₂ := (hD' (totalCovariantDerivativeHolderL covT cov hα w)).1
  rw [← hw'] at h₂
  set N := ‖totalCovariantDerivativeHolderL covT cov hα w‖
  calc ‖w‖ ≤ D.toNNReal * ‖w'‖ := (hD w).2.trans (by gcongr; exact D.le_coe_toNNReal)
    _ ≤ D.toNNReal * (C * (S + D'.toNNReal * N)) := by
      gcongr
      refine h₁.trans ?_
      gcongr
      exact h₂.trans (by gcongr; exact D'.le_coe_toNNReal)
    _ ≤ D.toNNReal * (C * ((1 + D'.toNNReal) * (S + N))) := by
      gcongr
      have h₃ : 0 ≤ (D'.toNNReal : ℝ) * S := by positivity
      linarith [norm_nonneg (totalCovariantDerivativeHolderL covT cov hα w)]
    _ = _ := by push_cast; ring

/-- **The norm of `C^{k+j,α}(V)` through the `j`-th covariant derivative.** For smooth connections,
`α ≤ 1` and `m = k + j` there is `C` with `‖w‖_{C^{m,α}} ≤ C (S + ‖∇ʲw‖_{C^{k,α}})` for every
`w ∈ C^{m,α}(V)` whose covariant derivatives `∇ⁱw` of orders `i < j` are bounded by `S`. -/
theorem exists_norm_le_mul_add_norm_iteratedCovariantDerivativeHolderL (hα : α ≤ 1)
    (hm : m = k + j) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A m α) (S : ℝ≥0),
      (∀ i < j, ∀ x, ‖iteratedCovariantDerivative covT cov i (HolderSection.toSection w) x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖iteratedCovariantDerivativeHolderL covT cov hα hm w‖) := by
  induction j generalizing k with
  | zero =>
    obtain rfl : m = k := hm
    refine ⟨1, fun w S _ ↦ ?_⟩
    set e := continuousMultilinearCurryFin0 ℝ E F
    have h := HolderSection.norm_le_of_coord_eq_clm_apply (A := A.tangentMultilinear 0) (B := A)
      (w := iteratedCovariantDerivativeHolderL (j := 0) covT cov hα rfl w) (v := w)
      (fun i : Fin A.n ↦ i) (fun i ↦ (A.image_tangentMultilinear 0 i).ge)
      (fun _ ↦ (e : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F →L[ℝ] F)) zero_le_one
      (fun _ B ↦ (e.norm_map B).le.trans_eq (one_mul _).symm) fun i y hy ↦ by
        rw [toSection_iteratedCovariantDerivativeHolderL,
          coord_iteratedCovariantDerivative_zero covT cov A _ i hy]
        exact (e.apply_symm_apply _).symm
    refine h.trans ?_
    push_cast
    gcongr
    exact le_add_of_nonneg_left S.coe_nonneg
  | succ j ih =>
    have hm' : m = k + 1 + j := by omega
    obtain ⟨C, hC⟩ := ih hm'
    obtain ⟨D, hD⟩ := exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL (A := A)
      (j := j) (k := k) covT cov hα
    refine ⟨C * (1 + D), fun w S hS ↦ ?_⟩
    have hw : totalCovariantDerivativeHolderL covT cov hα
        (iteratedCovariantDerivativeHolderL covT cov hα hm' w) =
          iteratedCovariantDerivativeHolderL covT cov hα hm w :=
      HolderSection.ext (by simp [iteratedCovariantDerivative_succ])
    have h₁ := hD (iteratedCovariantDerivativeHolderL covT cov hα hm' w) S
      (by simpa using hS j j.lt_succ_self)
    rw [hw] at h₁
    refine (hC w S fun i hi ↦ hS i (hi.trans j.lt_succ_self)).trans ?_
    push_cast
    rw [mul_assoc]
    gcongr
    linarith [norm_nonneg (iteratedCovariantDerivativeHolderL covT cov hα hm w)]

end CovariantDerivative

namespace TauCeti

/-! ### The characterization and the connection norm -/

variable (cov' : CovariantDerivative 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
    fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
  [ContMDiffCovariantDerivative cov' 0]

/-- **`C^{k,α}` sections through parallel transport of the `k`-th covariant derivative.** Let `covT`
and `cov` be smooth connections on `TM` and on a bundle `V` with a continuous fibre norm, let `cov'`
be any continuous connection on the bundle `Mult^k(TM, V)` with its operator norms, for instance the
one induced by `covT` and `cov`, and let `α ≤ 1`. A section `u` has `C^{k,α}` readings in the charts
of a finite bundle atlas if and only if it is `Cᵏ` and there are `κ` and `δ > 0` such that the
parallel transport of `∇ᵏu (γ 0)` along any `C¹` curve `γ` of length `ℓ ≤ δ` differs from
`∇ᵏu (γ 1)` by at most `κ ℓ ^ α`.

The second condition does not mention the atlas, and the first mentions neither the connections nor
the metrics, so the class of sections is independent of all these choices. -/
theorem FiniteBundleAtlas.memHolderSection_iff_exists_hasParallelIncrementLE (hα : α ≤ 1)
    {u : ∀ x, V x} :
    A.MemHolderSection k α u ↔
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k (fun x ↦ TotalSpace.mk' F x (u x)) ∧
        ∃ κ, ∃ δ > (0 : ℝ),
          cov'.HasParallelIncrementLE α κ δ (iteratedCovariantDerivative covT cov k u) := by
  have := A.t2Space
  have := FiniteDimensional.proper_real E
  have h := memHolderSection_add_iff_iteratedCovariantDerivative (A := A) (k := 0) (j := k)
    (s := u) covT cov hα
  rw [zero_add] at h
  refine h.trans (and_congr_right fun hu ↦ ?_)
  rcases eq_zero_or_pos α with rfl | hα₀
  · -- For `α = 0` both sides hold for every `Cᵏ` section.
    have hu₀ : (A.tangentMultilinear k).MemHolderSection 0 0
        (iteratedCovariantDerivative covT cov k u) :=
      memHolderSection_iteratedCovariantDerivative covT cov zero_le_one
        ((memHolderSection_exponent_zero_iff_contMDiff (n := ∞) (mod_cast le_top)).2
          (by rwa [zero_add]))
    refine iff_of_true hu₀ ?_
    obtain ⟨w, hw⟩ := memHolderSection_iff_exists_toSection_eq.1 hu₀
    obtain ⟨C, δ, hδ, hC⟩ := exists_forall_hasParallelIncrementLE_mul_norm
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A.tangentMultilinear k) cov' zero_le_one
    exact ⟨_, δ, hδ, hw ▸ hC w⟩
  · exact memHolderSection_zero_iff_exists_hasParallelIncrementLE
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A := A.tangentMultilinear k) (cov := cov') hα₀ hα

namespace HolderSection

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The fibre norms of the values of an element of `C^{k,α}(V)` are bounded by a multiple of its
norm. -/
theorem exists_forall_norm_toSection_le :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A k α) (x : M), ‖toSection w x‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC⟩ := A.exists_norm_coord_chart_le_and_norm_le
  refine ⟨C, fun w x ↦ ?_⟩
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  exact ((hC _ i x hi).2).trans (by
    gcongr
    exact norm_coord_toSection_le w i ⟨_, A.mem_image.2 ⟨x, hi, rfl⟩⟩)

/-- **The connection norm is bounded by the finite-chart norm.** For smooth connections `covT` and
`cov` on `TM` and `V`, a continuous connection `cov'` on `Mult^k(TM, V)` and `α ≤ 1`, there are `C`
and a scale `δ > 0` such that for every `w ∈ C^{k,α}(V)` the covariant derivatives `∇ʲw` of orders
`j ≤ k` are bounded by `C ‖w‖`, and `∇ᵏw` has `α`-Hölder parallel increments with constant `C ‖w‖`
at scale `δ`. -/
theorem exists_forall_norm_le_and_hasParallelIncrementLE_mul_norm (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ w : HolderSection A k α,
      (∀ j ≤ k, ∀ x, ‖iteratedCovariantDerivative covT cov j (toSection w) x‖ ≤ C * ‖w‖) ∧
        cov'.HasParallelIncrementLE α (C * ‖w‖) δ
          (iteratedCovariantDerivative covT cov k (toSection w)) := by
  have := A.t2Space
  -- Each `∇ʲ` is a bounded operator with values in `C^{k-j,α}`, whose elements are bounded.
  have hsup (j : Fin (k + 1)) : ∃ C : ℝ≥0, ∀ (w : HolderSection A k α) (x : M),
      ‖iteratedCovariantDerivative covT cov j (toSection w) x‖ ≤ C * ‖w‖ := by
    set T := iteratedCovariantDerivativeHolderL (A := A) (k := k - j) (j := j) covT cov hα
      (by omega : k = k - j + j)
    obtain ⟨C, hC⟩ := exists_forall_norm_toSection_le (k := k - j) (α := α)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
      (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
      (A := A.tangentMultilinear j)
    refine ⟨C * ‖T‖₊, fun w x ↦ ?_⟩
    rw [← toSection_iteratedCovariantDerivativeHolderL covT cov hα (by omega : k = k - j + j)]
    refine (hC (T w) x).trans ?_
    push_cast
    rw [mul_assoc]
    gcongr
    exact T.le_opNorm w
  choose C hC using hsup
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  set T := iteratedCovariantDerivativeHolderL (A := A) (k := 0) (j := k) covT cov hα
    (zero_add k).symm
  obtain ⟨D, δ, hδ, hD⟩ := exists_forall_hasParallelIncrementLE_mul_norm
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A.tangentMultilinear k) cov' hα
  refine ⟨max C' (D * ‖T‖₊), δ, hδ, fun w ↦ ⟨fun j hj x ↦ ?_, ?_⟩⟩
  · refine (hC ⟨j, Nat.lt_succ_of_le hj⟩ w x).trans ?_
    gcongr
    exact (hC' _).trans (le_max_left _ _)
  · have h := hD (T w)
    rw [toSection_iteratedCovariantDerivativeHolderL] at h
    refine h.mono ?_ le_rfl
    calc (D : ℝ) * ‖T w‖ ≤ D * (‖T‖ * ‖w‖) := by gcongr; exact T.le_opNorm w
      _ = (D * ‖T‖₊ : ℝ≥0) * ‖w‖ := by push_cast; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **The finite-chart norm is bounded by the connection norm.** For smooth connections `covT` and
`cov` on `TM` and `V`, a continuous connection `cov'` on `Mult^k(TM, V)`, `α ≤ 1` and any scale
`δ > 0`, there is `C` with `‖w‖ ≤ C (S + κ)` for every `w ∈ C^{k,α}(V)` such that the covariant
derivatives `∇ʲw` of orders `j ≤ k` are bounded by `S` and `∇ᵏw` has `α`-Hölder parallel increments
with constant `κ` at scale `δ`.

Together with `TauCeti.HolderSection.exists_forall_norm_le_and_hasParallelIncrementLE_mul_norm`,
the finite-chart norm of `C^{k,α}(V)` is equivalent to a norm defined by the metrics and the
connections alone. -/
theorem exists_forall_norm_le_of_iteratedCovariantDerivative (hα : α ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A k α) (S κ : ℝ≥0),
      (∀ j ≤ k, ∀ x, ‖iteratedCovariantDerivative covT cov j (toSection w) x‖ ≤ S) →
      cov'.HasParallelIncrementLE α κ δ (iteratedCovariantDerivative covT cov k (toSection w)) →
        ‖w‖ ≤ C * (S + κ) := by
  have := A.t2Space
  obtain ⟨C, hC⟩ := exists_norm_le_mul_add_norm_iteratedCovariantDerivativeHolderL (A := A)
    (k := 0) (j := k) covT cov hα (zero_add k).symm
  obtain ⟨D, hD⟩ := exists_forall_norm_le_of_hasParallelIncrementLE
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A.tangentMultilinear k) cov' hα hδ
  refine ⟨C * (1 + D), fun w S κ hS hκ ↦ ?_⟩
  have h := hD (iteratedCovariantDerivativeHolderL covT cov hα (zero_add k).symm w) S κ
    (by simpa using hS k le_rfl) (by simpa using hκ)
  refine (hC w S fun j hj ↦ hS j hj.le).trans ?_
  push_cast
  rw [mul_assoc]
  gcongr
  linarith [κ.coe_nonneg]

end HolderSection

end TauCeti
