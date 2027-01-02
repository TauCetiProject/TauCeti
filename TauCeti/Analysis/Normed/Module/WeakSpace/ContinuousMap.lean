/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Normed.Module.WeakSpace.DoubleLimit
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.DoubleLimit

/-!
# Weak convergence and weak compactness in `C(K)`

Let `K` be a compact space and let `𝕜` be `ℝ` or `ℂ`. This file describes the weak topology of the
Banach space `C(K, 𝕜)` through values at points.

A sequence in `C(K, 𝕜)` converges weakly to `g : C(K, 𝕜)` exactly when it is norm bounded and
converges pointwise to `g`: a continuous functional is integration against a scalar measure of
finite variation, so dominated convergence applies. By the Eberlein–Šmulian theorem, a set `S` then
has weakly compact closure exactly when it is bounded and each of its sequences has a subsequence
converging pointwise to a continuous function.

**Grothendieck's double-limit criterion** removes the subsequences. For a dense set `D ⊆ K`, a
bounded set `S` has weakly compact closure if and only if
`limₙ limₘ f n (x m) = limₘ limₙ f n (x m)` for all sequences `f` in `S` and `x` in `D` such that
both iterated limits exist. The criterion only sees the values of `S` on `D`, which makes it usable
for bounded continuous functions on a noncompact space, a dense subset of its compactifications.
The analogous criterion for weakly compact operators,
`ContinuousLinearMap.isWeaklyCompact_iff_forall_tendsto_dual`, tests against all bounded sequences
of functionals instead of point evaluations.

The space `K` need not be Hausdorff.

## Main declarations

* `TauCeti.tendsto_toWeakSpace_iff_isBounded_range_and_forall_apply`: a sequence converges weakly to
  a given `g : C(K, 𝕜)` iff it is norm bounded and converges pointwise to `g`.
* `TauCeti.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_exists_subseq`: a set is
  relatively weakly compact iff it is norm bounded and each of its sequences has a subsequence
  converging pointwise to a continuous function.
* `ContinuousMap.isCompact_closure_toWeakSpace_mul`: the pointwise products of the elements of two
  relatively weakly compact sets form a relatively weakly compact set.
* `IsCompact.iterated_limits_eval_eq_of_closure_toWeakSpace`: iterated limits of point evaluations
  agree on relatively weakly compact sets. Here `𝕜` may be any proper nontrivially normed field.
* `Dense.isCompact_closure_toWeakSpace_iff_forall_tendsto`: Grothendieck's criterion.

## References

* A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*,
  Amer. J. Math. 74 (1952), 168–186, Théorème 6.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley (1989),
  Appendix A.
-/

public section

open Bornology Filter MeasureTheory Set Topology

variable {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K]

/-- If `S ⊆ C(K, 𝕜)` has weakly compact closure, with `K` compact, then the iterated limits of
`f n (x m)` agree whenever they exist, for all families `f` in `S` and `x` in `K`. Here `𝕜` is
any proper nontrivially normed field. This is `IsCompact.iterated_limits_eq_of_closure_toWeakSpace`
for the point evaluations. -/
theorem IsCompact.iterated_limits_eval_eq_of_closure_toWeakSpace [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] {S : Set C(K, 𝕜)} (hS : IsCompact (closure (toWeakSpace 𝕜 C(K, 𝕜) '' S)))
    {ι κ : Type*} {l : Filter ι} [l.NeBot] {l' : Filter κ} [l'.NeBot] {f : ι → C(K, 𝕜)}
    (hf : ∀ n, f n ∈ S) {x : κ → K} {u : ι → 𝕜} {v : κ → 𝕜} {a b : 𝕜}
    (hu : ∀ n, Tendsto (fun m ↦ f n (x m)) l' (𝓝 (u n))) (ha : Tendsto u l (𝓝 a))
    (hv : ∀ m, Tendsto (fun n ↦ f n (x m)) l (𝓝 (v m))) (hb : Tendsto v l' (𝓝 b)) :
    a = b :=
  hS.iterated_limits_eq_of_closure_toWeakSpace hf (φ := fun m ↦ ContinuousMap.evalCLM 𝕜 (x m))
    (isBounded_iff_forall_norm_le.2 ⟨1, forall_mem_range.2 fun m ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
        simpa using h.norm_coe_le_norm (x m)⟩) hu ha hv hb

variable [RCLike 𝕜]

/-- Bounded pointwise convergence implies convergence under every continuous functional, for `K`
Hausdorff: represent the functional by a measure and use dominated convergence. -/
private theorem TauCeti.tendsto_strongDual_apply_of_t2Space [T2Space K] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → C(K, 𝕜)} {g : C(K, 𝕜)} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) (h : ∀ x, Tendsto (fun i ↦ u i x) l (𝓝 (g x)))
    (φ : StrongDual 𝕜 C(K, 𝕜)) : Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ g)) := by
  borelize K
  obtain ⟨μ, ⟨-, hφ⟩, -⟩ := φ.exists_unique_vectorMeasure_regular
  simp only [← hφ]
  borelize 𝕜
  exact VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (.of_forall fun i ↦ (u i).continuous.aestronglyMeasurable)
    (hC.mono fun i hi ↦ .of_forall fun x ↦ ((u i).norm_coe_le_norm x).trans hi)
    (integrable_const C) (.of_forall h)

/-- In `C(K, 𝕜)` with `K` compact, bounded pointwise convergence to a continuous function implies
weak convergence, along any countably generated filter. -/
theorem Filter.Eventually.tendsto_toWeakSpace_of_forall_apply {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → C(K, 𝕜)} {g : C(K, 𝕜)} {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (h : ∀ x, Tendsto (fun i ↦ u i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ toWeakSpace 𝕜 C(K, 𝕜) (u i)) l (𝓝 (toWeakSpace 𝕜 C(K, 𝕜) g)) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ ?_
  -- Continuous functions on `K` are continuous functions on its largest Hausdorff quotient.
  have : CompactSpace (T2Quotient K) :=
    (T2Quotient.surjective_mk K).compactSpace (T2Quotient.continuous_mk K)
  let π : C(K, T2Quotient K) := ⟨T2Quotient.mk, T2Quotient.continuous_mk K⟩
  let L (f : C(K, 𝕜)) : C(T2Quotient K, 𝕜) :=
    ⟨T2Quotient.lift f.continuous, T2Quotient.continuous_lift f.continuous⟩
  have hL (f : C(K, 𝕜)) (x : K) : L f (T2Quotient.mk x) = f x := T2Quotient.lift_mk f.continuous x
  have hLπ (f : C(K, 𝕜)) : ContinuousMap.compCLM 𝕜 𝕜 π (L f) = f := ContinuousMap.ext (hL f)
  have := TauCeti.tendsto_strongDual_apply_of_t2Space (u := fun i ↦ L (u i)) (g := L g) (C := C)
    (hC.mono fun i hi ↦ (ContinuousMap.norm_le _ ((norm_nonneg _).trans hi)).2 <|
      (T2Quotient.surjective_mk K).forall.2 fun x ↦
        (congrArg norm (hL (u i) x)).trans_le (((u i).norm_coe_le_norm x).trans hi))
    ((T2Quotient.surjective_mk K).forall.2 fun x ↦ by
      simpa only [← hL] using h x) (φ.comp (ContinuousMap.compCLM 𝕜 𝕜 π))
  simpa only [ContinuousLinearMap.comp_apply, hLπ] using this

/-- A sequence in `C(K, 𝕜)`, with `K` compact, converges weakly to a given `g : C(K, 𝕜)` if and
only if it is norm bounded and converges pointwise to `g`. -/
theorem TauCeti.tendsto_toWeakSpace_iff_isBounded_range_and_forall_apply
    {u : ℕ → C(K, 𝕜)} {g : C(K, 𝕜)} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 C(K, 𝕜) (u n)) atTop (𝓝 (toWeakSpace 𝕜 C(K, 𝕜) g)) ↔
      IsBounded (range u) ∧ ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := by
  refine ⟨fun h ↦ ⟨h.isBounded_range_of_toWeakSpace, fun x ↦ ?_⟩, fun ⟨hu, h⟩ ↦ ?_⟩
  · exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h (ContinuousMap.evalCLM 𝕜 x)
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu
    exact Eventually.tendsto_toWeakSpace_of_forall_apply
      (.of_forall fun n ↦ hC _ (mem_range_self n)) h

/-- A subset of `C(K, 𝕜)`, with `K` compact, has weakly compact closure if and only if it is norm
bounded and each of its sequences has a subsequence converging pointwise to a continuous
function. -/
theorem TauCeti.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_exists_subseq
    {S : Set C(K, 𝕜)} :
    IsCompact (closure (toWeakSpace 𝕜 C(K, 𝕜) '' S)) ↔
      IsBounded S ∧ ∀ f : ℕ → C(K, 𝕜), (∀ n, f n ∈ S) → ∃ (g : C(K, 𝕜)) (σ : ℕ → ℕ),
        StrictMono σ ∧ ∀ x, Tendsto (fun n ↦ f (σ n) x) atTop (𝓝 (g x)) := by
  rw [TauCeti.isCompact_closure_toWeakSpace_iff]
  refine ⟨fun h ↦ ⟨TauCeti.isBounded_of_forall_tendsto_subseq_toWeakSpace h, fun f hf ↦ ?_⟩,
    fun ⟨hS, h⟩ f hf ↦ ?_⟩
  · obtain ⟨g, σ, hσ, hlim⟩ := h f hf
    exact ⟨g, σ, hσ, (tendsto_toWeakSpace_iff_isBounded_range_and_forall_apply.1 hlim).2⟩
  · obtain ⟨g, σ, hσ, hlim⟩ := h f hf
    exact ⟨g, σ, hσ, tendsto_toWeakSpace_iff_isBounded_range_and_forall_apply.2
      ⟨hS.subset (range_subset_iff.2 fun n ↦ hf (σ n)), hlim⟩⟩

open scoped Pointwise in
/-- If `S` and `T` are relatively weakly compact subsets of `C(K, 𝕜)`, with `K` compact, then so is
the set `S * T` of products `f * g` with `f ∈ S` and `g ∈ T`. -/
theorem ContinuousMap.isCompact_closure_toWeakSpace_mul {S T : Set C(K, 𝕜)}
    (hS : IsCompact (closure (toWeakSpace 𝕜 C(K, 𝕜) '' S)))
    (hT : IsCompact (closure (toWeakSpace 𝕜 C(K, 𝕜) '' T))) :
    IsCompact (closure (toWeakSpace 𝕜 C(K, 𝕜) '' (S * T))) := by
  rw [TauCeti.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_exists_subseq] at hS hT ⊢
  refine ⟨isBounded_mul hS.1 hT.1, fun h hh ↦ ?_⟩
  choose f hf g hg hfg using fun n ↦ mem_mul.1 (hh n)
  obtain ⟨f', σ, hσ, hf'⟩ := hS.2 f hf
  obtain ⟨g', τ, hτ, hg'⟩ := hT.2 (g ∘ σ) fun n ↦ hg (σ n)
  refine ⟨f' * g', σ ∘ τ, hσ.comp hτ, fun x ↦ ?_⟩
  simpa only [← hfg, mul_apply, Function.comp_apply] using
    ((hf' x).comp hτ.tendsto_atTop).mul (hg' x)

/-- **Grothendieck's double-limit criterion.** Let `K` be compact, `D ⊆ K` dense and `S ⊆ C(K, 𝕜)`
bounded. Then `S` has weakly compact closure if and only if, for all sequences `f` in `S` and `x` in
`D` such that the iterated limits `limₙ limₘ f n (x m)` and `limₘ limₙ f n (x m)` both exist, these
limits are equal. -/
theorem Dense.isCompact_closure_toWeakSpace_iff_forall_tendsto {D : Set K} (hD : Dense D)
    {S : Set C(K, 𝕜)} (hS : IsBounded S) :
    IsCompact (closure (toWeakSpace 𝕜 C(K, 𝕜) '' S)) ↔
      ∀ (f : ℕ → C(K, 𝕜)) (x : ℕ → K), (∀ n, f n ∈ S) → (∀ m, x m ∈ D) →
        ∀ (u v : ℕ → 𝕜) (a b : 𝕜),
          (∀ n, Tendsto (fun m ↦ f n (x m)) atTop (𝓝 (u n))) → Tendsto u atTop (𝓝 a) →
          (∀ m, Tendsto (fun n ↦ f n (x m)) atTop (𝓝 (v m))) → Tendsto v atTop (𝓝 b) →
          a = b := by
  refine ⟨fun h f x hf _ u v a b hu ha hv hb ↦
    h.iterated_limits_eval_eq_of_closure_toWeakSpace hf hu ha hv hb, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hS
  exact TauCeti.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_exists_subseq.2
    ⟨hS, fun f hf ↦ (isCompact_closedBall (0 : 𝕜) C).exists_subseq_tendsto_of_iterated_limits_eq
      (fun n y ↦ mem_closedBall_zero_iff.2 (((f n).norm_coe_le_norm y).trans (hC _ (hf n)))) hD
      fun φ x _ hx ↦ h (f ∘ φ) x (fun n ↦ hf (φ n)) hx⟩
