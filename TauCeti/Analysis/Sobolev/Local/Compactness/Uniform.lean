/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Compactness
public import TauCeti.Analysis.Sobolev.Local.Morrey
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Topology.Algebra.IsUniformGroup.Basic

/-!
# Locally uniform convergence of local Rellich subsequences for `p > 2`

Let `Ω` be an open subset of `ℂ` and `2 < p ≤ ∞`. Local Rellich compactness
(`TauCeti.exists_subseq_memWkpLoc_tendsto_wkp`) extracts, from a sequence bounded in `W^{k+1,p}`
on every relatively compact open subset of `Ω`, a subsequence converging in `W^{k,p}` on every such
subset. This file upgrades that convergence: the precise representatives of the subsequence and
of its weak derivatives of orders `1` through `k` converge locally uniformly on `Ω`, that is,
uniformly on every compact subset of `Ω`. These are the representatives that are continuous by
Morrey's embedding (`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`), so this is `C^k`
convergence on compact subsets in the precise-representative form.

The argument is an interpolation between the `W^{1,p}` bound and the `Lᵖ` convergence, made in
`TauCeti.Analysis.Sobolev.Local.FirstOrder.Morrey` for domains of any finite dimension:
`TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_eLpNorm` states that a locally
`Lᵖ` sequence with weak derivatives bounded in `Lᵖ` on compact sets which converges in `Lᵖ` on
compact sets to some `g` converges locally uniformly to the precise representative of `g`. Nothing
is assumed about the limit `g`; this matters at the top order `k`, where the limit of the order-`k`
derivatives is not known to have a weak derivative. This file applies it on planar domains, where
`2 < p` is the condition that `p` exceed the dimension.

## Main declarations

* `TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp` and
  `TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_iteratedGradient_of_tendsto_wkp`: for
  real functions, convergence in `W^{k,p}` together with bounds in `W^{k+1,p}` on relatively
  compact subsets gives locally uniform convergence of the precise representatives of the
  function and of its weak derivatives of orders `1` through `k`, recorded as iterated
  gradients.
* `TauCeti.exists_subseq_memWkpLoc_tendstoLocallyUniformlyOn`: local Rellich with `C^k`
  convergence on compact subsets, for real functions.
* `Module.Basis.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp` and
  `Module.Basis.exists_subseq_memWkpLoc_tendstoLocallyUniformlyOn`: the vector-valued versions,
  through the coordinates in a basis.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (Morrey's embedding and Rellich's theorem for local Sobolev spaces).
* L. C. Evans, *Partial Differential Equations*, §5.6.2 and §5.7.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section Rellich

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens ℂ} {k : ℕ}

/-- Every compact subset of an open `Ω ⊆ ℂ` lies in an open `W` whose closure is compact and
contained in `Ω`, and then `W ≤ Ω`. -/
private theorem exists_opens_of_isCompact {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ W : Opens ℂ, K ⊆ W ∧ IsCompact (closure (W : Set ℂ)) ∧ closure (W : Set ℂ) ⊆ Ω ∧
      W ≤ Ω := by
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  exact ⟨W, hKW, hWc, hWΩ, SetLike.coe_subset_coe.1 (subset_closure.trans hWΩ)⟩

/-- Under the boundedness hypothesis of `TauCeti.exists_subseq_memWkpLoc_tendsto_wkp`, the fields
of chains `G m` of iterated weak gradients of the `u m` on `Ω` lie in `Lᵖ(K)`, with bounds uniform
in `m`, for every compact `K ⊆ Ω`. -/
private theorem exists_memLp_and_eLpNorm_le_of_chain {u : ℕ → ℂ → ℝ}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] u m)
    {G : ℕ → (i : ℕ) → ℂ → IteratedGradient ℂ i}
    (hG0 : ∀ m, HasWeakFDerivOn volume Ω (u m) fun z => innerSL ℝ (G m 0 z))
    (hG : ∀ m, ∀ i < k, HasWeakFDerivOn volume Ω (G m i) (G m (i + 1)))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ M : ℝ≥0, ∀ m, ∀ j ≤ k, MemLp (G m j) p (volume.restrict K) ∧
      eLpNorm (G m j) p (volume.restrict K) ≤ M := by
  obtain ⟨W, hKW, hWc, hWΩ, hWle⟩ := exists_opens_of_isCompact hK hKΩ
  obtain ⟨R, hR⟩ := hu W hWc hWΩ
  refine ⟨R.toNNReal, fun m j hj => ?_⟩
  obtain ⟨y, hyR, hy⟩ := hR m
  obtain ⟨-, hb⟩ := Wkp.ae_eq_iteratedGradient_and_eLpNorm_le_of_chain k y hy
    ((hG0 m).mono hWle) fun i hi => (hG m i hi).mono hWle
  have hKW' : volume.restrict K ≤ volume.restrict W := Measure.restrict_mono hKW le_rfl
  exact ⟨(hb j hj).1.mono_measure hKW', (eLpNorm_mono_measure _ hKW').trans
    ((hb j hj).2.trans (ENNReal.ofReal_le_ofReal hyR))⟩

/-- Under the hypotheses of
`TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp`, every compact `K ⊆ Ω`
lies in an open `W ≤ Ω` carrying representatives `y m` of the `u m` and `w` of `v` in
`Wkp volume W p k` with `y m → w`. -/
private theorem exists_wkp_tendsto_of_isCompact {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] u m)
    (hv : MemWkpLoc p Ω k v)
    (hlim : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ (y : ℕ → Wkp volume W p k) (w : Wkp volume W p k),
        (∀ m, Wkp.value k (y m) =ᵐ[volume.restrict W] u m) →
        Wkp.value k w =ᵐ[volume.restrict W] v → Tendsto y atTop (𝓝 w))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ W : Opens ℂ, K ⊆ W ∧ W ≤ Ω ∧ ∃ (y : ℕ → Wkp volume W p k) (w : Wkp volume W p k),
      (∀ m, Wkp.value k (y m) =ᵐ[volume.restrict W] u m) ∧
        Wkp.value k w =ᵐ[volume.restrict W] v ∧ Tendsto y atTop (𝓝 w) := by
  obtain ⟨W, hKW, hWc, hWΩ, hWle⟩ := exists_opens_of_isCompact hK hKΩ
  obtain ⟨R, hR⟩ := hu W hWc hWΩ
  choose V _ hV using hR
  obtain ⟨w, hw⟩ := hv.exists_wkp hWc hWΩ
  have hy : ∀ m, Wkp.value k (Wkp.lowerOrder k (V m)) =ᵐ[volume.restrict W] u m := fun m => by
    rw [← Wkp.value_succ]
    exact hV m
  exact ⟨W, hKW, hWle, _, w, hy, hw, hlim W hWc hWΩ _ w hy hw⟩

/-- **Locally uniform convergence of local Rellich limits.** Let `2 < p ≤ ∞`. Let `u m` be real
functions bounded in `W^{k+1,p}` on every relatively compact open subset `W` of `Ω`, as in
`TauCeti.exists_subseq_memWkpLoc_tendsto_wkp`, which converge in `W^{k,p}` on every such `W` to
`v ∈ MemWkpLoc p Ω k`: representatives of `u m` in `Wkp volume W p k` converge to the
representative of `v`. Then the precise representatives of the `u m` converge to the precise
representative of `v` locally uniformly on `Ω`. -/
theorem tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp (hp : 2 < p)
    {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] u m)
    (hv : MemWkpLoc p Ω k v)
    (hlim : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ (y : ℕ → Wkp volume W p k) (w : Wkp volume W p k),
        (∀ m, Wkp.value k (y m) =ᵐ[volume.restrict W] u m) →
        Wkp.value k w =ᵐ[volume.restrict W] v → Tendsto y atTop (𝓝 w)) :
    TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (u m))
      (preciseRepresentative volume v) atTop Ω := by
  have hum := memWkpLoc_of_forall_exists_wkp_norm_le hu
  choose _ G hG0 hG _ using fun m => (memWkpLoc_succ_iff_exists_iteratedGradient k).1 (hum m)
  refine tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_eLpNorm
    (by rwa [Complex.finrank_real_complex, Nat.cast_ofNat])
    (D := fun m z => innerSL ℝ (G m 0 z)) (fun m => (hum m).memLpLoc) hG0
    (fun K hK hKΩ => ?_) (fun K hK hKΩ => ?_)
  · obtain ⟨M, hM⟩ := exists_memLp_and_eLpNorm_le_of_chain hu hG0 hG hK hKΩ
    -- `innerSL ℝ` is the linear isometry `InnerProductSpace.toDualMap ℝ ℂ`.
    refine ⟨M, fun m => ?_⟩
    simpa only [← InnerProductSpace.toContinuousLinearMap_toDualMap,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.eLpNorm_comp] using
        (hM m 0 (Nat.zero_le _)).2
  · obtain ⟨W, hKW, -, y, w, hy, hw, hyw⟩ := exists_wkp_tendsto_of_isCompact hu hv hlim hK hKΩ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Wkp.tendsto_eLpNorm_sub_of_tendsto hyw hy hw) (fun _ => bot_le)
      fun m => eLpNorm_mono_measure _ (Measure.restrict_mono hKW le_rfl)

/-- **Locally uniform convergence of the iterated weak gradients of local Rellich limits.** Let
`2 < p ≤ ∞` and let `u m` and `v` be as in
`TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp`. Let `G m` be a chain of
iterated weak gradients of `u m` on `Ω` through order `k + 1`, and `H` one of `v` through order
`k`, as in `TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient`. Then for every `i < k` the
precise representatives of the `G m i` converge to the precise representative of `H i` locally
uniformly on `Ω`. Together with the convergence of the values this is `C^k` convergence on compact
subsets of `Ω`; the chains are unique almost everywhere, so the statement does not depend on
their choice. -/
theorem tendstoLocallyUniformlyOn_preciseRepresentative_iteratedGradient_of_tendsto_wkp
    (hp : 2 < p) {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] u m)
    (hv : MemWkpLoc p Ω k v)
    (hlim : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ (y : ℕ → Wkp volume W p k) (w : Wkp volume W p k),
        (∀ m, Wkp.value k (y m) =ᵐ[volume.restrict W] u m) →
        Wkp.value k w =ᵐ[volume.restrict W] v → Tendsto y atTop (𝓝 w))
    {G : ℕ → (i : ℕ) → ℂ → IteratedGradient ℂ i} {H : (i : ℕ) → ℂ → IteratedGradient ℂ i}
    (hG0 : ∀ m, HasWeakFDerivOn volume Ω (u m) fun z => innerSL ℝ (G m 0 z))
    (hG : ∀ m, ∀ i < k, HasWeakFDerivOn volume Ω (G m i) (G m (i + 1)))
    (hH0 : 0 < k → HasWeakFDerivOn volume Ω v fun z => innerSL ℝ (H 0 z))
    (hH : ∀ i, i + 1 < k → HasWeakFDerivOn volume Ω (H i) (H (i + 1))) {i : ℕ} (hi : i < k) :
    TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (G m i))
      (preciseRepresentative volume (H i)) atTop Ω := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_eLpNorm
    (by rwa [Complex.finrank_real_complex, Nat.cast_ofNat])
    (D := fun m => G m (i + 1))
    (fun m => memLpLoc_iff.2 fun K hKΩ hK =>
      ((exists_memLp_and_eLpNorm_le_of_chain hu hG0 hG hK hKΩ).choose_spec m i (by omega)).1)
    (fun m => hG m i hi) (fun K hK hKΩ => ?_) (fun K hK hKΩ => ?_)
  · obtain ⟨M, hM⟩ := exists_memLp_and_eLpNorm_le_of_chain hu hG0 hG hK hKΩ
    exact ⟨M, fun m => (hM m (i + 1) (by omega)).2⟩
  · obtain ⟨W, hKW, hWle, y, w, hy, hw, hyw⟩ := exists_wkp_tendsto_of_isCompact hu hv hlim hK hKΩ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Wkp.tendsto_eLpNorm_sub_of_tendsto_of_chain n hyw hy hw (fun m => (hG0 m).mono hWle)
        (fun m j hj => (hG m j (by omega)).mono hWle) ((hH0 (by omega)).mono hWle)
        (fun j hj => (hH j (by omega)).mono hWle) (by omega : i ≤ n))
      (fun _ => bot_le) fun m => eLpNorm_mono_measure _ (Measure.restrict_mono hKW le_rfl)

/-- **Local Rellich compactness with `C^k` convergence on compact sets.** Let `2 < p ≤ ∞` and let
`u m` be real functions bounded in `W^{k+1,p}` on every relatively compact open subset of `Ω`, as
in `TauCeti.exists_subseq_memWkpLoc_tendsto_wkp`. Then there are a subsequence `u (φ m)` and a
limit `v ∈ MemWkpLoc p Ω k` such that the precise representatives of the `u (φ m)` converge to that
of `v` locally uniformly on `Ω`, and so do those of the fields `G m i`, `i < k`, which record the
weak derivatives of orders `1` through `k`, for any chains `G m` of `u (φ m)` and `H` of `v` as in
`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient`. -/
theorem exists_subseq_memWkpLoc_tendstoLocallyUniformlyOn (hp : 2 < p) {u : ℕ → ℂ → ℝ}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] u m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → ℝ, MemWkpLoc p Ω k v ∧
      TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (u (φ m)))
        (preciseRepresentative volume v) atTop Ω ∧
      ∀ (G : ℕ → (i : ℕ) → ℂ → IteratedGradient ℂ i) (H : (i : ℕ) → ℂ → IteratedGradient ℂ i),
        (∀ m, HasWeakFDerivOn volume Ω (u (φ m)) fun z => innerSL ℝ (G m 0 z)) →
        (∀ m, ∀ i < k, HasWeakFDerivOn volume Ω (G m i) (G m (i + 1))) →
        (0 < k → HasWeakFDerivOn volume Ω v fun z => innerSL ℝ (H 0 z)) →
        (∀ i, i + 1 < k → HasWeakFDerivOn volume Ω (H i) (H (i + 1))) →
        ∀ i < k, TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (G m i))
          (preciseRepresentative volume (H i)) atTop Ω := by
  obtain ⟨φ, hφ, v, hv, hlim⟩ := exists_subseq_memWkpLoc_tendsto_wkp hu
  have hu' : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] u (φ m) := fun W hWc hWΩ => by
    obtain ⟨R, hR⟩ := hu W hWc hWΩ
    exact ⟨R, fun m => hR (φ m)⟩
  exact ⟨φ, hφ, v, hv, tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp hp hu' hv
    hlim, fun G H hG0 hG hH0 hH i hi =>
      tendstoLocallyUniformlyOn_preciseRepresentative_iteratedGradient_of_tendsto_wkp hp hu' hv
        hlim hG0 hG hH0 hH hi⟩

end Rellich

section Basis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
  {p : ℝ≥0∞} {Ω : Opens ℂ}

/-- **Locally uniform convergence of vector-valued local Rellich limits.** Let `F` be a
finite-dimensional real vector space with basis `b`, let `2 < p ≤ ∞`, and let `u m : ℂ → F` have
coordinates bounded in `W^{k+1,p}` on every relatively compact open subset `W` of `Ω` which
converge in `W^{k,p}` on every such `W` to the coordinates of `v ∈ MemWkpLoc p Ω k`, as produced by
`Module.Basis.exists_subseq_memWkpLoc_tendsto_wkp`. Then the precise representatives of the `u m`
converge to that of `v` locally uniformly on `Ω`. The iterated weak gradients converge coordinate
by coordinate, by
`TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_iteratedGradient_of_tendsto_wkp`. -/
theorem _root_.Module.Basis.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp
    [Finite ι] [Fact (1 ≤ p)] {k : ℕ} (b : Module.Basis ι ℝ F) (hp : 2 < p) {u : ℕ → ℂ → F}
    {v : ℂ → F}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ i, ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] fun z => b.repr (u m z) i)
    (hv : MemWkpLoc p Ω k v)
    (hlim : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ i (y : ℕ → Wkp volume W p k) (w : Wkp volume W p k),
        (∀ m, Wkp.value k (y m) =ᵐ[volume.restrict W] fun z => b.repr (u m z) i) →
        Wkp.value k w =ᵐ[volume.restrict W] (fun z => b.repr (v z) i) →
        Tendsto y atTop (𝓝 w)) :
    TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (u m))
      (preciseRepresentative volume v) atTop Ω := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hp1 : 1 ≤ p := one_le_two.trans hp.le
  have hc : ∀ i, TendstoLocallyUniformlyOn
      (fun m => preciseRepresentative volume fun z => b.repr (u m z) i)
      (preciseRepresentative volume fun z => b.repr (v z) i) atTop Ω := fun i =>
    TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp hp
      (fun W hWc hWΩ => hu W hWc hWΩ i) (b.memWkpLoc_iff.1 hv i)
      fun W hWc hWΩ => hlim W hWc hWΩ i
  have hum : ∀ m i, MemWkpLoc p Ω 1 fun z => b.repr (u m z) i := fun m i =>
    (memWkpLoc_of_forall_exists_wkp_norm_le (fun W hWc hWΩ => hu W hWc hWΩ i) m).of_le
      (by omega)
  have hcv : ∀ i, ContinuousOn (preciseRepresentative volume fun z => b.repr (v z) i) Ω :=
    fun i => (hc i).continuousOn
      (Eventually.of_forall fun m => (hum m i).continuousOn_preciseRepresentative hp).frequently
  -- Combine the coordinates.
  have hterm : ∀ i, TendstoLocallyUniformlyOn
      (fun m z => preciseRepresentative volume (fun w => b.repr (u m w) i) z • b i)
      (fun z => preciseRepresentative volume (fun w => b.repr (v w) i) z • b i) atTop Ω :=
    fun i => by
      simpa only [Function.comp_def, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self] using
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)).uniformContinuous
          |>.comp_tendstoLocallyUniformlyOn (hc i)
  refine ((TendstoLocallyUniformlyOn.finsetSum Finset.univ fun i _ => hterm i).congr
    fun m => ?_).congr_right ?_
  · exact (b.eqOn_preciseRepresentative_sum_repr hp1 (b.memWkpLoc_iff.2 (hum m)).memLpLoc fun i =>
      (hum m i).continuousOn_preciseRepresentative hp).symm
  · exact (b.eqOn_preciseRepresentative_sum_repr hp1 hv.memLpLoc hcv).symm

/-- **Local Rellich compactness with `C^k` convergence on compact sets, vector-valued version.**
Let `F` be a finite-dimensional real vector space with basis `b`, let `2 < p ≤ ∞`, and let
`u m : ℂ → F` have coordinates bounded in `W^{k+1,p}` on every relatively compact open subset of
`Ω`. Then there are a subsequence `u (φ m)` and a limit `v ∈ MemWkpLoc p Ω k` such that the precise
representatives of the `u (φ m)` converge to that of `v` locally uniformly on `Ω`, and, coordinate
by coordinate, so do those of the fields `G m j`, `j < k`, recording the weak derivatives of orders
`1` through `k`, for any chains
`G m` of the coordinates of `u (φ m)` and `H` of the coordinate of `v`. -/
theorem _root_.Module.Basis.exists_subseq_memWkpLoc_tendstoLocallyUniformlyOn [Finite ι]
    [Fact (1 ≤ p)]
    {k : ℕ} (b : Module.Basis ι ℝ F) (hp : 2 < p) {u : ℕ → ℂ → F}
    (hu : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ i, ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] fun z => b.repr (u m z) i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → F, MemWkpLoc p Ω k v ∧
      TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (u (φ m)))
        (preciseRepresentative volume v) atTop Ω ∧
      ∀ i (G : ℕ → (j : ℕ) → ℂ → IteratedGradient ℂ j) (H : (j : ℕ) → ℂ → IteratedGradient ℂ j),
        (∀ m, HasWeakFDerivOn volume Ω (fun z => b.repr (u (φ m) z) i)
          fun z => innerSL ℝ (G m 0 z)) →
        (∀ m, ∀ j < k, HasWeakFDerivOn volume Ω (G m j) (G m (j + 1))) →
        (0 < k → HasWeakFDerivOn volume Ω (fun z => b.repr (v z) i)
          fun z => innerSL ℝ (H 0 z)) →
        (∀ j, j + 1 < k → HasWeakFDerivOn volume Ω (H j) (H (j + 1))) →
        ∀ j < k, TendstoLocallyUniformlyOn (fun m => preciseRepresentative volume (G m j))
          (preciseRepresentative volume (H j)) atTop Ω := by
  obtain ⟨φ, hφ, v, hv, hlim⟩ := b.exists_subseq_memWkpLoc_tendsto_wkp hu
  have hu' : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∀ i, ∃ R : ℝ, ∀ m, ∃ y : Wkp volume W p (k + 1),
        ‖y‖ ≤ R ∧ Wkp.value (k + 1) y =ᵐ[volume.restrict W] fun z => b.repr (u (φ m) z) i :=
    fun W hWc hWΩ i => by
      obtain ⟨R, hR⟩ := hu W hWc hWΩ i
      exact ⟨R, fun m => hR (φ m)⟩
  exact ⟨φ, hφ, v, hv, b.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_wkp hp hu' hv
    hlim, fun i G H hG0 hG hH0 hH j hj =>
      tendstoLocallyUniformlyOn_preciseRepresentative_iteratedGradient_of_tendsto_wkp hp
        (fun W hWc hWΩ => hu' W hWc hWΩ i) (b.memWkpLoc_iff.1 hv i)
        (fun W hWc hWΩ => hlim W hWc hWΩ i) hG0 hG hH0 hH hj⟩

end Basis

end TauCeti
