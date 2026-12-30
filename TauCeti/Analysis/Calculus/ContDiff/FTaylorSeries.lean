/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Submodule
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-!
# Taylor derivative series: transport, limits, and gluing

`HasFTaylorSeriesUpToOn.apply_mem_of_mapsTo`: for a Taylor derivative series `q` of `f` up to
order `n` on a set `s` of unique differentiability, if `f` maps `s` into a closed subspace, then
the coefficients `q x m` take values there at every `x ∈ s` and every order `m ≤ n`. The proof
uses the closed-subspace derivative criterion at each successive order; on a set of unique
differentiability the tangent cone densely spans the domain, so derivatives within the set stay
in the subspace.

`LinearIsometry.exists_hasFTaylorSeriesUpToOn_of_comp`: a Taylor derivative series of `i ∘ f` up
to order `n` on a set `s` lifts through a linear isometry `i` to one of `f` on `s` when its
coefficients of orders `m ≤ n` at points of `s` lie in the range of `i`; this lifting does not
require the range to be closed.

These set versions adapt the arguments of the global results
`HasFTaylorSeriesUpTo.apply_mem_of_range_subset` and
`LinearIsometry.exists_hasFTaylorSeriesUpTo_of_comp`, which are their specializations to
`Set.univ`.

Over a real or complex normed field, locally uniform limits of the coefficients of Taylor
derivative series are again Taylor derivative series, provided the underlying functions converge
pointwise. This is the derivative-compatibility step in completeness of smooth function spaces.
The set need not be open: it suffices that each of its points has a convex neighbourhood within
it, as for the closed half-spaces and orthants that are the chart targets of manifolds with
boundary or corners. The limit argument along segments in those neighbourhoods is
`Convex.hasFDerivWithinAt_of_tendstoLocallyUniformlyOn`.
`IsOpen.exists_smooth_of_locallyUniform_jet_limits` specializes this to canonical iterated
derivatives on an open set, recovering a smooth limit with those derivatives, and
`IsOpen.exists_contDiffOn_tendstoLocallyUniformlyOn_iteratedFDeriv` produces a `Cᵏ` limit of maps
whose derivatives through order `k` are uniformly Cauchy on compact sets, for a complete target.

Taylor series with matching coefficients glue across two closed sets on their union
(`HasFTaylorSeriesUpToOn.piecewise`).
For a closed cover of the whole space this gives a global piecewise Cᵏ criterion.
Finite sums and constant scalar multiples carry the corresponding coefficientwise series.
Basic evaluation and identity formulas for `ftaylorSeries` are also provided
(`TauCeti.ftaylorSeries_apply`, `TauCeti.ftaylorSeries_id`), and the iterated derivatives of
`fderiv 𝕜 g` are expressed through those of `g` (`TauCeti.iteratedFDeriv_fderiv`).
-/

public section

open Filter Set
open scoped ContDiff Topology

variable {𝕜 D F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : D → F} {q : D → FormalMultilinearSeries 𝕜 D F}
  {S : Submodule 𝕜 F}

/-- Let `q` be a Taylor derivative series up to order `n` of `f` on a set `s` of unique
differentiability, and let `f` map `s` into a closed subspace. Then at every point `x ∈ s`, the
coefficients of every order `m ≤ n` take values in that subspace. -/
theorem HasFTaylorSeriesUpToOn.apply_mem_of_mapsTo
    {s : Set D} (hq : HasFTaylorSeriesUpToOn n f q s) (hs : UniqueDiffOn 𝕜 s)
    (hS : IsClosed (S : Set F))
    (hf : MapsTo f s S) (m : ℕ) (hm : m ≤ n) {x : D} (hx : x ∈ s)
    (v : Fin m → D) : q x m v ∈ S := by
  let R (m : ℕ) : Submodule 𝕜 (D [×m]→L[𝕜] F) :=
    { carrier := {a | ∀ v, a v ∈ S}
      zero_mem' := fun _ ↦ S.zero_mem
      add_mem' := fun ha hb v ↦ S.add_mem (ha v) (hb v)
      smul_mem' := fun c _ ha v ↦ S.smul_mem c (ha v) }
  have hR (m : ℕ) : IsClosed (R m : Set (D [×m]→L[𝕜] F)) := by
    -- Unfold the carrier so closedness follows from the evaluation preimages.
    change IsClosed {a : D [×m]→L[𝕜] F | ∀ v, a v ∈ S}
    simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ hS.preimage (continuous_eval_const v)
  induction m generalizing x with
  | zero =>
    rw [hq.zero_eq' hx]
    exact hf hx
  | succ m ih =>
    have hmn : (m : WithTop ℕ∞) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hm
    let A := (q x (m + 1)).curryLeft
    let P := (R m).comap A.toLinearMap
    have hP : IsClosed (P : Set D) := (hR m).preimage A.continuous
    have hcone : tangentConeAt 𝕜 s x ⊆ P := fun u hu ↦
      (hq.fderivWithin m hmn x hx).apply_mem_of_eventually_sub_mem (hR m)
        (eventually_mem_nhdsWithin.mono fun y hy ↦ (R m).sub_mem
          (ih (le_of_lt hmn) hy) (ih (le_of_lt hmn) hx)) hu
    have hv : A (v 0) ∈ R m :=
      closure_minimal (Submodule.span_le.mpr hcone) hP ((hs x hx).dense_tangentConeAt _)
    simpa only [A, ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      using hv (Fin.tail v)

/-- For a Taylor derivative series up to order `n` of a function valued in a closed subspace,
the coefficients of every order `m ≤ n` take values in that subspace. -/
theorem HasFTaylorSeriesUpTo.apply_mem_of_range_subset
    (hq : HasFTaylorSeriesUpTo n f q) (hS : IsClosed (S : Set F))
    (hf : range f ⊆ S) (m : ℕ) (hm : m ≤ n) (x : D) (v : Fin m → D) : q x m v ∈ S :=
  (hasFTaylorSeriesUpToOn_univ_iff.2 hq).apply_mem_of_mapsTo uniqueDiffOn_univ hS
    (fun y _ ↦ hf ⟨y, rfl⟩) m hm (mem_univ x) v

/-- **Uniform limits of Taylor series on locally convex sets.** On a set each of whose points has
a convex neighbourhood within the set, locally uniform limits of Taylor derivative series are
Taylor derivative series of the pointwise limit. Such sets include convex sets, open sets, and
their intersections, for instance the closed half-spaces and orthants of models with boundary or
corners. No completeness of the target is needed once limits are given. -/
theorem HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn_of_convex [IsRCLikeNormedField 𝕜]
    [NormedSpace ℝ D] {s : Set D} (hs : ∀ x ∈ s, ∃ t ⊆ s, Convex ℝ t ∧ t ∈ 𝓝[s] x)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {fᵢ : ι → D → F} {qᵢ : ι → D → FormalMultilinearSeries 𝕜 D F}
    (h : ∀ i, HasFTaylorSeriesUpToOn n (fᵢ i) (qᵢ i) s)
    (hq : ∀ m : ℕ, m ≤ n →
      TendstoLocallyUniformlyOn (fun i x ↦ qᵢ i x m) (fun x ↦ q x m) l s)
    (hf : ∀ x ∈ s, Tendsto (fun i ↦ fᵢ i x) l (𝓝 (f x))) :
    HasFTaylorSeriesUpToOn n f q s := by
  constructor
  · intro x hx
    have hzero := ((continuousMultilinearCurryFin0 𝕜 D F).continuous.tendsto (q x 0)).comp
      ((hq 0 (by simp)).tendsto_at hx)
    exact tendsto_nhds_unique hzero (by
      simpa only [Function.comp_def, continuousMultilinearCurryFin0_apply,
        ← ContinuousMultilinearMap.curry0_apply, (h _).zero_eq _ hx] using hf x hx)
  · intro m hm x hx
    obtain ⟨t, hts, htc, ht⟩ := hs x hx
    have hsuc : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n :=
      ENat.add_one_natCast_le_withTop_of_lt hm
    have hc := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) ↦ D) F).isometry
    have hlim := hc.uniformContinuous.comp_tendstoLocallyUniformlyOn (hq (m + 1) hsuc)
    exact (htc.hasFDerivWithinAt_of_tendstoLocallyUniformlyOn (hlim.mono hts)
      (fun i y hy ↦ ((h i).fderivWithin m hm y (hts hy)).mono hts)
      (fun y hy ↦ (hq m hm.le).tendsto_at (hts hy))
      (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht
  · intro m hm
    exact (hq m hm).continuousOn (Filter.Eventually.of_forall fun i ↦ (h i).cont m hm).frequently

/-- On an open set, locally uniform limits of Taylor derivative series are Taylor derivative
series of the pointwise limit. No completeness of the target is needed once limits are given. -/
theorem HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn [IsRCLikeNormedField 𝕜]
    {s : Set D} (hs : IsOpen s) {ι : Type*} {l : Filter ι} [l.NeBot]
    {fᵢ : ι → D → F} {qᵢ : ι → D → FormalMultilinearSeries 𝕜 D F}
    (h : ∀ i, HasFTaylorSeriesUpToOn n (fᵢ i) (qᵢ i) s)
    (hq : ∀ m : ℕ, m ≤ n →
      TendstoLocallyUniformlyOn (fun i x ↦ qᵢ i x m) (fun x ↦ q x m) l s)
    (hf : ∀ x ∈ s, Tendsto (fun i ↦ fᵢ i x) l (𝓝 (f x))) :
    HasFTaylorSeriesUpToOn n f q s := by
  -- Balls are convex for the real structure obtained by restricting scalars.
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ 𝕜 D
  refine of_tendstoLocallyUniformlyOn_of_convex (fun x hx ↦ ?_) h hq hf
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hs x hx
  exact ⟨Metric.ball x r, hrs, convex_ball x r,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)⟩

/-- Locally uniform limits of Taylor derivative series are Taylor derivative series of the
pointwise limit. This is the whole-source specialization of the open-set result. -/
theorem HasFTaylorSeriesUpTo.of_tendstoLocallyUniformly [IsRCLikeNormedField 𝕜]
    {ι : Type*} {l : Filter ι} [l.NeBot] {fᵢ : ι → D → F}
    {qᵢ : ι → D → FormalMultilinearSeries 𝕜 D F}
    (h : ∀ i, HasFTaylorSeriesUpTo n (fᵢ i) (qᵢ i))
    (hq : ∀ m : ℕ, m ≤ n → TendstoLocallyUniformly (fun i x ↦ qᵢ i x m) (fun x ↦ q x m) l)
    (hf : ∀ x, Tendsto (fun i ↦ fᵢ i x) l (𝓝 (f x))) :
    HasFTaylorSeriesUpTo n f q :=
  hasFTaylorSeriesUpToOn_univ_iff.mp
    (HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn isOpen_univ
      (fun i ↦ (h i).hasFTaylorSeriesUpToOn univ)
      (fun m hm ↦ (hq m hm).tendstoLocallyUniformlyOn) (fun x _ ↦ hf x))


namespace IsOpen

/-- Locally uniform limits of all derivatives of smooth maps are the derivatives of one
smooth limit on an open set. The index filter is arbitrary and the target need not be complete. -/
theorem exists_smooth_of_locallyUniform_jet_limits [IsRCLikeNormedField 𝕜]
    {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : Set D} (hΩ : IsOpen Ω)
    (f : ι → D → F) (hf : ∀ i, ContDiffOn 𝕜 ∞ (f i) Ω)
    (g : (m : ℕ) → D → D [×m]→L[𝕜] F)
    (hg : ∀ m, TendstoLocallyUniformlyOn
      (fun i ↦ iteratedFDeriv 𝕜 m (f i)) (g m) l Ω) :
    ∃ u : D → F, ContDiffOn 𝕜 ∞ u Ω ∧ ∀ m, EqOn (iteratedFDeriv 𝕜 m u) (g m) Ω := by
  let u : D → F := fun x ↦ (g 0 x).curry0
  have hlim (m : ℕ) : TendstoLocallyUniformlyOn
      (fun i x ↦ ftaylorSeriesWithin 𝕜 (f i) Ω x m) (g m) l Ω := by
    apply (hg m).congr
    exact fun i x hx ↦ (iteratedFDerivWithin_of_isOpen (f := f i) m hΩ hx).symm
  have hT : HasFTaylorSeriesUpToOn ∞ u (fun x m ↦ g m x) Ω :=
    HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn hΩ
      (fun i ↦ (hf i).ftaylorSeriesWithin hΩ.uniqueDiffOn) (fun m _ ↦ hlim m) fun x hx ↦ by
        have ht := ((continuousMultilinearCurryFin0 𝕜 D F).continuous.tendsto (g 0 x)).comp
          ((hg 0).tendsto_at hx)
        simpa only [u, Function.comp_def, iteratedFDeriv_zero_eq_comp,
          continuousMultilinearCurryFin0_apply, ContinuousMultilinearMap.curry0_apply,
          continuousMultilinearCurryFin0_symm_apply_apply] using ht
  refine ⟨u, hT.contDiffOn, fun m x hx ↦ ?_⟩
  exact (iteratedFDerivWithin_of_isOpen m hΩ hx).symm.trans
    (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hΩ.uniqueDiffOn hx).symm

/-- Maps that are `Cᵏ` on an open set `s`, with derivatives of every order `i ≤ k` uniformly
Cauchy on compact subsets of `s`, converge in all these derivatives, locally uniformly on `s`, to a
map that is `Cᵏ` on `s`. Here the limits are not given but come from completeness of `F`; for
smooth maps with given limits of all orders see
`IsOpen.exists_smooth_of_locallyUniform_jet_limits`. -/
theorem exists_contDiffOn_tendstoLocallyUniformlyOn_iteratedFDeriv [IsRCLikeNormedField 𝕜]
    [LocallyCompactSpace D] [CompleteSpace F] {s : Set D} (hs : IsOpen s) {k : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → D → F} (hf : ∀ m, ContDiffOn 𝕜 k (f m) s)
    (hc : ∀ i ≤ k, ∀ K : Set D, IsCompact K → K ⊆ s →
      UniformCauchySeqOn (fun m ↦ iteratedFDeriv 𝕜 i (f m)) l K) :
    ∃ g : D → F, ContDiffOn 𝕜 k g s ∧ ∀ i ≤ k,
      TendstoLocallyUniformlyOn (fun m ↦ iteratedFDeriv 𝕜 i (f m)) (iteratedFDeriv 𝕜 i g) l s := by
  set Q : (i : ℕ) → D → D [×i]→L[𝕜] F := fun i x ↦ limUnder l fun m ↦ iteratedFDeriv 𝕜 i (f m) x
  have hpt : ∀ i ≤ k, ∀ x ∈ s, Tendsto (fun m ↦ iteratedFDeriv 𝕜 i (f m) x) l (𝓝 (Q i x)) :=
    fun i hi x hx ↦ tendsto_nhds_limUnder (CompleteSpace.complete
      ((hc i hi {x} isCompact_singleton (singleton_subset_iff.2 hx)).cauchy_map (mem_singleton x)))
  have hloc : ∀ i ≤ k, TendstoLocallyUniformlyOn (fun m ↦ iteratedFDeriv 𝕜 i (f m)) (Q i) l s :=
    fun i hi ↦ (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).2 fun K hKs hK ↦
      (hc i hi K hK hKs).tendstoUniformlyOn_of_tendsto fun x hx ↦ hpt i hi x (hKs hx)
  have hT : HasFTaylorSeriesUpToOn k (fun x ↦ Q 0 x 0) (fun x i ↦ Q i x) s :=
    HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn hs
      (fun m ↦ (hf m).ftaylorSeriesWithin hs.uniqueDiffOn)
      (fun i hi ↦ (hloc i (by exact_mod_cast hi)).congr fun m x hx ↦
        (iteratedFDerivWithin_of_isOpen i hs hx).symm)
      fun x hx ↦ by
        simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
          ((continuous_eval_const (0 : Fin 0 → D)).tendsto (Q 0 x)).comp
            (hpt 0 (Nat.zero_le k) x hx)
  refine ⟨fun x ↦ Q 0 x 0, hT.contDiffOn, fun i hi ↦ (hloc i hi).congr_right fun x hx ↦ ?_⟩
  exact (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn
    hx).trans (iteratedFDerivWithin_of_isOpen i hs hx)

end IsOpen

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A Taylor derivative series of `i ∘ f` up to order `n` on a set `s` lifts through the linear
isometry `i` to a Taylor derivative series of `f` up to order `n` on `s`, when its coefficients of
orders `m ≤ n` at points of `s` lie in the range of `i`. -/
theorem LinearIsometry.exists_hasFTaylorSeriesUpToOn_of_comp (i : E →ₗᵢ[𝕜] F)
    {s : Set D} {f : D → E} {n : WithTop ℕ∞} {q : D → FormalMultilinearSeries 𝕜 D F}
    (hq : HasFTaylorSeriesUpToOn n (i ∘ f) q s)
    (hQ : ∀ m : ℕ, m ≤ n → ∀ x ∈ s, ∀ v, q x m v ∈ i.toLinearMap.range) :
    ∃ p : D → FormalMultilinearSeries 𝕜 D E, HasFTaylorSeriesUpToOn n f p s := by
  classical
  -- Postcomposition by an isometry is itself isometric, and hence is an embedding.
  let J (m : ℕ) : (D [×m]→L[𝕜] E) →ₗᵢ[𝕜] (D [×m]→L[𝕜] F) :=
    { toLinearMap := (ContinuousLinearMap.compContinuousMultilinearMapL
        𝕜 (fun _ : Fin m ↦ D) E F i.toContinuousLinearMap).toLinearMap
      norm_map' := i.norm_compContinuousMultilinearMap }
  let p : D → FormalMultilinearSeries 𝕜 D E := fun x m ↦
    if h : (m : WithTop ℕ∞) ≤ n ∧ x ∈ s then
      i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((q x m).codRestrict i.toLinearMap.range (hQ m h.1 x h.2))
    else 0
  have hJp (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n) :
      EqOn (J m ∘ (p · m)) (q · m) s := by
    intro x hx
    ext v
    -- Evaluation of postcomposition applies the isometry to the evaluated coefficient.
    change i (p x m v) = q x m v
    have h : (m : WithTop ℕ∞) ≤ n ∧ x ∈ s := ⟨hm, hx⟩
    simp only [p, dite_eq_left h, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply]
    exact congrArg Subtype.val (i.equivRange.apply_symm_apply ⟨q x m v, hQ m hm x hx v⟩)
  have hc (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n) : ContinuousOn (p · m) s :=
    (J m).isEmbedding.isInducing.continuousOn_iff.2 ((hq.cont m hm).congr (hJp m hm))
  refine ⟨p, ⟨?_, ?_, hc⟩⟩
  · intro x hx
    apply i.injective
    rw [ContinuousMultilinearMap.curry0_apply]
    -- At order zero the same postcomposition can be read before evaluating the empty tuple.
    change (J 0 (p x 0)) 0 = (i ∘ f) x
    calc
      _ = q x 0 0 := DFunLike.congr_fun (hJp 0 (by simp) hx) 0
      _ = _ := by rw [← ContinuousMultilinearMap.curry0_apply, hq.zero_eq x hx]
  · intro m hm x hx
    have hs : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n := ENat.add_one_natCast_le_withTop_of_lt hm
    have hd : (J m).toContinuousLinearMap.comp (p x (m + 1)).curryLeft =
        (q x (m + 1)).curryLeft := by
      ext v w
      exact DFunLike.congr_fun (hJp (m + 1) hs hx) (Fin.cons v w)
    exact HasFDerivWithinAt.of_comp_of_isEmbedding (t := Set.univ)
      (by rw [nhdsWithin_univ]; exact hc m (le_of_lt hm) x hx)
      (J m).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt (J m).isEmbedding
      (by simpa only [hd] using hq.fderivWithin m hm x hx)
      (eventually_mem_nhdsWithin.mono fun _ hy ↦ hJp m (le_of_lt hm) hy) hx

/-- A Taylor derivative series of `i ∘ f` lifts through the linear isometry `i` when its
coefficients of orders `m ≤ n` lie in the range of `i`. No closed-range assumption is needed. -/
theorem LinearIsometry.exists_hasFTaylorSeriesUpTo_of_comp (i : E →ₗᵢ[𝕜] F)
    {f : D → E} {n : WithTop ℕ∞} {q : D → FormalMultilinearSeries 𝕜 D F}
    (hq : HasFTaylorSeriesUpTo n (i ∘ f) q)
    (hQ : ∀ m : ℕ, m ≤ n → ∀ x v, q x m v ∈ i.toLinearMap.range) :
    ∃ p : D → FormalMultilinearSeries 𝕜 D E, HasFTaylorSeriesUpTo n f p := by
  obtain ⟨p, hp⟩ := i.exists_hasFTaylorSeriesUpToOn_of_comp
    (hasFTaylorSeriesUpToOn_univ_iff.2 hq) (fun m hm x _ v ↦ hQ m hm x v)
  exact ⟨p, hasFTaylorSeriesUpToOn_univ_iff.1 hp⟩

section ClosedCoverOperations

open scoped BigOperators

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Matching values and one common Taylor series glue across two closed sets at every allowed
Taylor order. -/
theorem _root_.HasFTaylorSeriesUpToOn.union_of_isClosed {k : ℕ∞ω} {f : E → F}
    {p : E → FormalMultilinearSeries 𝕜 E F} {s t : Set E}
    (hfs : HasFTaylorSeriesUpToOn k f p s)
    (hft : HasFTaylorSeriesUpToOn k f p t)
    (hs : IsClosed s) (ht : IsClosed t) :
    HasFTaylorSeriesUpToOn k f p (s ∪ t) := by
  classical
  constructor
  · intro x hx
    exact hx.elim (hfs.zero_eq x) (hft.zero_eq x)
  · intro m hm x _
    apply HasFDerivWithinAt.union
    · by_cases hx : x ∈ s
      · exact hfs.fderivWithin m hm x hx
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq])
    · by_cases hx : x ∈ t
      · exact hft.fderivWithin m hm x hx
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [ht.closure_eq])
  · intro m hm
    exact (hfs.cont m hm).union_of_isClosed (hft.cont m hm) hs ht

/-- A finite sum of functions with Taylor series has the finite sum series on the same set. -/
theorem _root_.HasFTaylorSeriesUpToOn.sum {k : ℕ∞ω} {ι : Type*} {u : Finset ι}
    {f : ι → E → F} {p : ι → E → FormalMultilinearSeries 𝕜 E F} {s : Set E}
    (hf : ∀ i ∈ u, HasFTaylorSeriesUpToOn k (f i) (p i) s) :
    HasFTaylorSeriesUpToOn k (fun x ↦ ∑ i ∈ u, f i x)
      (fun x m ↦ ∑ i ∈ u, p i x m) s := by
  constructor
  · intro x hx
    simp only [ContinuousMultilinearMap.curry0_apply, sum_apply]
    exact Finset.sum_congr rfl (fun i hi ↦ (hf i hi).zero_eq x hx)
  · intro m hm x hx
    have hder : HasFDerivWithinAt (fun y ↦ ∑ i ∈ u, p i y m)
        (∑ i ∈ u, (p i x m.succ).curryLeft) s x :=
      HasFDerivWithinAt.fun_sum (fun i hi ↦ (hf i hi).fderivWithin m hm x hx)
    apply hder.congr_fderiv
    ext v w
    simp only [ContinuousMultilinearMap.curryLeft_apply, sum_apply]
  · intro m hm
    exact continuousOn_finsetSum u (fun i hi ↦ (hf i hi).cont m hm)

/-- Constant scalar multiplication scales every term of a within-set Taylor series. -/
theorem _root_.HasFTaylorSeriesUpToOn.const_smul {k : ℕ∞ω} {f : E → F}
    {p : E → FormalMultilinearSeries 𝕜 E F} {s : Set E}
    (hf : HasFTaylorSeriesUpToOn k f p s) (c : 𝕜) :
    HasFTaylorSeriesUpToOn k (fun x ↦ c • f x) (fun x m ↦ c • p x m) s := by
  exact (hf.continuousLinearMap_comp (c • ContinuousLinearMap.id 𝕜 F)).congr_series
    (fun m _ x _ ↦ by ext; simp)

/-- Taylor series on two closed sets whose coefficients through order `k` agree on the intersection
glue to a Taylor series of the piecewise function on the union. -/
theorem _root_.HasFTaylorSeriesUpToOn.piecewise {k : ℕ∞ω} {f g : E → F}
    {p q : E → FormalMultilinearSeries 𝕜 E F} {s t : Set E}
    [DecidablePred (· ∈ s)]
    (hf : HasFTaylorSeriesUpToOn k f p s) (hg : HasFTaylorSeriesUpToOn k g q t)
    (hs : IsClosed s) (ht : IsClosed t)
    (hmatch : ∀ x ∈ s ∩ t, ∀ m : ℕ, m ≤ k → p x m = q x m) :
    HasFTaylorSeriesUpToOn k (s.piecewise f g) (s.piecewise p q) (s ∪ t) := by
  refine .union_of_isClosed ?_ ?_ hs ht
  · exact (hf.congr fun x hx ↦ by simp [hx]).congr_series fun m _ x hx ↦ by simp [hx]
  · refine (hg.congr fun x hx ↦ ?_).congr_series fun m hm x hx ↦ ?_
    · by_cases hxs : x ∈ s
      · rw [piecewise_eq_of_mem s f g hxs, ← hf.zero_eq x hxs, ← hg.zero_eq x hx,
          hmatch x ⟨hxs, hx⟩ 0 (by simp)]
      · simp [hxs]
    · by_cases hxs : x ∈ s
      · simpa only [piecewise_eq_of_mem s p q hxs] using (hmatch x ⟨hxs, hx⟩ m hm).symm
      · simp [hxs]

/-- Piecewise functions on two closed sets covering the space are Cᵏ when all boundary Taylor
terms through order k agree. -/
theorem _root_.HasFTaylorSeriesUpToOn.contDiff_piecewise {k : ℕ∞} {f g : E → F}
    {p q : E → FormalMultilinearSeries 𝕜 E F} {s t : Set E}
    [DecidablePred (· ∈ s)]
    (hf : HasFTaylorSeriesUpToOn k f p s) (hg : HasFTaylorSeriesUpToOn k g q t)
    (hs : IsClosed s) (ht : IsClosed t) (hcover : s ∪ t = univ)
    (hmatch : ∀ x ∈ s ∩ t, ∀ m : ℕ, m ≤ k → p x m = q x m) :
    ContDiff 𝕜 k (s.piecewise f g) := by
  have hglobal := hf.piecewise hg hs ht fun x hx m hm ↦ hmatch x hx m (by exact_mod_cast hm)
  rw [hcover] at hglobal
  exact contDiffOn_univ.mp hglobal.contDiffOn

end ClosedCoverOperations

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Unfold `ftaylorSeries` at a given order `n` to `iteratedFDeriv`. -/
theorem ftaylorSeries_apply (f : E → F) (x : E) (n : ℕ) :
    ftaylorSeries 𝕜 f x n = iteratedFDeriv 𝕜 n f x :=
  (rfl)

/-- The formal Taylor series of the identity map at `x` is `FormalMultilinearSeries.id 𝕜 E x`. -/
@[simp]
theorem ftaylorSeries_id (x : E) :
    ftaylorSeries 𝕜 (_root_.id : E → E) x = FormalMultilinearSeries.id 𝕜 E x := by
  funext m
  match m with
  | 0 =>
    ext v
    simp [ftaylorSeries_apply]
  | 1 =>
    ext v
    simp [ftaylorSeries_apply]
  | m + 2 =>
    rw [ftaylorSeries_apply, FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (by omega),
      ← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
    have h : fderiv 𝕜 (_root_.id : E → E) = fun _ ↦ ContinuousLinearMap.id 𝕜 E :=
      funext fun _ ↦ fderiv_id
    rw [h, iteratedFDeriv_succ_const]
    simp

/-- The iterated derivative of order `m` of the derivative `fderiv 𝕜 g` is the iterated derivative
of order `m + 1` of `g`, curried on the right. This is `iteratedFDeriv_succ_eq_comp_right` solved
for the iterated derivative of `fderiv 𝕜 g`; `norm_iteratedFDeriv_fderiv` is its norm form. -/
theorem iteratedFDeriv_fderiv (g : E → F) (m : ℕ) (x : E) :
    iteratedFDeriv 𝕜 m (fderiv 𝕜 g) x =
      continuousMultilinearCurryRightEquiv' 𝕜 m E F (iteratedFDeriv 𝕜 (m + 1) g x) := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

end TauCeti
