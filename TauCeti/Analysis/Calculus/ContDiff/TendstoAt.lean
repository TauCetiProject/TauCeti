/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# `C^n` convergence of families of maps

A family `f i` of maps converges to `f₀` in `C^n` near `x₀`, along a filter `l` on the
indices, when every derivative of order at most `n` converges *continuously*: `D^k f i x` tends
to `D^k f₀ x₀` as `i → l` and `x → x₀` jointly (`TauCeti.TendstoContDiffAt`). On an open set
on which the derivatives of the limit are continuous, continuous convergence at every point is
the same as locally uniform convergence of each derivative of order at most `n`
(`TauCeti.tendstoContDiffAt_iff_tendstoLocallyUniformlyOn`), which in finite dimensions is
uniform convergence on compact sets: this is the usual meaning of "`f i → f₀` in `C^n`".

The continuous form composes well. Through the Faà di Bruno formula, `C^n` convergence is
preserved by composition of two converging families (`TauCeti.TendstoContDiffAt.comp`), and it
holds componentwise for pairs (`TauCeti.TendstoContDiffAt.prodMk`). In locally uniform form,
composing with a fixed `C^n` map preserves `C^n` convergence on open sets
(`TauCeti.tendstoLocallyUniformlyOn_iteratedFDeriv_comp`).

## Main declarations

* `TauCeti.TendstoContDiffAt`: continuous convergence of all derivatives of order at most `n`,
  characterized by `TauCeti.tendstoContDiffAt_iff`; at `n = ∞`, by
  `TauCeti.tendstoContDiffAt_infty`.
* `TauCeti.TendstoContDiffAt.tendsto`, `TauCeti.TendstoContDiffAt.tendsto_fderiv`: convergence
  of the values and of the first derivatives; `TauCeti.TendstoContDiffAt.tendsto_apply`:
  convergence of the values at the base point.
* `TauCeti.TendstoContDiffAt.fderiv_right`: `C^n` convergence of a family gives `C^m`
  convergence of its first derivatives for `m + 1 ≤ n`.
* `ContDiffAt.tendstoContDiffAt_const`: a constant family converges to its value.
* `TauCeti.TendstoContDiffAt.comp`, `TauCeti.TendstoContDiffAt.prodMk`: stability under
  composition and pairing; `TauCeti.TendstoContDiffAt.comp_of_contDiffOn` and
  `TauCeti.TendstoContDiffAt.prodMk_of_contDiffOn` take the regularity side conditions from
  `C^n` regularity on open sets.
* `TauCeti.TendstoContDiffAt.comp_tendsto`: reindexing along a convergent parameter map.
* `TauCeti.tendstoLocallyUniformlyOn_iteratedFDeriv_comp`: composing a family converging in `C^n`
  on an open set with a fixed `C^n` map.
* `TauCeti.TendstoContDiffAt.comp_prodMk_of_contDiffOn`: precomposing a converging family with a
  fixed map and postcomposing with a fixed `C^n` map of the point and the value.
* `TauCeti.tendstoContDiffAt_iff_tendstoLocallyUniformlyOn`: the comparison with locally uniform
  convergence of the derivatives.
* `TauCeti.eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le`: `C¹` convergence on an
  open set, read through a fixed `C¹` map, is uniform on compact sets.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {ι : Type*} {l : Filter ι} {n m : ℕ∞}

variable (𝕜) in
/-- **`C^n` convergence of a family of maps at a point.** For `n : ℕ∞`, `f i → f₀` in `C^n` at
`x₀` along `l` when, for every finite order `k ≤ n` (every `k` when `n = ∞`), the derivative
`D^k f i x` tends to `D^k f₀ x₀` as `i → l` and `x → x₀` jointly. Holding at every point of an
open set on which the derivatives of `f₀` of order at most `n` are continuous, this is locally
uniform convergence of the derivatives of order at most `n` there
(`TauCeti.tendstoContDiffAt_iff_tendstoLocallyUniformlyOn`). -/
def TendstoContDiffAt (n : ℕ∞) (f : ι → E → F) (f₀ : E → F) (l : Filter ι) (x₀ : E) :
    Prop :=
  ∀ k : ℕ, (k : ℕ∞) ≤ n →
    Tendsto (fun p : ι × E ↦ iteratedFDeriv 𝕜 k (f p.1) p.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (iteratedFDeriv 𝕜 k f₀ x₀))

namespace TendstoContDiffAt

variable {f : ι → E → F} {f₀ : E → F} {x₀ : E}

/-- Unfolding `TendstoContDiffAt`: every derivative of order at most `n` converges continuously. -/
theorem _root_.TauCeti.tendstoContDiffAt_iff :
    TendstoContDiffAt 𝕜 n f f₀ l x₀ ↔ ∀ k : ℕ, (k : ℕ∞) ≤ n → Tendsto
      (fun p : ι × E ↦ iteratedFDeriv 𝕜 k (f p.1) p.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (iteratedFDeriv 𝕜 k f₀ x₀)) :=
  Iff.rfl

/-- The derivatives of order `k ≤ n` converge continuously. -/
theorem tendsto_iteratedFDeriv (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) {k : ℕ}
    (hk : (k : ℕ∞) ≤ n) : Tendsto (fun p : ι × E ↦ iteratedFDeriv 𝕜 k (f p.1) p.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (iteratedFDeriv 𝕜 k f₀ x₀)) :=
  h k hk

/-- `C^n` convergence implies `C^m` convergence for `m ≤ n`. -/
theorem of_le (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hmn : m ≤ n) :
    TendstoContDiffAt 𝕜 m f f₀ l x₀ :=
  fun k hk ↦ h k (hk.trans hmn)

/-- `C^n` convergence depends only on the members of the family eventually along `l`. -/
theorem congr (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) {g : ι → E → F}
    (hfg : ∀ᶠ i in l, f i = g i) : TendstoContDiffAt 𝕜 n g f₀ l x₀ := by
  refine fun k hk ↦ (h k hk).congr' ?_
  filter_upwards [tendsto_fst.eventually hfg] with p hp
  rw [hp]

/-- `C^n` convergence is preserved by any convergent change of parameter. -/
theorem comp_tendsto {κ : Type*} {σ : κ → ι} {l' : Filter κ}
    (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hσ : Tendsto σ l' l) :
    TendstoContDiffAt 𝕜 n (f ∘ σ) f₀ l' x₀ :=
  tendstoContDiffAt_iff.2 fun _ hk ↦ (h.tendsto_iteratedFDeriv hk).comp (hσ.prodMap tendsto_id)

/-- `C^n` convergence at `x₀` depends only on the members of the family, eventually along `l`,
and on the limit, on a fixed neighbourhood of `x₀`. -/
theorem congr_of_eqOn (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) {g : ι → E → F} {g₀ : E → F}
    {s : Set E} (hs : s ∈ 𝓝 x₀) (hfg : ∀ᶠ i in l, EqOn (f i) (g i) s) (hfg₀ : EqOn f₀ g₀ s) :
    TendstoContDiffAt 𝕜 n g g₀ l x₀ := by
  intro k hk
  rw [← ((eventuallyEq_of_mem hs hfg₀).iteratedFDeriv 𝕜 k).eq_of_nhds]
  refine (h k hk).congr' ?_
  filter_upwards [tendsto_fst.eventually hfg,
    tendsto_snd.eventually (eventually_mem_nhds_iff.2 hs)] with p hp hps
  exact ((eventuallyEq_of_mem hps hp).iteratedFDeriv 𝕜 k).eq_of_nhds

/-- `C^n` convergence at `x₀` depends only on the family eventually along `l ×ˢ 𝓝 x₀` and on the
limit near `x₀`. -/
theorem congr_of_eventuallyEq (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) {g : ι → E → F}
    {g₀ : E → F} (hfg : (fun p : ι × E ↦ f p.1 p.2) =ᶠ[l ×ˢ 𝓝 x₀] fun p ↦ g p.1 p.2)
    (hfg₀ : f₀ =ᶠ[𝓝 x₀] g₀) : TendstoContDiffAt 𝕜 n g g₀ l x₀ := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hfg
  refine h.congr_of_eqOn (inter_mem hB hfg₀) ?_ fun x hx ↦ hx.2
  filter_upwards [hA] with i hi x hx using hAB (mk_mem_prod hi hx.1)

/-- The values converge continuously. -/
theorem tendsto (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) :
    Tendsto (fun p : ι × E ↦ f p.1 p.2) (l ×ˢ 𝓝 x₀) (𝓝 (f₀ x₀)) := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryFin0 𝕜 E F).continuous.tendsto _).comp (h 0 zero_le)

/-- The values at `x₀` converge. -/
theorem tendsto_apply (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) :
    Tendsto (fun i ↦ f i x₀) l (𝓝 (f₀ x₀)) :=
  h.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

/-- `C^0` convergence is continuous convergence of the values. -/
theorem _root_.TauCeti.tendstoContDiffAt_zero_iff :
    TendstoContDiffAt 𝕜 0 f f₀ l x₀ ↔
      Tendsto (fun p : ι × E ↦ f p.1 p.2) (l ×ˢ 𝓝 x₀) (𝓝 (f₀ x₀)) := by
  refine ⟨tendsto, fun h k hk ↦ ?_⟩
  obtain rfl : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hk
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
    ((continuousMultilinearCurryFin0 𝕜 E F).symm.continuous.tendsto _).comp h

/-- `C^∞` convergence is `C^n` convergence for every finite `n`. -/
theorem _root_.TauCeti.tendstoContDiffAt_infty :
    TendstoContDiffAt 𝕜 ⊤ f f₀ l x₀ ↔ ∀ n : ℕ, TendstoContDiffAt 𝕜 n f f₀ l x₀ :=
  ⟨fun h _ ↦ h.of_le le_top, fun h k _ ↦ h k k le_rfl⟩

/-- For `1 ≤ n`, the first derivatives converge continuously. -/
theorem tendsto_fderiv (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hn : 1 ≤ n) :
    Tendsto (fun p : ι × E ↦ fderiv 𝕜 (f p.1) p.2) (l ×ˢ 𝓝 x₀) (𝓝 (fderiv 𝕜 f₀ x₀)) := by
  simpa only [Function.comp_def, continuousMultilinearCurryFin1_iteratedFDeriv_one] using
    ((continuousMultilinearCurryFin1 𝕜 E F).continuous.tendsto _).comp (h 1 (by exact_mod_cast hn))

/-- `C^n` convergence of a family gives `C^m` convergence of the family of first derivatives
whenever `m + 1 ≤ n`. -/
theorem fderiv_right (h : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hmn : m + 1 ≤ n) :
    TendstoContDiffAt 𝕜 m (fun i ↦ _root_.fderiv 𝕜 (f i)) (_root_.fderiv 𝕜 f₀) l x₀ := by
  rw [tendstoContDiffAt_iff]
  intro j hj
  let L := continuousMultilinearCurryRightEquiv' 𝕜 j E F
  have hL (g : E → F) (y : E) :
      L (iteratedFDeriv 𝕜 (j + 1) g y) = iteratedFDeriv 𝕜 j (_root_.fderiv 𝕜 g) y := by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, L,
      LinearIsometryEquiv.apply_symm_apply]
  have hle : ((j + 1 : ℕ) : ℕ∞) ≤ n := by
    push_cast
    exact (add_le_add_left hj 1).trans hmn
  simpa only [Function.comp_def, hL] using
    (L.continuous.tendsto _).comp (h.tendsto_iteratedFDeriv hle)

end TendstoContDiffAt

/-- **A constant family converges in `C^n`** at every point where it is `C^n`. -/
theorem _root_.ContDiffAt.tendstoContDiffAt_const {f₀ : E → F} {x₀ : E}
    (hf : ContDiffAt 𝕜 n f₀ x₀) :
    TendstoContDiffAt 𝕜 n (fun _ : ι ↦ f₀) f₀ l x₀ :=
  fun k hk ↦ ((hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).tendsto).comp tendsto_snd

/-- **`C^n` convergence is preserved by composition.** If `g i → g₀` in `C^n` at `f₀ x₀` and
`f i → f₀` in `C^n` at `x₀`, all of them `C^n` near the relevant points, then
`g i ∘ f i → g₀ ∘ f₀` in `C^n` at `x₀`. This is the Faà di Bruno formula: the `k`-th derivative
of a composite is a fixed continuous expression in the derivatives of order at most `k`. -/
theorem TendstoContDiffAt.comp {g : ι → F → G} {g₀ : F → G} {f : ι → E → F} {f₀ : E → F}
    {x₀ : E} (hg : TendstoContDiffAt 𝕜 n g g₀ l (f₀ x₀)) (hf : TendstoContDiffAt 𝕜 n f f₀ l x₀)
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x₀, ContDiffAt 𝕜 n (g p.1) (f p.1 p.2))
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x₀, ContDiffAt 𝕜 n (f p.1) p.2)
    (hg₀ : ContDiffAt 𝕜 n g₀ (f₀ x₀)) (hf₀ : ContDiffAt 𝕜 n f₀ x₀) :
    TendstoContDiffAt 𝕜 n (fun i ↦ g i ∘ f i) (g₀ ∘ f₀) l x₀ := by
  intro k hk
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  have hlim : Tendsto (fun p : ι × E ↦ (p.1, f p.1 p.2)) (l ×ˢ 𝓝 x₀) (l ×ˢ 𝓝 (f₀ x₀)) :=
    tendsto_fst.prodMk hf.tendsto
  rw [iteratedFDeriv_comp hg₀ hf₀ hk']
  refine (Filter.Tendsto.taylorComp (m := k)
    (q := fun p : ι × E ↦ ftaylorSeries 𝕜 (g p.1) (f p.1 p.2))
    (p := fun p : ι × E ↦ ftaylorSeries 𝕜 (f p.1) p.2)
    (fun j hj ↦ (hg j ((Nat.cast_le.2 hj).trans hk)).comp hlim)
    (fun j _ hj ↦ hf j ((Nat.cast_le.2 hj).trans hk))).congr' ?_
  filter_upwards [hgd, hfd] with p hgp hfp
  exact (iteratedFDeriv_comp hgp hfp hk').symm

/-- **`C^n` convergence is preserved by composition on open windows.** This is
`TauCeti.TendstoContDiffAt.comp` with its regularity side conditions supplied by `C^n`
regularity on open sets `S` and `T`; the limit and eventually every member of the inner family
must map `S` into `T`. -/
theorem TendstoContDiffAt.comp_of_contDiffOn {S : Set E} {T : Set F} (hS : IsOpen S)
    (hT : IsOpen T) {f : ι → E → F} {g : ι → F → G} {f₀ : E → F} {g₀ : F → G} {x₀ : E}
    (hx : x₀ ∈ S) (hf₀ : ContDiffOn 𝕜 n f₀ S) (hg₀ : ContDiffOn 𝕜 n g₀ T) (hM : MapsTo f₀ S T)
    (hfg : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) S ∧ ContDiffOn 𝕜 n (g i) T ∧ MapsTo (f i) S T)
    (hf : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hg : TendstoContDiffAt 𝕜 n g g₀ l (f₀ x₀)) :
    TendstoContDiffAt 𝕜 n (fun i ↦ g i ∘ f i) (g₀ ∘ f₀) l x₀ := by
  have hE : ∀ᶠ p : ι × E in l ×ˢ 𝓝 x₀,
      ContDiffAt 𝕜 n (g p.1) (f p.1 p.2) ∧ ContDiffAt 𝕜 n (f p.1) p.2 := by
    filter_upwards [tendsto_fst.eventually hfg, tendsto_snd.eventually (hS.mem_nhds hx)]
      with p hp hy
    exact ⟨(hp.2.1 _ (hp.2.2 hy)).contDiffAt (hT.mem_nhds (hp.2.2 hy)),
      (hp.1 _ hy).contDiffAt (hS.mem_nhds hy)⟩
  exact hg.comp hf (hE.mono fun _ h ↦ h.1) (hE.mono fun _ h ↦ h.2)
    ((hg₀ _ (hM hx)).contDiffAt (hT.mem_nhds (hM hx)))
    ((hf₀ _ hx).contDiffAt (hS.mem_nhds hx))

/-- **`C^n` convergence of pairs.** Two families converging in `C^n` at `x₀` give a converging
family of pairs. -/
theorem TendstoContDiffAt.prodMk {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    {x₀ : E} (hf : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hg : TendstoContDiffAt 𝕜 n g g₀ l x₀)
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x₀, ContDiffAt 𝕜 n (f p.1) p.2)
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x₀, ContDiffAt 𝕜 n (g p.1) p.2)
    (hf₀ : ContDiffAt 𝕜 n f₀ x₀) (hg₀ : ContDiffAt 𝕜 n g₀ x₀) :
    TendstoContDiffAt 𝕜 n (fun i x ↦ (f i x, g i x)) (fun x ↦ (f₀ x, g₀ x)) l x₀ := by
  intro k hk
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  rw [iteratedFDeriv_prodMk hf₀ hg₀ hk']
  refine ((ContinuousMultilinearMap.prodL 𝕜 (fun _ : Fin k ↦ E) F G).continuous.tendsto _ |>.comp
    ((hf k hk).prodMk_nhds (hg k hk))).congr' ?_
  filter_upwards [hfd, hgd] with p hfp hgp
  exact (iteratedFDeriv_prodMk hfp hgp hk').symm

/-- **`C^n` convergence of pairs on an open window.** This is `TauCeti.TendstoContDiffAt.prodMk`
with its regularity side conditions supplied by `C^n` regularity on an open set `S`. -/
theorem TendstoContDiffAt.prodMk_of_contDiffOn {S : Set E} (hS : IsOpen S)
    {f : ι → E → F} {g : ι → E → G} {f₀ : E → F} {g₀ : E → G} {x₀ : E} (hx : x₀ ∈ S)
    (hf₀ : ContDiffOn 𝕜 n f₀ S) (hg₀ : ContDiffOn 𝕜 n g₀ S)
    (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) S) (hg : ∀ᶠ i in l, ContDiffOn 𝕜 n (g i) S)
    (hfJ : TendstoContDiffAt 𝕜 n f f₀ l x₀) (hgJ : TendstoContDiffAt 𝕜 n g g₀ l x₀) :
    TendstoContDiffAt 𝕜 n (fun i y ↦ (f i y, g i y)) (fun y ↦ (f₀ y, g₀ y)) l x₀ := by
  have hSx : ∀ᶠ q : ι × E in l ×ˢ 𝓝 x₀, q.2 ∈ S := tendsto_snd.eventually (hS.mem_nhds hx)
  exact hfJ.prodMk hgJ
    ((hSx.and (tendsto_fst.eventually hf)).mono fun q h ↦ (h.2 _ h.1).contDiffAt (hS.mem_nhds h.1))
    ((hSx.and (tendsto_fst.eventually hg)).mono fun q h ↦ (h.2 _ h.1).contDiffAt (hS.mem_nhds h.1))
    ((hf₀ _ hx).contDiffAt (hS.mem_nhds hx)) ((hg₀ _ hx).contDiffAt (hS.mem_nhds hx))

/-- **`C^n` convergence on an open set is locally uniform convergence of the derivatives.** If
the derivatives of order at most `n` of `f₀` are continuous on an open set `s`, then `f i → f₀`
in `C^n` at every point of `s` exactly when each of these derivatives of `f i` converges locally
uniformly on `s` to that of `f₀`. -/
theorem tendstoContDiffAt_iff_tendstoLocallyUniformlyOn {f : ι → E → F} {f₀ : E → F} {s : Set E}
    (hs : IsOpen s) (hf₀ : ∀ k : ℕ, (k : ℕ∞) ≤ n → ContinuousOn (iteratedFDeriv 𝕜 k f₀) s) :
    (∀ x ∈ s, TendstoContDiffAt 𝕜 n f f₀ l x) ↔
      ∀ k : ℕ, (k : ℕ∞) ≤ n → TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 k (f i))
        (iteratedFDeriv 𝕜 k f₀) l s := by
  refine ⟨fun h k hk ↦ ?_, fun h x hx k hk ↦ ?_⟩
  · exact (hs.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn (hf₀ k hk)).2
      fun x hx ↦ h x hx k hk
  · exact (hs.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn (hf₀ k hk)).1
      (h k hk) x hx

/-- **Composing a `C^n`-convergent family with a fixed map.** Let `f i → f₀` in `C^n` on an open
set `s`, in the sense that each derivative of order at most `n` converges locally uniformly on `s`,
with `f₀` and eventually every `f i` of class `C^n` on `s`. If `g` is `C^n` on an open set `t` and
maps `t` into `s`, then `f i ∘ g → f₀ ∘ g` in `C^n` on `t`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_comp {f : ι → F → G} {f₀ : F → G} {g : E → F}
    {s : Set F} {t : Set E} (hs : IsOpen s) (ht : IsOpen t) (hgst : MapsTo g t s)
    (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) s) (hf₀ : ContDiffOn 𝕜 n f₀ s) (hg : ContDiffOn 𝕜 n g t)
    (hconv : ∀ k : ℕ, (k : ℕ∞) ≤ n → TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 k (f i))
      (iteratedFDeriv 𝕜 k f₀) l s) (k : ℕ) (hk : (k : ℕ∞) ≤ n) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 k (f i ∘ g))
      (iteratedFDeriv 𝕜 k (f₀ ∘ g)) l t := by
  have hconv' := (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hs
    fun k hk ↦ ContinuousOn.continuousOn_iteratedFDeriv hf₀ hs (by exact_mod_cast hk)).2 hconv
  refine (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn ht fun k hk ↦
    ContinuousOn.continuousOn_iteratedFDeriv (hf₀.comp hg hgst) ht (by exact_mod_cast hk)).1
    (fun x hx ↦ ?_) k hk
  have hnx : ∀ᶠ y in 𝓝 x, y ∈ t := ht.mem_nhds hx
  refine (hconv' (g x) (hgst hx)).comp (hg.contDiffAt (ht.mem_nhds hx)).tendstoContDiffAt_const
    ?_ ?_ (hf₀.contDiffAt (hs.mem_nhds (hgst hx))) (hg.contDiffAt (ht.mem_nhds hx))
  · filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually hnx] with p hp hpt
    exact hp.contDiffAt (hs.mem_nhds (hgst hpt))
  · filter_upwards [tendsto_snd.eventually hnx] with p hpt using hg.contDiffAt (ht.mem_nhds hpt)

/-- **Composing a `C^n`-convergent family with fixed smooth maps.** Precompose a converging family
by a fixed map `r`, then apply a fixed `C^n` map `g` to the original point and the family value.
The precomposition only needs to be `C^n` on an open domain `S` that it maps into the open set `T`
where the family is `C^n`. This gives joint derivative convergence for charts rebuilt from a
converging family through fixed smooth coordinate changes. -/
theorem TendstoContDiffAt.comp_prodMk_of_contDiffOn {W : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] {f : ι → F → G} {f₀ : F → G} {S : Set E} {T : Set F} {x : E}
    {r : E → F} {g : E × G → W} (h : TendstoContDiffAt 𝕜 n f f₀ l (r x))
    (hS : IsOpen S) (hT : IsOpen T) (hx : x ∈ S)
    (hr : ContDiffOn 𝕜 n r S) (hg : ContDiff 𝕜 n g) (hrT : MapsTo r S T)
    (h₀ : ContDiffOn 𝕜 n f₀ T) (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) T) :
    TendstoContDiffAt 𝕜 n (fun i y ↦ g (y, f i (r y))) (fun y ↦ g (y, f₀ (r y))) l x := by
  have hSx : ∀ᶠ q : ι × E in l ×ˢ 𝓝 x, q.2 ∈ S := tendsto_snd.eventually (hS.mem_nhds hx)
  have hfd : ∀ᶠ q : ι × E in l ×ˢ 𝓝 x, ContDiffAt 𝕜 n (f q.1) (r q.2) := by
    filter_upwards [tendsto_fst.eventually hf, hSx] with q hq hy
    exact hq.contDiffAt (hT.mem_nhds (hrT hy))
  have hrq := hSx.mono fun _ hq ↦ hr.contDiffAt (hS.mem_nhds hq)
  have hrx := hr.contDiffAt (hS.mem_nhds hx)
  have h₀x := h₀.contDiffAt (hT.mem_nhds (hrT hx))
  have hfx : TendstoContDiffAt 𝕜 n (fun i ↦ f i ∘ r) (f₀ ∘ r) l x :=
    h.comp hrx.tendstoContDiffAt_const hfd hrq h₀x hrx
  have hcomp : ∀ᶠ q : ι × E in l ×ˢ 𝓝 x, ContDiffAt 𝕜 n (f q.1 ∘ r) q.2 := by
    filter_upwards [hfd, hrq] with q hqF hqR using hqF.comp q.2 hqR
  have hPair := (contDiffAt_id (𝕜 := 𝕜) (n := n) (x := x)).tendstoContDiffAt_const.prodMk
    hfx (Eventually.of_forall fun _ ↦ contDiffAt_id) hcomp contDiffAt_id (h₀x.comp x hrx)
  exact hg.contDiffAt.tendstoContDiffAt_const.comp hPair
    (Eventually.of_forall fun _ ↦ hg.contDiffAt)
    (hcomp.mono fun _ hq ↦ contDiffAt_id.prodMk hq) hg.contDiffAt
    (contDiffAt_id.prodMk (h₀x.comp x hrx))

/-- Precomposing with a fixed `C^n` map into an open set preserves locally uniform convergence
of the derivatives through order `n`. -/
theorem tendstoLocallyUniformly_iteratedFDeriv_comp
    {s : Set F} (hs : IsOpen s) {f : ι → F → G} {f₀ : F → G} {g : E → F}
    (hf : ∀ i, ContDiffOn 𝕜 n (f i) s) (hf₀ : ContDiffOn 𝕜 n f₀ s)
    (hg : ContDiff 𝕜 n g) (hgs : MapsTo g univ s)
    (hconv : ∀ k : ℕ, (k : ℕ∞) ≤ n → TendstoLocallyUniformlyOn
      (fun i ↦ iteratedFDeriv 𝕜 k (f i)) (iteratedFDeriv 𝕜 k f₀) l s) :
    ∀ k : ℕ, (k : ℕ∞) ≤ n → TendstoLocallyUniformly
      (fun i ↦ iteratedFDeriv 𝕜 k (f i ∘ g)) (iteratedFDeriv 𝕜 k (f₀ ∘ g)) l := fun k hk ↦
  tendstoLocallyUniformlyOn_univ.1
    (tendstoLocallyUniformlyOn_iteratedFDeriv_comp hs isOpen_univ hgs
      (Eventually.of_forall hf) hf₀ hg.contDiffOn hconv k hk)

/-- **`C¹` convergence read through a fixed map, uniformly on a compact set.** If `f i → f₀` in
`C¹` locally uniformly on an open set `s`, with `f₀` and every `f i` of class `C¹` on `s`, and `g`
is a `C¹` map sending a compact set `K` into `s`, then `f i ∘ g → f₀ ∘ g` in `C¹` uniformly on `K`:
for every `ε > 0`, eventually `‖f i (g x) - f₀ (g x)‖ + ‖D(f i ∘ g)(x) - D(f₀ ∘ g)(x)‖ ≤ ε` for
all `x ∈ K`. -/
theorem eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le {f : ι → F → G}
    {f₀ : F → G} {g : E → F} {s : Set F} (hs : IsOpen s) (hf : ∀ i, ContDiffOn 𝕜 1 (f i) s)
    (hf₀ : ContDiffOn 𝕜 1 f₀ s) (hg : ContDiff 𝕜 1 g)
    (hff₀ : TendstoLocallyUniformlyOn f f₀ l s)
    (hdff₀ : TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (f i)) (fderiv 𝕜 f₀) l s)
    {K : Set E} (hK : IsCompact K) (hKs : MapsTo g K s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K,
      ‖(f i ∘ g) x - (f₀ ∘ g) x‖ + ‖fderiv 𝕜 (f i ∘ g) x - fderiv 𝕜 (f₀ ∘ g) x‖ ≤ ε := by
  have hgK : IsCompact (g '' K) := hK.image hg.continuous
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  set M' := max M 0
  have hη : 0 < ε / 2 / (M' + 1) := by positivity
  filter_upwards [hff₀.eventually_forall_dist_lt hgK hKs.image_subset (half_pos hε),
    hdff₀.eventually_forall_dist_lt hgK hKs.image_subset hη] with i h₁ h₂ x hx
  have hd {h : F → G} (hh : ContDiffOn 𝕜 1 h s) : DifferentiableAt 𝕜 h (g x) :=
    (hh.contDiffAt (hs.mem_nhds (hKs hx))).differentiableAt one_ne_zero
  have hA := h₁ _ (mem_image_of_mem _ hx)
  have hB := h₂ _ (mem_image_of_mem _ hx)
  rw [dist_eq_norm] at hA hB
  have hMx : ‖fderiv 𝕜 g x‖ ≤ M' := (hM x hx).trans (le_max_left _ _)
  have hdg : DifferentiableAt 𝕜 g x := hg.differentiable one_ne_zero x
  rw [Function.comp_apply, Function.comp_apply, fderiv_comp x (hd (hf i)) hdg,
    fderiv_comp x (hd hf₀) hdg, ← ContinuousLinearMap.sub_comp]
  -- The derivative of the difference is that of `f i - f₀` at `g x`, composed with `D g(x)`.
  have hc := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hMx
    (norm_nonneg (fderiv 𝕜 (f i) (g x) - fderiv 𝕜 f₀ (g x))))
  have hM0 : 0 ≤ M' := le_max_right _ _
  have h3 : ε / 2 / (M' + 1) * M' ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hB.le hM0]

end TauCeti
